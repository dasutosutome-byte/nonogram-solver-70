// Nonogram solver: exact line DP, belief-propagation decimation, probing, backtracking search.
// Deterministic: every budget is a fixed amount of work (BP iterations, search nodes, probe rounds),
// never the wall clock. No clock reads anywhere in this file.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- exact line solving (DP forward/backward) ----------
const sF = new Uint8Array(8192), sB = new Uint8Array(8192);
const sEP = new Int16Array(129), sFP = new Int16Array(129);
function dp(c, q) {
const n = c.length, m = q.length, W = m + 1;
sF.fill(0); sB.fill(0);
for (let i = 0; i < n; i++) { sEP[i + 1] = sEP[i] + (c[i] === 2 ? 1 : 0); sFP[i + 1] = sFP[i] + (c[i] === 1 ? 1 : 0); }
sF[0] = 1;
for (let i = 1; i <= n; i++) sF[i * W] = sF[(i - 1) * W] && c[i - 1] !== 1 ? 1 : 0;
for (let k = 1; k <= m; k++) {
const b = q[k - 1];
for (let i = 1; i <= n; i++) {
let v = 0;
if (c[i - 1] !== 1 && sF[(i - 1) * W + k]) v = 1;
else if (i >= b && sEP[i] - sEP[i - b] === 0 && (i - b === 0 || c[i - b - 1] !== 1) && (i - b === 0 ? k === 1 : sF[(i - b - 1) * W + k - 1])) v = 1;
sF[i * W + k] = v;
}
}
if (!sF[n * W + m]) return null;
sB[n * W + m] = 1;
for (let j = n - 1; j >= 0; j--) for (let k = m; k >= 0; k--) {
let v = 0;
if (c[j] !== 1 && sB[(j + 1) * W + k]) v = 1;
else if (k < m) {
const b = q[k];
if (j + b <= n && sEP[j + b] - sEP[j] === 0 && (j + b === n ? sB[n * W + k + 1] : c[j + b] !== 1 && sB[(j + b + 1) * W + k + 1])) v = 1;
}
sB[j * W + k] = v;
}
return { F: sF, B: sB, n, m, W, eP: sEP, fP: sFP };
}
// Solve one line exactly; write forced cells into out as [index, value] pairs. -1 on contradiction.
function ls(c, q, out) {
const d = dp(c, q);
if (!d) return -1;
const { F, B, n, m, W, eP, fP } = d;
let t = 0;
for (let i = 0; i < n; i++) {
if (c[i] !== 0) continue;
let e = 0, f = 0;
for (let k = 0; k <= m; k++) if (F[i * W + k] && B[(i + 1) * W + k]) { e = 1; break; }
for (let k = 0; k < m && !f; k++) {
const b = q[k];
for (let s = Math.max(0, i - b + 1); s <= Math.min(i, n - b); s++) {
if (eP[s + b] - eP[s] !== 0 || (s > 0 && c[s - 1] === 1) || (s === 0 ? k !== 0 : !F[(s - 1) * W + k])) continue;
if (k + 1 === m) { if (fP[n] - fP[s + b] === 0) f = 1; }
else if (s + b < n && c[s + b] !== 1 && B[(s + b + 1) * W + k + 1]) f = 1;
if (f) break;
}
}
if (!e && !f) return -1;
if (e !== f) { out[t * 2] = i; out[t * 2 + 1] = f ? 1 : 2; t++; }
}
return t;
}
// Propagate exact line solving to a fixed point. seeds: lines to (re)check first.
function pg(g, w, h, rows, cols, seeds) {
const q = seeds ? seeds.slice() : [];
const inQ = new Uint8Array(w + h);
if (!seeds) for (let i = 0; i < w + h; i++) { q.push(i); inQ[i] = 1; }
else for (const li of q) inQ[li] = 1;
const line = new Int8Array(Math.max(w, h));
const fo = new Int32Array(2 * Math.max(w, h));
for (let head = 0; head < q.length; head++) {
const li = q[head];
inQ[li] = 0;
const isRow = li < h, clue = isRow ? rows[li] : cols[li - h], n = isRow ? w : h;
for (let i = 0; i < n; i++) line[i] = isRow ? g[li * w + i] : g[i * w + (li - h)];
const t = ls(line.subarray(0, n), clue, fo);
if (t < 0) return 'contra';
for (let j = 0; j < t; j++) {
const i = fo[j * 2], v = fo[j * 2 + 1];
g[isRow ? li * w + i : i * w + (li - h)] = v;
const cr = isRow ? h + i : i;
if (!inQ[cr]) { q.push(cr); inQ[cr] = 1; }
}
}
for (let i = 0; i < g.length; i++) if (g[i] === 0) return 'stuck';
return 'solved';
}
function unknown(g) { let u = 0; for (const v of g) if (!v) u++; return u; }

// ---------- belief propagation over line factors ----------
// Weighted line marginals: P(cell i filled) over all placements of the line, weighted by
// per-cell priors w (the perpendicular factor's message). Validated against brute force.
function lineMarginals(n, q, w) {
const m = q.length, W = m + 1;
const F = new Float64Array((n + 1) * W), B = new Float64Array((n + 1) * W);
F[0] = 1;
for (let i = 1; i <= n; i++) {
F[i * W] = F[(i - 1) * W] * (1 - w[i - 1]);
for (let k = 1; k <= m; k++) {
const b = q[k - 1];
let v = F[(i - 1) * W + k] * (1 - w[i - 1]);
if (i >= b) {
let pre;
if (i - b === 0) pre = (k === 1 ? 1 : 0);
else pre = F[(i - b - 1) * W + k - 1] * (1 - w[i - b - 1]);
if (pre) { let pw = 1; for (let j = i - b; j < i; j++) pw *= w[j]; v += pre * pw; }
}
F[i * W + k] = v;
}
}
const Z = F[n * W + m];
if (!(Z > 0)) return null;
B[n * W + m] = 1;
for (let j = n - 1; j >= 0; j--) {
for (let k = m; k >= 0; k--) {
let v = B[(j + 1) * W + k] * (1 - w[j]);
if (k < m) {
const b = q[k];
if (j + b <= n) {
let pw = 1; for (let t = j; t < j + b; t++) pw *= w[t];
if (j + b === n) v += pw * B[n * W + k + 1];
else v += pw * (1 - w[j + b]) * B[(j + b + 1) * W + k + 1];
}
}
B[j * W + k] = v;
}
}
const out = new Float64Array(n);
for (let i = 0; i < n; i++) {
let s = 0;
for (let k = 0; k < m; k++) {
const b = q[k];
for (let st = Math.max(0, i - b + 1); st <= Math.min(i, n - b); st++) {
const A = st === 0 ? (k === 0 ? 1 : 0) : F[(st - 1) * W + k] * (1 - w[st - 1]);
if (!A) continue;
let pw = 1; for (let j = st; j < st + b; j++) pw *= w[j];
const e = st + b;
const C = e === n ? (k + 1 === m ? 1 : 0) : B[(e + 1) * W + k + 1] * (1 - w[e]);
if (!C) continue;
s += A * pw * C;
}
}
out[i] = s / Z;
}
return out;
}
const clamp = (v) => v < 0.001 ? 0.001 : v > 0.999 ? 0.999 : v;
// Cavity marginal: remove a cell's own incoming weight w from its marginal P, so a
// factor's message to a cell never counts that cell's message back (avoids overconfidence).
function cav(P, w) {
if (P <= 0) return 0; if (P >= 1) return 1;
const ww = clamp(w);
const a = P / ww, b = (1 - P) / (1 - ww);
return a / (a + b);
}
// One BP sweep set: iters rounds of row then column message updates (damped).
// Returns false only on float underflow (no information, not a contradiction).
function runBP(g, w, h, rows, cols, iters, damp, rMsg, cMsg) {
const wr = new Float64Array(Math.max(w, h)), wc = new Float64Array(Math.max(w, h));
for (let it = 0; it < iters; it++) {
for (let y = 0; y < h; y++) {
for (let x = 0; x < w; x++) wr[x] = g[y * w + x] ? (g[y * w + x] === 1 ? 0.999 : 0.001) : clamp(cMsg[y][x]);
const m = lineMarginals(w, rows[y], wr);
if (!m) return false;
for (let x = 0; x < w; x++) { if (!g[y * w + x]) rMsg[y][x] = damp * rMsg[y][x] + (1 - damp) * cav(m[x], cMsg[y][x]); else rMsg[y][x] = g[y * w + x] === 1 ? 1 : 0; }
}
for (let x = 0; x < w; x++) {
for (let y = 0; y < h; y++) wc[y] = g[y * w + x] ? (g[y * w + x] === 1 ? 0.999 : 0.001) : clamp(rMsg[y][x]);
const m = lineMarginals(h, cols[x], wc);
if (!m) return false;
for (let y = 0; y < h; y++) { if (!g[y * w + x]) cMsg[y][x] = damp * cMsg[y][x] + (1 - damp) * cav(m[y], rMsg[y][x]); else cMsg[y][x] = g[y * w + x] === 1 ? 1 : 0; }
}
}
return true;
}
function beliefs(g, w, h, rMsg, cMsg) {
const P = new Float64Array(w * h);
let bestIdx = -1, bestConf = -1;
for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
const i = y * w + x;
if (g[i]) { P[i] = g[i] === 1 ? 1 : 0; continue; }
const pr = rMsg[y][x], pc = cMsg[y][x];
const o = (pr / (1 - pr)) * (pc / (1 - pc));
const p = o / (1 + o);
P[i] = p;
const conf = Math.abs(p - 0.5);
if (conf > bestConf) { bestConf = conf; bestIdx = i; }
}
return { P, bestIdx, bestConf };
}
// BP decimation: repeat { BP, fix the most certain cells (above thresh, at most
// maxBatch, most certain first), exact-propagate } until solved, stuck or contradiction.
// A cell whose fix contradicts is retried flipped once (its belief was wrong, or an
// earlier cell was: the tail search below then decides). Mutates g.
function cascade(g, w, h, rows, cols, par) {
const rMsg = Array.from({ length: h }, () => new Float64Array(w).fill(0.5));
const cMsg = Array.from({ length: h }, () => new Float64Array(w).fill(0.5));
for (let round = 0; round < 40; round++) {
const ok = runBP(g, w, h, rows, cols, par.iters, 0.5, rMsg, cMsg);
if (!ok) return 'stuck';
const { P } = beliefs(g, w, h, rMsg, cMsg);
const batch = [];
for (let i = 0; i < w * h; i++) if (!g[i] && (P[i] > par.thresh || P[i] < 1 - par.thresh)) batch.push(i);
if (!batch.length) return 'stuck';
batch.sort((a, b) => (Math.abs(P[b] - 0.5) - Math.abs(P[a] - 0.5)) || (a - b));
if (batch.length > par.maxBatch) batch.length = par.maxBatch;
for (const i of batch) {
const y = (i / w) | 0, x = i % w;
g[i] = P[i] > 0.5 ? 1 : 2;
let s = pg(g, w, h, rows, cols, [y, h + x]);
if (s === 'contra') {
g[i] = 3 - g[i];
s = pg(g, w, h, rows, cols, [y, h + x]);
if (s === 'contra') return 'contra';
}
if (s === 'solved') return 'solved';
}
}
return 'stuck';
}

// ---------- probing (exact lookahead, one cell at a time) ----------
function px(g, w, h, rows, cols) {
let fixed = 0;
for (let idx = 0; idx < w * h; idx++) {
if (g[idx]) continue;
const y = (idx / w) | 0, x = idx % w, seeds = [y, h + x];
const gs = [];
let cF = false, cE = false;
for (const v of [1, 2]) {
const t = g.slice();
t[idx] = v;
const st = pg(t, w, h, rows, cols, seeds);
if (st === 'contra') { if (v === 1) cF = true; else cE = true; }
else if (st === 'solved') { g.set(t); return 'solved'; }
else gs.push(t);
}
if (cF && cE) return 'contra';
if (cF || cE) {
g[idx] = cF ? 2 : 1;
const st = pg(g, w, h, rows, cols, seeds);
if (st === 'contra') return 'contra';
if (st === 'solved') return 'solved';
fixed++;
continue;
}
const [a, b] = gs, sd = [];
for (let i = 0; i < w * h; i++) if (!g[i] && a[i] && a[i] === b[i]) { g[i] = a[i]; fixed++; sd.push((i / w) | 0, h + (i % w)); }
if (sd.length) {
const st = pg(g, w, h, rows, cols, sd);
if (st === 'contra') return 'contra';
if (st === 'solved') return 'solved';
}
}
return fixed;
}

// ---------- backtracking search (line-placement branching) ----------
let SN = 0;
function lp(c, q, cap) {
const d = dp(c, q);
if (!d) return [];
const { F, B, n, m, W, eP, fP } = d;
const res = [], bl = [];
(function rec(i, k) {
if (res.length >= cap) return;
if (k === m) { if (i >= n || fP[n] - fP[i] === 0) res.push(bl.slice()); return; }
if (i >= n || !F[i * W + k] || !B[i * W + k]) return;
const b = q[k];
if (c[i] !== 1) rec(i + 1, k);
if (i + b <= n && eP[i + b] - eP[i] === 0 && (i === 0 || c[i - 1] !== 1) && (i + b === n || c[i + b] !== 1)) {
bl.push([i, b]); rec(i + b + 1, k + 1); bl.pop();
}
})(0, 0);
return res;
}
function sh(g, w, h, rows, cols, seeds) {
if (SN-- <= 0) return null;
const st = pg(g, w, h, rows, cols, seeds);
if (st !== 'stuck') return st === 'solved' ? g : null;
const line = new Int8Array(Math.max(w, h));
let best = -1, bu = 1e9, bCells = null, bClue = null, bN = 0;
for (let li = 0; li < w + h; li++) {
const isRow = li < h, n = isRow ? w : h;
let u = 0;
for (let i = 0; i < n; i++) if (!(isRow ? g[li * w + i] : g[i * w + (li - h)])) u++;
if (u && u < bu) {
bu = u; best = li;
for (let i = 0; i < n; i++) line[i] = isRow ? g[li * w + i] : g[i * w + (li - h)];
bCells = line.slice(0, n); bClue = isRow ? rows[li] : cols[li - h]; bN = n;
if (u <= 1) break;
}
}
if (best < 0) return null;
const isRow = best < h;
if (bu <= 10) {
const pls = lp(bCells, bClue, 2500);
const sd = [best];
for (let i = 0; i < bN; i++) sd.push(isRow ? h + i : i);
const sv = [];
for (const blocks of pls) {
if (SN-- <= 0) return null;
const t = g.slice();
for (let i = 0; i < bN; i++) t[isRow ? best * w + i : i * w + (best - h)] = 2;
for (const [s, b] of blocks) for (let i = s; i < s + b; i++) t[isRow ? best * w + i : i * w + (best - h)] = 1;
const r = pg(t, w, h, rows, cols, sd);
if (r === 'solved') return t;
if (r === 'stuck') sv.push(t);
}
if (!sv.length) return null;
const sd2 = [];
for (let idx = 0; idx < w * h; idx++) {
if (g[idx]) continue;
const v = sv[0][idx];
if (!v) continue;
let ag = true;
for (let s = 1; s < sv.length; s++) if (sv[s][idx] !== v) { ag = false; break; }
if (ag) { g[idx] = v; sd2.push((idx / w) | 0, h + (idx % w)); }
}
if (sd2.length) {
const r = pg(g, w, h, rows, cols, sd2);
if (r === 'solved') return g;
if (r === 'contra') return null;
}
for (const t of sv) {
const r = sh(t, w, h, rows, cols, []);
if (r) return r;
if (SN <= 0) return null;
}
return null;
}
let cell = -1;
for (let i = 0; i < bN; i++) if (!bCells[i]) { cell = i; break; }
if (cell < 0) return null;
const idx = isRow ? best * w + cell : cell * w + (best - h);
const sd = isRow ? [best, h + cell] : [cell, best];
for (const v of [1, 2]) {
const t = g.slice();
t[idx] = v;
const r = sh(t, w, h, rows, cols, sd);
if (r) return r;
if (SN <= 0) return null;
}
return null;
}

// ---------- per-puzzle driver ----------
// One attempt: BP decimation, then probing, then search. Returns a solved grid or null.
function attempt(g, w, h, rows, cols, par) {
const c = cascade(g, w, h, rows, cols, par);
if (c === 'solved') return g;
if (c === 'contra') return null;
for (let k = 0; k < 8; k++) {
const r = px(g, w, h, rows, cols);
if (r === 'solved') return g;
if (r === 'contra' || r === 0) break;
}
SN = par.searchNodes;
const s = sh(g, w, h, rows, cols, []);
return s;
}
function rp(text) {
const lines = text.trim().split('\n');
const [w, h] = lines[0].split(' ').map(Number);
const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
return { w, h, rows: lines.slice(1, 1 + h).map(clue), cols: lines.slice(1 + h, 1 + h + w).map(clue) };
}
for (const id of readdirSync(I).sort()) {
const p = rp(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
const g = new Int8Array(p.w * p.h);
let s = pg(g, p.w, p.h, p.rows, p.cols) === 'solved' ? g : null;
if (!s) {
const base = g.slice();
s = attempt(g, p.w, p.h, p.rows, p.cols, { thresh: 0.9999, maxBatch: 200, iters: 10, searchNodes: 2000 });
if (!s) s = attempt(base.slice(), p.w, p.h, p.rows, p.cols, { thresh: 0.99999, maxBatch: 50, iters: 15, searchNodes: 2000 });
if (!s && unknown(base) <= 600) {
// Last resort, no BP: the plain propagation + probing + search pipeline.
const t = base.slice();
let done = false;
for (let k = 0; k < 8 && !done; k++) {
const r = px(t, p.w, p.h, p.rows, p.cols);
if (r === 'solved') { s = t; done = true; }
else if (r === 'contra' || r === 0) break;
}
if (!s) { SN = unknown(base) <= 300 ? 30000 : 1000; s = sh(t, p.w, p.h, p.rows, p.cols, []); }
}
}
const f = s ?? g, out = [];
for (let y = 0; y < p.h; y++) {
let t = '';
for (let x = 0; x < p.w; x++) t += f[y * p.w + x] === 1 ? '#' : '.';
out.push(t);
}
mkdirSync(join(O, id), { recursive: true });
writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}

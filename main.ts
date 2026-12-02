// Nonogram solver: exact line DP, intersection probing, backtracking search.
// Deterministic: bounded by fixed work budgets, never by the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let N = 0;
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
function lp(c, q, cap) {
const d = dp(c, q);
if (!d) return [];
const { F, B, n, m, W, fP, eP } = d;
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
function sh(g, w, h, rows, cols, seeds) {
if (N-- <= 0) return null;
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
if (N-- <= 0) return null;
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
if (N <= 0) return null;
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
if (N <= 0) return null;
}
return null;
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
if (!s) for (let k = 0; k < 8 && !s; k++) {
const r = px(g, p.w, p.h, p.rows, p.cols);
if (r === 'solved') s = g;
else if (r === 'contra' || r === 0 || r < 8) break;
}
if (!s) {
let u = 0;
for (const v of g) if (!v) u++;
N = u <= 300 ? 30000 : 300;
s = sh(g, p.w, p.h, p.rows, p.cols, []);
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

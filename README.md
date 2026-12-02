# Nonogram solver

A solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.
`main.ts` (Node 22, no dependencies) reads the 10 puzzles of a set from
`/input/<id>/puzzle.txt` and writes each answer to `/output/<id>/solution.txt`.

## How it works

Each row and column is solved exactly with forward/backward dynamic
programming over its block placements, iterated to a fixpoint over the whole
grid. On top of that, intersection probing tries both values of every unknown
cell and fixes contradictions plus any cell decided identically in both
outcomes. If the grid is still stuck, backtracking search branches on the
placements of the most constrained line (or a single cell when that line has
too many placements). Everything is deterministic: the search is bounded by
fixed work budgets, never by the wall clock, so two runs write identical bytes.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Practice-set result

6 of 10 instances solved, 600,000 points, in about 9 seconds for the whole
set (house baseline line-guess 1.0.0 scores 200,000 on the same set). The four
60–70-a-side instances are random planted grids at ~50% density where line
solving and probing leave almost every cell unknown; they are answered with
the best partial grid found, in the required format.

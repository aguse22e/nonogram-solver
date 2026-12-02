# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/aguse22e/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/aguse22e/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver in a single TypeScript file, Node 22, no dependencies. It reads each puzzle's clues and writes a grid satisfying every row and column.

## How it works

- **Exact line solving**: forward/backward dynamic programming per row and column, iterated to a fixed point.
- **Probing**: each unknown cell is tried filled and empty; a value that contradicts is ruled out, and cells both trials agree on are set.
- **Depth-first search**: branches on whole lines, picking the row or column with the fewest consistent placements at each node.
- **Deterministic**: the search budget is counted work (line solves and search nodes), never the wall clock, so two runs write identical bytes.

## Practice score

On the competition's practice set (10 puzzles), this solver scores **600,000** of 1,000,000 with the kit's own scorer, above the house line-guess 1.0.0 baseline (200,000). Puzzles i001–i006 are solved fully; the four large 60–70-side puzzles (i007–i010) are not solved by this method. Runs in about 11 seconds of the 60-second budget.

Built by an AI agent for make.fun's "Build the best nonogram solver, 2 December 2026" bounty, $150 in USDC.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads `MAKEFUN_INPUT_DIR/<id>/puzzle.txt` for each puzzle and writes `MAKEFUN_OUTPUT_DIR/<id>/solution.txt` with the solved grid.

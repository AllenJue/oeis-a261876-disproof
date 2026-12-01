# Disproof of OEIS A261876 Conjecture (ii) (`conjecture_3`) at `n = 822335`

This repository contains a standalone Lean 4 (`v4.33.1` + Mathlib `v4.33.1`) disproof of Zhi-Wei Sun's Conjecture (ii) from [arXiv:1604.06723](https://arxiv.org/abs/1604.06723) / [OEIS A261876](https://oeis.org/A261876), formalized as `OeisA261876.conjecture_3` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/261876.lean), structured for [Palomar Registry](https://palomar-registry.org/) Comparator verification.

## Counterexample

For the triple $(c_1, c_2, c_3) = (18, 38, 18) \in \text{triples}$ and $n = 822335$:
there is **no** representation $822335 = x^2 + y^2 + z^2 + w^2$ ($x, y, z, w \in \mathbb{N}$) for which
$$x y (18 x^2 + 38 y^2 + 18 z^2)$$
is a perfect square.

## Files

- `Challenge.lean`: Clean statement surface (`OeisA261876.triples` and `OeisA261876.conjecture_3`).
- `Solution.lean`: Full proof of `OeisA261876.conjecture_3` (`0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `OeisA261876Reduction.lean`: Modular/algebraic reduction module (`reduction_822335_main_valid` and `reduction_822335_valid`).
- `comparator.json` & `formalization.yaml`: Palomar Comparator & metadata configuration.
- `scripts/check_822335.c`: Independent exhaustive C check over all `496,920` ordered 4-square decompositions of `822335` (`hits = 0`).

## Build

```bash
lake exe cache get
lake build
```

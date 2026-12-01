module

public import Mathlib

/-!
# Challenge: Disproof of OEIS A261876 Conjecture (ii)

Independent statement surface for Zhi-Wei Sun's Conjecture (ii) from
[arXiv:1604.06723](https://arxiv.org/abs/1604.06723) / [OEIS A261876](https://oeis.org/A261876),
formalized as the negation of `OeisA261876.conjecture_3` in `google-deepmind/formal-conjectures`.
-/

@[expose] public section

namespace OeisA261876

/-- The set of coefficient triples `(c₁, c₂, c₃)` for part (ii) of OEIS A261876. -/
def triples : Finset (ℕ × ℕ × ℕ) :=
  {(1, 8, 20), (3, 5, 15), (6, 14, 4), (7, 29, 5), (18, 38, 18), (39, 81, 51), (42, 98, 14)}

/--
Disproof of Conjecture (ii): it is false that for every `(c₁, c₂, c₃) ∈ triples` and every
natural number `n`, `n = x² + y² + z² + w²` with `xy(c₁x² + c₂y² + c₃z²)` a square.
Witnessed by `(c₁, c₂, c₃) = (18, 38, 18)` and `n = 822335`.
-/
theorem conjecture_3 :
    ¬ ∀ t ∈ triples, ∀ n : ℕ,
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2)) := by
  sorry

end OeisA261876

import Canon.Lemmas.Bordism.Higher.BoxVertex
import Mathlib.Tactic.NormNum

/-!
# The pair of intervals `[0, 1] ≤ [2, 3]`

The constant family of the two closed intervals `[0, 1] ≤ [2, 3]`, an example of a simplex of
the level `1` of the space of ordered closed intervals whose two intervals are disjoint.

## Main definitions

* `HigherBord.IntSimplex.separatedPair l`: the constant family of the pair `[0, 1] ≤ [2, 3]`
  over the extended simplex `|Δ^l|_e`.
-/

namespace HigherBord

namespace IntSimplex

/-- The constant family, over the extended simplex `|Δ^l|_e`, of the pair of intervals
`[0, 1] ≤ [2, 3]`. -/
noncomputable def separatedPair (l : ℕ) : IntSimplex 1 l :=
  pair l 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

variable {l : ℕ}

/-- The first interval of the pair starts at `0`. -/
theorem separatedPair_a_zero (s : ExtSimplex l) : (separatedPair l).a 0 s = 0 :=
  rfl

/-- The first interval of the pair ends at `1`. -/
theorem separatedPair_b_zero (s : ExtSimplex l) : (separatedPair l).b 0 s = 1 :=
  rfl

/-- The second interval of the pair starts at `2`. -/
theorem separatedPair_a_one (s : ExtSimplex l) : (separatedPair l).a 1 s = 2 :=
  rfl

/-- The second interval of the pair ends at `3`. -/
theorem separatedPair_b_one (s : ExtSimplex l) : (separatedPair l).b 1 s = 3 :=
  rfl

end IntSimplex

end HigherBord

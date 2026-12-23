import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The box of a geometric braid

The geometric braid of a word on `n` strands lies in a box of height `1`. A knot contains the
braid as a tangle when it meets the box exactly in the braid.

## Main definitions

* `Braid.braidBox n`: the box around the geometric braids on `n` strands.
-/

namespace Braid

/-- The box around the geometric braids on `n` strands: the points `(x, y, z)` with
`-1/2 ≤ x ≤ n - 1/2`, `-1 ≤ y ≤ 1` and `0 ≤ z ≤ 1`. The strands of a geometric braid start on
its top face at the points `(j, 0, 1)` and end on its bottom face at the points `(j, 0, 0)`, for
`j < n`, and stay away from its four other faces. -/
def braidBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | -1 / 2 ≤ p 0 ∧ p 0 ≤ n - 1 / 2 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

end Braid

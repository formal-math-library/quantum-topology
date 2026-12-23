/-
The pretzel knots `P(-2, 3, 2n + 1)`.
-/
import Canon.Knot.Pretzel

/-!
# The `(-2, 3, 2n + 1)`-pretzel knots

For an integer `n`, the `(-2, 3, 2n + 1)`-pretzel knot is the pretzel knot `P(-2, 3, 2n + 1)` of
the 3-sphere: its diagram has three vertical bands of `2`, `3` and `|2n + 1|` crossings placed in
a row.  Exactly one of the three numbers is even, so the diagram has one component.

## Main definitions

* `Knot.IsPretzelNegTwoThree n K`: the knot `K` in the 3-sphere is the
  `(-2, 3, 2n + 1)`-pretzel knot.
-/

open scoped Manifold

namespace Knot

/-- The knot `K` in the 3-sphere is the `(-2, 3, 2n + 1)`-pretzel knot: the pretzel knot
`P(-2, 3, 2n + 1)`, whose three bands carry `-2`, `3` and `2n + 1` half twists.

See more: standard textbooks
See more: le-tran-aj-conjecture p.17
Convention: a positive number of half twists is right-handed, as for `Knot.IsPretzel`; the knot type is meant: every knot isotopic to one with the pretzel diagram qualifies, whatever its direction. -/
def IsPretzelNegTwoThree (n : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  IsPretzel [-2, 3, 2 * n + 1] K

end Knot

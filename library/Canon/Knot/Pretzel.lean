/-
Pretzel knots in the 3-sphere.
-/
import Canon.Diagram.Montesinos
import Canon.Diagram.Presents

/-!
# Pretzel knots

The pretzel link `P(q₁, …, qₙ)` has a diagram made of `n` vertical bands of crossings placed in a
row, the `i`-th band with `|qᵢ|` crossings, with neighbouring bands joined at the top and at the
bottom, and the last band joined to the first.

## Main definitions

* `Knot.IsPretzel q K`: the knot `K` in the 3-sphere is the pretzel knot of the list of integers
  `q`.

The 3-sphere is the unit sphere of `ℝ⁴`, and a knot in it is a link with one component.
-/

open scoped Manifold

namespace Knot

/-- The knot `K` in the 3-sphere is the pretzel knot `P(q₁, …, qₙ)` of the list
`q = [q₁, …, qₙ]`: the pretzel link diagram of `q`, with some direction, is a diagram of `K`.  In
the `i`-th band of this diagram the two strands are twisted about each other right-handedly if
`qᵢ > 0` and left-handedly if `qᵢ < 0`.

See more: le-tran-aj-conjecture p.17
See more: le-tran-aj-conjecture p.2
Convention: positive entries are right-handed half twists of vertical bands, so that `P(-1, -1, -1)` is the right-handed trefoil; when the pretzel link of `q` has several components no knot is `P(q)`. -/
def IsPretzel (q : List ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ o : (Diagram.pretzel q).Orientation, (Diagram.pretzel q).IsDiagramOfSphere o K

end Knot

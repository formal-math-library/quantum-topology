/-
The standard great circle of the 3-sphere that represents the unknot.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard unknot of the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)`, the boundary of the 4-ball.
This file fixes one knot, as a subset of the 3-sphere: the great circle which is the equator of
the equatorial 2-sphere.

## Main definitions

* `Knot.sphereUnknot`: the great circle of the 3-sphere cut out by the vanishing of the last two
  coordinates.

This is an object, not a predicate.  A subset `K` of the 3-sphere is unknotted when it is related
to `Knot.sphereUnknot` by the relation at hand (`Knot.CoarseEquivalent`, `Knot.AmbientIsotopic`).
-/

namespace Knot

/-- The *standard unknot* `U` of the 3-sphere: one specific knot, namely the equator of the
equator, `U = S¹ ⊆ S² ⊆ S³ = ∂D⁴`.  With `S²` cut out of the unit sphere of `ℝ⁴` by `x₃ = 0` and
`S¹` cut out of `S²` by `x₂ = 0`, it is the great circle of the points `(cos t, sin t, 0, 0)`.
Being an unknot is a different notion, a property of a knot: that some homeomorphism of the
3-sphere carries the knot onto this circle.

See more: fnop-foundations-four-manifolds p.12
See more: clay-rolfsen-ordered-groups p.42
Convention: of the round circles of the 3-sphere the great circle in the plane of the first two coordinates is taken; any other round circle is carried onto it by a homeomorphism of the sphere. -/
def sphereUnknot : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}

end Knot

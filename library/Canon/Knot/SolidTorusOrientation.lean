/-
Maps of the solid torus into the 3-sphere that preserve orientation.
-/
import Canon.Knot.PositiveTube

/-!
# Orientation-preserving maps of the solid torus into the 3-sphere

The `3`-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)` and the solid torus `S¹ × D²` is
`Circle × Metric.closedBall (0 : ℂ) 1`.  Whether a map `ν` of the solid torus into the sphere
preserves orientation is read off the map `(r, θ, x, y) ↦ r • ν (exp (iθ), x + iy)` of `ℝ⁴`:
it has to have local degree one over the interior of the solid torus.
This is a property of the map alone: it distinguishes an embedded solid torus from its mirror
image, and it fixes the direction in which the boundary circle of the disc factor runs around the
core circle.

## Main definitions

* `Knot.PreservesOrientation ν`: the map `ν` of the solid torus into the `3`-sphere preserves
  orientation.
-/

open Metric

namespace Knot

/-- A map `ν` of the solid torus `S¹ × D²` into the `3`-sphere *preserves orientation* if the map
`(r, θ, x, y) ↦ r • ν (exp (iθ), x + iy)` of `ℝ⁴` has local degree one
(`IsOrientationPreservingAt`) at every point with `r > 0` and `x² + y² < 1`.  Here `S¹` is the
unit circle and `D²` the closed unit disc of the complex plane, `θ` is the angle on the circle
and `x + iy` the point of the disc, and `r` is the radial coordinate of `ℝ⁴`, the sphere being
its unit sphere.  The points tested are those over the interior of the solid torus, and no
differentiability of `ν` is asked.  So that the formula makes sense on all of `ℝ⁴`, the points
`x + iy` outside the disc are first moved radially to its boundary (`Knot.discPoint`); this
changes nothing near the points tested.

Local degree one is asked here in the form of a homotopy.  It is the same to ask for it in
homology, for any generator of `H₄(ℝ⁴, ℝ⁴ ∖ {0}; ℤ)` and its translates: this is the theorem
`ComparisonTheorems.LocalDegree.preservesOrientation_iff_hasLocalDegree_one`.

See more: standard textbooks
Convention: S³ is oriented as the boundary of the unit ball of ℝ⁴ (outward normal first) and S¹ × D² as a product, circle first, both factors counterclockwise; only interior points of the solid torus are tested. -/
def PreservesOrientation
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 4), 0 < u 0 → u 2 ^ 2 + u 3 ^ 2 < 1 →
    IsOrientationPreservingAt
      (fun v : EuclideanSpace ℝ (Fin 4) =>
        v 0 • (ν (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4))) u

end Knot

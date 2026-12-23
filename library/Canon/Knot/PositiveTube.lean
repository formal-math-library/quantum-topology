/-
Orientation-preserving tubes of knots in the 3-sphere, and their meridians.
-/
import Canon.Knot.Peripheral
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orientation-preserving tubes in the 3-sphere

The `3`-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`, oriented as the boundary of the
unit ball, and the solid torus `S¹ × D²` is `Circle × Metric.closedBall (0 : ℂ) 1`, with the
product of the counterclockwise orientations of the circle and of the disc.  A map `ν` of the
solid torus into the sphere is read in the coordinates `(r, θ, x, y)`: the point of `ℝ⁴` with
these coordinates goes to `r • ν (exp (iθ), x + iy)`.  The map `ν` preserves orientation when
this map of `ℝ⁴` has local degree one.  No differentiability of `ν` is involved.

A tube of a knot that preserves orientation orients the knot, through its circle factor, and
singles out a meridian of the knot: the boundary circle of the disc factor, run counterclockwise.

## Main definitions

* `Knot.solidTorusCone ν`: the map of `ℝ⁴` attached to `ν`.
* `Knot.IsPositiveTube K ν`: the map `ν` is an orientation-preserving tube of the knot `K` of the
  `3`-sphere.
* `Knot.IsPositiveTube.meridian`: the meridian of an orientation-preserving tube, an element of
  the knot group.
-/

open Metric

namespace Knot

/-- Dividing a complex number `w` by the larger of `1` and `‖w‖` gives a number of norm at
most `1`. -/
theorem norm_div_max_one_norm_le (w : ℂ) : ‖w / ((max 1 ‖w‖ : ℝ) : ℂ)‖ ≤ 1 := by
  have h0 : (0 : ℝ) < max 1 ‖w‖ := lt_max_of_lt_left one_pos
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
  exact (div_le_one h0).2 (le_max_right _ _)

/-- The radial retraction of the complex plane onto the closed unit disc: a number `w` with
`‖w‖ ≤ 1` is kept, and a number with `‖w‖ > 1` goes to `w / ‖w‖`. -/
noncomputable def discPoint (w : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨w / ((max 1 ‖w‖ : ℝ) : ℂ), mem_closedBall_zero_iff.2 (norm_div_max_one_norm_le w)⟩

/-- The map of `ℝ⁴` attached to a map `ν` of the solid torus `S¹ × D²` into the `3`-sphere: the
point `u = (r, θ, x, y)` with `x² + y² ≤ 1` goes to `r • ν (exp (iθ), x + iy)`, and the other
points go to `0`.  On the points with `r > 0` it is `ν`, written in the angle `θ` of the circle
and the coordinates `x + iy` of the disc, and extended radially to the cone over the sphere. -/
noncomputable def solidTorusCone
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  if u 2 ^ 2 + u 3 ^ 2 ≤ 1 then
    u 0 • (ν (Circle.exp (u 1), discPoint ⟨u 2, u 3⟩) : EuclideanSpace ℝ (Fin 4))
  else 0

/-- The map `ν` is an *orientation-preserving tube* (a *positive tube*) of the subset `K` of the
`3`-sphere: it is a tube of `K` (`Knot.IsTube`: a topological embedding of the solid torus
`S¹ × D²` into the sphere which maps the core circle `S¹ × {0}` onto `K` and whose image is a
neighbourhood of `K`), and it preserves orientation.  The latter means that the map
`(r, θ, x, y) ↦ r • ν (exp (iθ), x + iy)` of `ℝ⁴` (`Knot.solidTorusCone ν`) has local degree one
at every point with `r > 0` and `x² + y² < 1`; this is a condition on the interior of the solid
torus, and it asks for no differentiability of `ν`.
Such a tube orients `K`, through its circle factor.  Nothing is asked of the parallel
`ν (S¹ × {1})`, which may wind around `K` any number of times: tubes of every framing are
admitted, and the longitude of a tube (`Knot.IsTube.longitude`) corrects its parallel by a power
of the meridian.

See more: standard textbooks
Convention: S³ is oriented as the boundary of the unit ball (outward normal first), S¹ × D² circle first, both factors counterclockwise, so the meridian {1} × S¹ links K, oriented by S¹ × {0}, +1 times; all framings are admitted, the preferred parametrisation (S¹ × {1} null-homologous off K) being one. -/
structure IsPositiveTube (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  /-- The map is a tube of `K`: an embedding of the solid torus whose core circle is `K`. -/
  isTube : IsTube K ν
  /-- The map preserves orientation: its cone map has local degree one at the points over the
  interior of the solid torus. -/
  isOrientationPreservingAt : ∀ u : EuclideanSpace ℝ (Fin 4), 0 < u 0 → u 2 ^ 2 + u 3 ^ 2 < 1 →
    IsOrientationPreservingAt (solidTorusCone ν) u

namespace IsPositiveTube

variable {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The *meridian* of an orientation-preserving tube `ν` of the knot `K` at the point
`p = (z, w)` of the torus: the element of the knot group `π₁(S³ ∖ K)`, based at the point
`ν (z, w)` of the boundary torus, represented by the loop `t ↦ ν (z, w * exp (2πt))`,
`0 ≤ t ≤ 1`.  It runs once around `K`, along the boundary of the meridian disc `ν ({z} × D²)`,
counterclockwise in the disc.  As the tube preserves orientation, this is the direction in which
the meridian has linking number `+1` with `K`, the knot being oriented through the circle factor
of the tube.

See more: clay-rolfsen-ordered-groups p.61
Convention: the knot is oriented through the circle factor of its tube; as the tube preserves orientation, the boundary circle of the disc factor run counterclockwise is the meridian whose linking number with the knot is +1, by the right-hand rule. -/
noncomputable def meridian (h : IsPositiveTube K ν) (p : Circle × Circle) :
    FundamentalGroup ↥Kᶜ (h.isTube.boundaryTorus p) :=
  h.isTube.meridian p

end IsPositiveTube

end Knot

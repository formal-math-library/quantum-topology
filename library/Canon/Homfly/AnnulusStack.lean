/-
The annulus `1 ≤ |w| ≤ 2` and the radial maps that place one annulus inside another.
-/
import Canon.Homfly.SkeinPush

/-!
# The annulus and its two halves

## Main definitions

* `Homfly.Annulus.region`: the annulus `A = {1 ≤ |w| ≤ 2}`.
* `Homfly.Annulus.outerHalf`, `Homfly.Annulus.innerHalf`: the maps
  `w ↦ (w / |w|) (|w| + 2) / 2` and `w ↦ (w / |w|) (|w| + 1) / 2`, keeping heights, which carry
  `A` onto `3/2 ≤ |w| ≤ 2` and onto `1 ≤ |w| ≤ 3/2`.
-/

noncomputable section

namespace Homfly.Annulus

open Set Metric

/-- The annulus `A = S¹ × I`, taken as the part `1 ≤ |w| ≤ 2` of the plane, a planar surface.

See more: aiston-morton-idempotents-hecke p.3
See more: lukac-idempotents-hecke-algebra p.3
Convention: S¹ × I is the closed round annulus with radii 1 and 2 about 0; diagrams lie in its interior 1 < |w| < 2. -/
def region : Set ℂ :=
  closedBall 0 2 \ ball 0 1

/-- The radial map of three-space that keeps the height and the angle and takes the distance `r`
from the vertical axis to `(r + a) / 2`. On the axis its value plays no part. -/
def radialHalf (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let w := shadow p / (‖shadow p‖ : ℂ) * (((‖shadow p‖ + a) / 2 : ℝ) : ℂ)
  !₂[w.re, w.im, p 2]

/-- The map `w ↦ (w / |w|) (|w| + 2) / 2` onto the outer half of the annulus, keeping heights. -/
def outerHalf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  radialHalf 2

/-- The map `w ↦ (w / |w|) (|w| + 1) / 2` onto the inner half of the annulus, keeping heights. -/
def innerHalf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  radialHalf 1

end Homfly.Annulus

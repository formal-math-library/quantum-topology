/-
Ribbon discs and ribbon knots.
-/
import Canon.Knot.SliceKnot
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Order.LocalExtr

/-!
# Ribbon knots

The three-sphere is the boundary of the closed unit ball `B⁴` of `ℝ⁴`.  A disc that is smoothly
and properly embedded in the ball is a ribbon disc when the distance from the centre restricts to
a Morse function on it without local maxima in the interior.  A knot is ribbon when it bounds a
ribbon disc, so a ribbon knot is slice.

## Main definitions

* `Knot.IsRibbonDisc K S`: the subset `S` of `ℝ⁴` is a ribbon disc of the knot `K`.
* `Knot.IsRibbonKnot K`: the knot `K` of the three-sphere is ribbon.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot

/-- The subset `S` of `ℝ⁴` is a **ribbon disc** of the knot `K` of the unit sphere: a disc,
smoothly and properly embedded in the closed unit ball with boundary `K`, on which the radial
function `x ↦ ‖x‖` is a Morse function without local maxima.  There are four conditions.

* `S` is a slice surface of genus zero of `K`.
* `S` misses the centre of the ball, the one point where the radial function is not smooth, so
  that the function is smooth on `S`.
* In every parametrization of a piece of `S` by an open subset of the plane, the Hessian of the
  radial function is non-degenerate at each of its critical points.  At the boundary there is
  none, because `S` crosses the sphere.
* No point of `S` inside the open ball is a local maximum of the radial function on `S`.

See more: gompf-scharlemann-thompson-property-2r p.23
Convention: smooth category; the radial function is the norm itself, so a disc through the centre is no ribbon disc; critical values may coincide; a disc is an unoriented subset of the ball. -/
def IsRibbonDisc (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  IsSlice.IsSurface K S 0 ∧ (0 : EuclideanSpace ℝ (Fin 4)) ∉ S ∧
    (∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
      IsOpen V → ContDiffOn ℝ ∞ φ V → MapsTo φ V S → ∀ q ∈ V,
        Function.Injective (fderiv ℝ φ q) → fderiv ℝ (fun r => ‖φ r‖) q = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ fun r => ‖φ r‖) q)) ∧
    ∀ p ∈ S, ‖p‖ < 1 → ¬ IsLocalMaxOn (fun x => ‖x‖) S p

/-- A knot `K` of the three-sphere, the boundary of the closed unit ball of `ℝ⁴`, is **ribbon**
when it is the boundary of a ribbon disc in the ball.

See more: gompf-scharlemann-thompson-property-2r p.23
Convention: ribbon is the Morse-theoretic notion in the ball, not stated by immersed discs in the sphere; a knot is parametrized, and only its points enter. -/
def IsRibbonKnot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ S, IsRibbonDisc K S

end Knot

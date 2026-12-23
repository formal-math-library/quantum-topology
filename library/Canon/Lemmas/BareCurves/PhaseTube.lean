/-
The cotangent bundle of a tube around a knot.
-/
import Canon.KnotContact.Conormal
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The cotangent bundle of a tube

Near a knot of three-space the cotangent bundle of three-space is that of a solid torus.  It has
holomorphic coordinates in which the zero section is the product of the unit circle and the real
plane, and the conormal of the knot, shifted by a constant, the product of a larger circle and the
imaginary plane.

## Main definitions

* `BareCurves.IsSpaceFrame K N N'`: orthonormal frames of the normal planes of a knot.
* `BareCurves.tubePoint K N N' ρ`: the coordinates.

This file contains definitions for lemmas only.
-/

open KnotContact
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The vectors `N t` and `N' t` are an orthonormal frame of the normal plane of the knot `K`. -/
structure IsSpaceFrame (K : SpaceKnot) (N N' : ℝ → Space) : Prop where
  contDiff : ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ N'
  periodic : N.Periodic (2 * Real.pi) ∧ N'.Periodic (2 * Real.pi)
  orthonormal : ∀ t, Orthonormal ℝ ![N t, N' t]
  inner_deriv : ∀ t, ⟪N t, deriv (K 0) t⟫ = 0 ∧ ⟪N' t, deriv (K 0) t⟫ = 0

/-- The cotangent bundle of a tube around the knot `K`, in the coordinates `z 0 = exp (p + i θ)`,
`z k = x k - i y k / ρ`: the covector at `K θ + x 1 N θ + x 2 N' θ` with the value `p` on the
direction of `θ` and the values `y k` on the frame `N`, `N'`. -/
def tubePoint (K : SpaceKnot) (N N' : ℝ → Space) (ρ : ℝ) (z : Fin 3 → ℂ) : Phase :=
  let θ := (z 0).arg
  let w := deriv (K 0) θ + (z 1).re • deriv N θ + (z 2).re • deriv N' θ
  let y := -(ρ * (z 1).im) • N θ - (ρ * (z 2).im) • N' θ
  (K 0 θ + (z 1).re • N θ + (z 2).re • N' θ,
    y + ((Real.log ‖z 0‖ - ⟪y, w⟫) / ⟪deriv (K 0) θ, w⟫) • deriv (K 0) θ)

end BareCurves

/-
Lemmas only: complex structures near the standard one in coordinates along a curve.
-/
import Canon.Lemmas.Analysis.HolderDbar.Representation

/-!
# Coordinates along a curve

Near a point of an immersed curve a threefold has coordinates in `ℂ × ℂ²` in which the curve is the
first axis and the complex structure is standard at this point.

## Main definitions

* `BareCurves.Along`: the space of these coordinates.
* `BareCurves.IsNearStandard`: complex structures near the standard one.
* `BareCurves.IsCurveIn`: their curves.

This file contains definitions for lemmas only.
-/

open Complex Metric Set
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The space of the coordinates along a curve. -/
abbrev Along : Type :=
  ℂ × (Fin 2 → ℂ)

/-- On the ball of radius two `J` is a smooth complex structure near the standard one, with a small
Lipschitz constant. -/
structure IsNearStandard (J : Along → Along →L[ℝ] Along) (ε : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ J (ball 0 2)
  sq : ∀ x ∈ ball 0 2, ∀ y, J x (J x y) = -y
  norm_sub_le : ∀ x ∈ ball 0 2, ∀ y, ‖J x y - I • y‖ ≤ ε * ‖y‖
  norm_sub_le' : ∀ x ∈ ball 0 2, ∀ x' ∈ ball 0 2, ∀ y, ‖J x y - J x' y‖ ≤ ε * ‖x - x'‖ * ‖y‖

/-- On the part of `H` in the open set `Q` the map `v` is a curve for `J` with real boundary values;
`H` is the plane or the closed upper half-plane. -/
structure IsCurveIn (J : Along → Along →L[ℝ] Along) (H Q : Set ℂ) (v : ℂ → Along) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ v (H ∩ Q)
  fderivWithin_I : ∀ z ∈ H ∩ Q, fderivWithin ℝ v H z I = J (v z) (fderivWithin ℝ v H z 1)
  star_eq : ∀ z ∈ frontier H ∩ Q, star (v z) = v z

end BareCurves

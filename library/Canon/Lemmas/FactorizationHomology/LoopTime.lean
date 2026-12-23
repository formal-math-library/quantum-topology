/-
Times of a loop in three equal stages.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc

/-!
# Loops in three stages

A loop that shrinks discs, moves one once around and grows them again is given by two
parameters: the extent of the shrinking and the angle.

* `LoopTime.shrink t`: the extent of the shrinking at the time `t`.
* `LoopTime.angle t`: the angle at the time `t`.
-/

noncomputable section

namespace LoopTime

/-- The extent of the shrinking: it rises from `0` to `1` up to the time `1/3` and falls back
from the time `2/3`. -/
def shrink (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (min (3 * t) (3 - 3 * t))

/-- The angle: it rises from `0` to `2π` between the times `1/3` and `2/3`. -/
def angle (t : ℝ) : ℝ :=
  2 * Real.pi * (Set.projIcc 0 1 zero_le_one (3 * t - 1) : ℝ)

theorem continuous_shrink : Continuous shrink :=
  continuous_projIcc.comp (by fun_prop)

theorem continuous_angle : Continuous angle :=
  continuous_const.mul (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))

theorem shrink_of_le {t : ℝ} (h : t ≤ 0) : shrink t = 0 :=
  Set.projIcc_of_le_left _ ((min_le_left _ _).trans (by linarith))

theorem shrink_of_ge {t : ℝ} (h : 1 ≤ t) : shrink t = 0 :=
  Set.projIcc_of_le_left _ ((min_le_right _ _).trans (by linarith))

theorem shrink_of_mem {t : ℝ} (h₁ : 1 / 3 ≤ t) (h₂ : t ≤ 2 / 3) : shrink t = 1 :=
  Set.projIcc_of_right_le _ (le_min (by linarith) (by linarith))

theorem angle_of_le {t : ℝ} (h : t ≤ 1 / 3) : angle t = 0 := by
  rw [angle, Set.projIcc_of_le_left _ (by linarith : 3 * t - 1 ≤ 0)]
  simp

theorem angle_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : angle t = 2 * Real.pi := by
  rw [angle, Set.projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 3 * t - 1)]
  simp

theorem angle_of_mem {t : ℝ} (h₁ : 1 / 3 ≤ t) (h₂ : t ≤ 2 / 3) :
    angle t = 2 * Real.pi * (3 * t - 1) := by
  rw [angle, Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]

/-- The angle is a multiple of `2π` while the shrinking is not complete. -/
theorem shrink_eq_one_or (t : ℝ) :
    shrink t = 1 ∨ (Real.cos (angle t) = 1 ∧ Real.sin (angle t) = 0) := by
  rcases le_total t (1 / 3) with h | h
  · exact Or.inr (by simp [angle_of_le h])
  rcases le_total t (2 / 3) with h' | h'
  · exact Or.inl (shrink_of_mem h h')
  · exact Or.inr (by simp [angle_of_ge h'])

end LoopTime

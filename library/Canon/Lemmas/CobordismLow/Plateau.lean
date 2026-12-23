import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth plateaus on the line

Two smooth transitions give, for `a < a'` and `b' < b`, a smooth function which is zero outside
the interval from `a` to `b`, one between `a'` and `b'`, and between zero and one throughout.

## Main definitions

* `CobordismLow.plateau`: the plateau.

## Main results

* `CobordismLow.plateau_eq_one`, `CobordismLow.plateau_eq_zero`: its values.
* `CobordismLow.exists_abs_deriv_plateau_le`: its derivative is bounded.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The plateau from `a` to `b`, one between `a'` and `b'`. -/
def plateau (a a' b' b t : ℝ) : ℝ :=
  smoothTransition ((t - a) / (a' - a)) * smoothTransition ((b - t) / (b - b'))

variable {a a' b' b t : ℝ}

/-- Plateaus are smooth. -/
@[fun_prop]
theorem contDiff_plateau : ContDiff ℝ ∞ (plateau a a' b' b) :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

/-- Plateaus take values in the unit interval. -/
theorem plateau_mem_Icc : plateau a a' b' b t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

/-- A plateau is one on its top. -/
theorem plateau_eq_one (ha : a < a') (hb : b' < b) (ht : t ∈ Icc a' b') :
    plateau a a' b' b t = 1 := by
  rw [plateau, smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 ha)).2 (by linarith [ht.1])),
    smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hb)).2 (by linarith [ht.2])), one_mul]

/-- A plateau is zero outside its interval. -/
theorem plateau_eq_zero (ha : a ≤ a') (hb : b' ≤ b) (ht : t ∉ Ioo a b) :
    plateau a a' b' b t = 0 := by
  rcases not_and_or.1 ht with h | h
  · exact mul_eq_zero_of_left (smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) (sub_nonneg.2 ha))) _
  · exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) (sub_nonneg.2 hb)))

/-- The derivative of a plateau is bounded. -/
theorem exists_abs_deriv_plateau_le (ha : a ≤ a') (hb : b' ≤ b) :
    ∃ C, 0 ≤ C ∧ ∀ t, |deriv (plateau a a' b' b) t| ≤ C := by
  obtain ⟨C, hC⟩ := (contDiff_plateau.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro (f := plateau a a' b' b) isCompact_Icc fun t ht ↦
      plateau_eq_zero ha hb fun h ↦ ht ⟨h.1.le, h.2.le⟩).deriv
  simp only [Real.norm_eq_abs] at hC
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

end CobordismLow

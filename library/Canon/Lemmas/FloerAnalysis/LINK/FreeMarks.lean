/-
The marks of a small free pair are marks in its three regions.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.FreeRegions

/-!
# The marks of a small free pair

The centre and the two points a height `η` beyond the edges of the lens on the axis lie in the
lens and in the two bigons.

## Main results

* `FloerAnalysis.Link.isFreeMarks_freeMark`: that statement.
-/

open Set

noncomputable section

namespace FloerAnalysis.Link

/-- The marks lie in the lens and the two bigons. -/
theorem isFreeMarks_freeMark {τ η : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) :
    IsFreeMarks τ (freeMark τ η) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  set σ := Real.sqrt (1 + τ ^ 2)
  have hsq : σ * σ = 1 + τ ^ 2 := Real.mul_self_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg τ))
  have hστ : τ < σ := by nlinarith
  have hσ2 : σ ≤ 1 + τ ^ 2 / 2 := by nlinarith
  have hlow : ∀ y : ℝ, τ * lowerFn τ ((y : ℂ) * Complex.I) = (τ * y + 1) ^ 2 - σ * σ := fun y => by
    simp [lowerFn, Complex.normSq_apply, hsq]
    ring
  have hup : ∀ y : ℝ, upperFn τ ((y : ℂ) * Complex.I) = (y - τ) ^ 2 - σ * σ := fun y => by
    simp [upperFn, Complex.normSq_apply, hsq]
    ring
  refine ⟨hτ0, rfl, ?_, ?_⟩
  · rw [show freeMark τ η 1 = ((-(σ - τ + η) : ℝ) : ℂ) * Complex.I by
      simp [freeMark, σ]; ring]
    constructor
    · refine neg_of_mul_neg_right ?_ hτ0.le
      rw [hlow, sub_neg, ← pow_two]
      exact sq_lt_sq' (by nlinarith [hη.2, mul_le_mul_of_nonneg_left hτ1 hη.1.le])
        (by nlinarith [hη.1])
    · rw [hup]
      nlinarith [hη.1]
  · rw [show freeMark τ η 2 = (((σ - 1) / τ + η : ℝ) : ℂ) * Complex.I from rfl]
    constructor
    · refine pos_of_mul_pos_right ?_ hτ0.le
      rw [hlow, mul_add, mul_div_cancel₀ _ hτ0.ne']
      nlinarith [mul_pos hτ0 hη.1]
    · have h1 : 0 ≤ (σ - 1) / τ := div_nonneg (by linarith) hτ0.le
      have h2 : (σ - 1) / τ ≤ τ / 2 := by
        rw [div_le_iff₀ hτ0]
        linarith
      rw [hup, sub_neg, ← pow_two]
      exact sq_lt_sq' (by linarith [hη.1]) (by linarith [hη.2])

end FloerAnalysis.Link

end

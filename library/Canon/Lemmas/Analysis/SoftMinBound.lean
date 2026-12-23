/-
The smooth minimum is within its scale of the minimum.
-/
import Canon.Lemmas.Analysis.SoftMin

/-!
# The smooth minimum and the minimum

The smooth minimum `Real.softMin e a w` at the scale `e > 0` is at most `min a w`
(`Real.softMin_le_left`, `Real.softMin_le_right`).  Here it is bounded from below: it is at
least `min a w - e`.
-/

/-- The smooth minimum at the scale `e > 0` is less than the minimum by at most `e`. -/
theorem Real.min_sub_le_softMin {e : ℝ} (he : 0 < e) (a w : ℝ) :
    min a w - e ≤ Real.softMin e a w := by
  rcases le_or_gt a (w - e) with h | h
  · rw [Real.softMin_of_le he h]
    have := min_le_left a w
    linarith
  · have h1 := Real.softRamp_sub_softRamp_neg ((a - w) / e)
    have h2 : Real.softRamp (-((a - w) / e)) ≤ 1 := by
      rw [← Real.softRamp_of_ge (le_refl (1 : ℝ))]
      refine Real.monotone_softRamp ?_
      rw [neg_le, le_div_iff₀ he]
      linarith
    have h3 : e * Real.softRamp ((a - w) / e) ≤ e * ((a - w) / e + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    have h4 : e * ((a - w) / e + 1) = a - w + e := by
      field_simp
    have := min_le_right a w
    rw [Real.softMin]
    linarith

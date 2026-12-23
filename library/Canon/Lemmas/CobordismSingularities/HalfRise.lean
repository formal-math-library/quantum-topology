import Canon.Lemmas.CobordismSingularities.ConeCurve

/-!
# The two halves of the rise of a cone

The rise of the curve of a cone is zero between the parameters `-1` and `1`.  Its parts beyond `1`
and before `-1` are smooth functions, only one of which is not zero.

## Main definitions

* `CobordismSingularities.upperRise`, `CobordismSingularities.lowerRise`: the two parts.
-/

open Real
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

/-- The rise of a cone at the parameters from `1` on, zero before. -/
def upperRise (r : ℝ) : ℝ := (r - 1) * smoothTransition (4 * (r - 1))

/-- The rise of a cone at the parameters up to `-1`, zero afterwards. -/
def lowerRise (r : ℝ) : ℝ := (r + 1) * smoothTransition (-(4 * (r + 1)))

/-- The rise is the sum of its halves. -/
theorem upperRise_add_lowerRise (r : ℝ) : upperRise r + lowerRise r = coneRise r := rfl

/-- The lower half is the mirror image of the upper one. -/
theorem lowerRise_eq_neg_upperRise (r : ℝ) : lowerRise r = -upperRise (-r) := by
  rw [lowerRise, upperRise, show 4 * (-r - 1) = -(4 * (r + 1)) by ring]
  ring

/-- The upper half of the rise is smooth. -/
theorem contDiff_upperRise : ContDiff ℝ ∞ upperRise :=
  (contDiff_id.sub contDiff_const).mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- The lower half of the rise is smooth. -/
theorem contDiff_lowerRise : ContDiff ℝ ∞ lowerRise :=
  (contDiff_id.add contDiff_const).mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const)).neg)

/-- The upper half vanishes up to `1`. -/
theorem upperRise_eq_zero {r : ℝ} (h : r ≤ 1) : upperRise r = 0 := by
  rw [upperRise, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The lower half vanishes from `-1` on. -/
theorem lowerRise_eq_zero {r : ℝ} (h : -1 ≤ r) : lowerRise r = 0 := by
  rw [lowerRise, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- From `-1` on the upper half is the rise. -/
theorem upperRise_eq_coneRise {r : ℝ} (h : -1 ≤ r) : upperRise r = coneRise r := by
  rw [← upperRise_add_lowerRise, lowerRise_eq_zero h, add_zero]

/-- Up to `1` the lower half is the rise. -/
theorem lowerRise_eq_coneRise {r : ℝ} (h : r ≤ 1) : lowerRise r = coneRise r := by
  rw [← upperRise_add_lowerRise, upperRise_eq_zero h, zero_add]

/-- The upper half is not negative. -/
theorem upperRise_nonneg (r : ℝ) : 0 ≤ upperRise r := by
  rcases le_total r 1 with h | h
  · rw [upperRise_eq_zero h]
  · rw [upperRise_eq_coneRise (by linarith)]
    exact coneRise_nonneg (by linarith)

/-- The lower half is not positive. -/
theorem lowerRise_nonpos (r : ℝ) : lowerRise r ≤ 0 := by
  rw [lowerRise_eq_neg_upperRise, neg_nonpos]
  exact upperRise_nonneg _

/-- Up to `1` the rise is not positive. -/
theorem coneRise_nonpos {r : ℝ} (h : r ≤ 1) : coneRise r ≤ 0 := by
  rw [← lowerRise_eq_coneRise h]
  exact lowerRise_nonpos r

/-- The square of the rise does not increase up to `1`. -/
theorem coneRise_mul_deriv_nonpos {r : ℝ} (h : r ≤ 1) : coneRise r * deriv coneRise r ≤ 0 := by
  by_cases h0 : coneRise r = 0
  · rw [h0, zero_mul]
  · exact mul_nonpos_of_nonpos_of_nonneg (coneRise_nonpos h)
      (deriv_coneRise_pos_of_ne_zero h0).le

/-- At every parameter one of the halves vanishes. -/
theorem upperRise_mul_lowerRise (r : ℝ) : upperRise r * lowerRise r = 0 := by
  rcases le_total r 1 with h | h
  · rw [upperRise_eq_zero h, zero_mul]
  · rw [lowerRise_eq_zero (by linarith), mul_zero]

/-- The upper half has positive speed where it is not zero. -/
theorem deriv_upperRise_pos {r : ℝ} (h : upperRise r ≠ 0) : 0 < deriv upperRise r := by
  have h1 : 1 < r := by
    by_contra h'
    exact h (upperRise_eq_zero (not_lt.1 h'))
  have : upperRise =ᶠ[nhds r] coneRise :=
    Filter.mem_of_superset (Ioi_mem_nhds (show -1 < r by linarith)) fun t ht =>
      upperRise_eq_coneRise (le_of_lt ht)
  rw [this.deriv_eq]
  exact deriv_coneRise_pos h1

/-- The lower half has positive speed where it is not zero. -/
theorem deriv_lowerRise_pos {r : ℝ} (h : lowerRise r ≠ 0) : 0 < deriv lowerRise r := by
  have h1 : r < -1 := by
    by_contra h'
    exact h (lowerRise_eq_zero (not_lt.1 h'))
  have : lowerRise =ᶠ[nhds r] coneRise :=
    Filter.mem_of_superset (Iio_mem_nhds (show r < 1 by linarith)) fun t ht =>
      lowerRise_eq_coneRise (le_of_lt ht)
  rw [this.deriv_eq]
  refine deriv_coneRise_pos_of_ne_zero ?_
  rwa [← lowerRise_eq_coneRise (by linarith)]

/-- The square of the upper half does not decrease. -/
theorem upperRise_mul_deriv_nonneg (r : ℝ) : 0 ≤ upperRise r * deriv upperRise r := by
  by_cases h : upperRise r = 0
  · rw [h, zero_mul]
  · exact mul_nonneg (upperRise_nonneg r) (deriv_upperRise_pos h).le

/-- The square of the lower half does not increase. -/
theorem lowerRise_mul_deriv_nonpos (r : ℝ) : lowerRise r * deriv lowerRise r ≤ 0 := by
  by_cases h : lowerRise r = 0
  · rw [h, zero_mul]
  · exact mul_nonpos_of_nonpos_of_nonneg (lowerRise_nonpos r) (deriv_lowerRise_pos h).le

/-- The upper half is positive only beyond `1`. -/
theorem one_lt_of_upperRise_ne_zero {r : ℝ} (h : upperRise r ≠ 0) : 1 < r :=
  lt_of_not_ge fun hr => h (upperRise_eq_zero hr)

/-- The upper half rises to the places where it is not zero. -/
theorem upperRise_lt_upperRise {r s : ℝ} (h : r < s) (hs : upperRise s ≠ 0) :
    upperRise r < upperRise s := by
  have h1 := one_lt_of_upperRise_ne_zero hs
  rcases le_or_gt r 1 with hr | hr
  · rw [upperRise_eq_zero hr]
    exact (upperRise_nonneg s).lt_of_ne' hs
  · have h₁ : 0 < smoothTransition (4 * (r - 1)) := smoothTransition.pos_of_pos (by linarith)
    have h₂ : smoothTransition (4 * (r - 1)) ≤ smoothTransition (4 * (s - 1)) :=
      smoothTransition.monotone (by linarith)
    unfold upperRise
    nlinarith

/-- The upper half does not fall. -/
theorem monotone_upperRise : Monotone upperRise := fun r s h => by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_cases hs : upperRise s = 0
  · rcases le_or_gt r 1 with hr | hr
    · rw [upperRise_eq_zero hr, hs]
    · have := smoothTransition.pos_of_pos (show 0 < 4 * (s - 1) by linarith)
      exact absurd hs (mul_pos (by linarith) this).ne'
  · exact (upperRise_lt_upperRise h hs).le

/-- The lower half rises from the places where it is not zero. -/
theorem lowerRise_lt_lowerRise {r s : ℝ} (h : r < s) (hr : lowerRise r ≠ 0) :
    lowerRise r < lowerRise s := by
  rw [lowerRise_eq_neg_upperRise] at hr
  rw [lowerRise_eq_neg_upperRise, lowerRise_eq_neg_upperRise, neg_lt_neg_iff]
  exact upperRise_lt_upperRise (neg_lt_neg h) (neg_ne_zero.1 hr)

/-- The square of the lower half does not rise. -/
theorem lowerRise_sq_le {r s : ℝ} (h : r ≤ s) : lowerRise s ^ 2 ≤ lowerRise r ^ 2 := by
  rw [lowerRise_eq_neg_upperRise, lowerRise_eq_neg_upperRise, neg_sq, neg_sq]
  exact pow_le_pow_left₀ (upperRise_nonneg _) (monotone_upperRise (neg_le_neg h)) 2

/-- The speed of the square of the rise is the sum of those of its halves. -/
theorem coneRise_mul_deriv (r : ℝ) : coneRise r * deriv coneRise r =
    upperRise r * deriv upperRise r + lowerRise r * deriv lowerRise r := by
  have hsq : coneRise ^ 2 = upperRise ^ 2 + lowerRise ^ 2 := funext fun r => by
    rw [Pi.add_apply, Pi.pow_apply, Pi.pow_apply, Pi.pow_apply, ← upperRise_add_lowerRise]
    linear_combination 2 * upperRise_mul_lowerRise r
  have h₁ := ((contDiff_coneRise.differentiable (by simp)) r).hasDerivAt.pow 2
  have h₂ := (((contDiff_upperRise.differentiable (by simp)) r).hasDerivAt.pow 2).add
    (((contDiff_lowerRise.differentiable (by simp)) r).hasDerivAt.pow 2)
  rw [hsq] at h₁
  have := h₁.unique h₂
  norm_num at this
  linarith

end CobordismSingularities

/-
The retraction of the deep part of an end of the strip to the arc at which it begins.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck

/-!
# Cutting off an end

The arc of the disc at a height `c` is part of a circle with centre `i / c`.  Pushing the points
beyond it towards that circle along the rays from the centre gives a retraction of the disc that
keeps everything before the arc and carries the end behind it into the arc.

## Main results

* `FloerAnalysis.exists_endRetraction`: the retraction.
-/

open Complex Filter Set Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The height of a point, read from its distance to the centre of the arc at a height. -/
theorem sq_norm_sub_center (c : ℝ) (z : ℂ) :
    ‖z - ((c⁻¹ : ℝ) : ℂ) * I‖ ^ 2 =
      c⁻¹ ^ 2 - 1 + (1 + normSq z) * (1 - c⁻¹ * discHeight z) := by
  have hn : (1 : ℝ) + normSq z ≠ 0 := by linarith [normSq_nonneg z]
  rw [← normSq_eq_norm_sq, mul_sub, mul_one, mul_left_comm, discHeight, mul_div_assoc',
    mul_div_cancel_left₀ _ hn]
  simp [normSq_apply]
  ring

/-- The projection of a point of the disc beyond an arc towards the arc stays in the disc. -/
theorem norm_sub_center_projection_le {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((σ / c : ℝ) : ℂ) * I + ((√(c⁻¹ ^ 2 - 1) / min √(c⁻¹ ^ 2 - 1)
      ‖z - ((σ / c : ℝ) : ℂ) * I‖ : ℝ) : ℂ) * (z - ((σ / c : ℝ) : ℂ) * I)‖ ≤ 1 := by
  set k := σ / c
  set R := √(c⁻¹ ^ 2 - 1) with hR
  have hk : k ^ 2 = c⁻¹ ^ 2 := by
    rcases hσ with rfl | rfl <;> simp [k, div_eq_mul_inv]
  have hk1 : 1 < c⁻¹ := (one_lt_inv₀ hc).2 hc1
  have hR2 : R ^ 2 = k ^ 2 - 1 := by rw [hk, hR, Real.sq_sqrt (by nlinarith)]
  have hR0 : 0 < R := Real.sqrt_pos.2 (by nlinarith)
  set m := ‖z - (k : ℂ) * I‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 fun h => by
    rw [sub_eq_zero] at h
    rw [h] at hz
    simp at hz
    nlinarith [sq_abs k, abs_nonneg k]
  rcases le_or_gt R m with hle | hlt
  · rw [min_eq_left hle, div_self hR0.ne', ofReal_one, one_mul, add_sub_cancel]
    exact hz
  rw [min_eq_right hlt.le]
  have hz2 : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg z) hz
  have hm2 : m ^ 2 = z.re * z.re + (z.im - k) * (z.im - k) := by
    rw [hm, ← normSq_eq_norm_sq]
    simp [normSq_apply]
  -- the ray leaves the circle inside the disc
  have hkey : R * m ≤ k ^ 2 - k * z.im := by
    have hR' := mul_self_nonneg (k * z.im - 1)
    have hpos : 0 ≤ k ^ 2 - k * z.im := by
      nlinarith [sq_nonneg (k - z.im), hm2, mul_self_nonneg z.re, hlt, hm0.le, hR2]
    refine le_of_pow_le_pow_left₀ two_ne_zero hpos ?_
    rw [mul_pow, hR2, hm2]
    nlinarith
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq]
  simp only [normSq_apply, add_re, mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im, add_im,
    mul_im, sub_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
  have hexp : (R / m * z.re) * (R / m * z.re) + (k + R / m * (z.im - k)) *
      (k + R / m * (z.im - k)) = k ^ 2 + R ^ 2 - 2 * (R / m) * (k ^ 2 - k * z.im) := by
    field_simp
    linear_combination -R ^ 2 * hm2
  have h2 : R ^ 2 ≤ R / m * (k ^ 2 - k * z.im) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith
  nlinarith

/-- **The retraction.**  It keeps the points before the depth `d` of the end given by `σ` and
carries the deeper ones into the arc at that depth. -/
theorem exists_endRetraction {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {d : ℝ} (hd : 0 < d) :
    ∃ q : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1),
      (∀ z : Metric.closedBall (0 : ℂ) 1,
        σ * discHeight (z : ℂ) ≤ Real.tanh (π * d) → q z = z) ∧
      (∀ s t, t ≤ d → q (endPoint 1 σ (s, t)) = endPoint 1 σ (s, t)) ∧
      ∀ s t, d ≤ t → ∃ s', q (endPoint 1 σ (s, t)) = endPoint 1 σ (s', d) := by
  set c := Real.tanh (π * d) with hc_def
  have hc : 0 < c := by simpa using strictMono_tanh (mul_pos Real.pi_pos hd)
  have hc1 : c < 1 := Real.tanh_lt_one _
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set C : ℂ := ((σ / c : ℝ) : ℂ) * I with hC
  set R := √(c⁻¹ ^ 2 - 1) with hR
  have hk1 : 1 < c⁻¹ := (one_lt_inv₀ hc).2 hc1
  have hR0 : 0 < R := Real.sqrt_pos.2 (by nlinarith)
  have hne : ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) - C ≠ 0 := fun z h => by
    have hz := mem_closedBall_zero_iff.1 z.2
    rw [sub_eq_zero.1 h, hC] at hz
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hc] at hz <;>
      exact absurd hz (not_le.2 (by simpa [one_div] using hk1))
  set q : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨C + ((R / min R ‖(z : ℂ) - C‖ : ℝ) : ℂ) * ((z : ℂ) - C), mem_closedBall_zero_iff.2
      (norm_sub_center_projection_le hc hc1 hσ (mem_closedBall_zero_iff.1 z.2))⟩,
      Continuous.subtype_mk (continuous_const.add ((continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun z =>
          (lt_min hR0 (norm_pos_iff.2 (hne z))).ne')).mul (by fun_prop))) _⟩
  -- beyond the arc is inside the circle
  have hside : ∀ z : ℂ, R ≤ ‖z - C‖ ↔ σ * discHeight z ≤ c := fun z => by
    rw [← pow_le_pow_iff_left₀ hR0.le (norm_nonneg _) two_ne_zero, hR,
      Real.sq_sqrt (by nlinarith), hC,
      show ((σ / c : ℝ) : ℂ) = (((c * σ)⁻¹ : ℝ) : ℂ) by
        rcases hσ with rfl | rfl <;> simp [div_eq_mul_inv],
      sq_norm_sub_center]
    have hn : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
    have hinv : (c * σ)⁻¹ = σ / c := by
      rcases hσ with rfl | rfl <;> simp [div_eq_mul_inv]
    have hsq : (σ / c) ^ 2 = c⁻¹ ^ 2 := by
      rcases hσ with rfl | rfl <;> simp [div_eq_mul_inv]
    rw [hinv, hsq, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hn, sub_nonneg,
      div_mul_eq_mul_div, div_le_one hc]
  have hkeep : ∀ z : Metric.closedBall (0 : ℂ) 1, σ * discHeight (z : ℂ) ≤ c → q z = z :=
    fun z hz => Subtype.ext (by
      change C + ((R / min R ‖(z : ℂ) - C‖ : ℝ) : ℂ) * ((z : ℂ) - C) = z
      rw [min_eq_left ((hside _).2 hz), div_self hR0.ne', ofReal_one, one_mul, add_sub_cancel])
  have hh : ∀ s t, σ * discHeight (endPoint 1 σ (s, t) : ℂ) = Real.tanh (π * t) := fun s t => by
    have e := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) σ s t).2
    rw [Circle.coe_one, one_mul] at e
    rw [e]
    rcases hσ with rfl | rfl <;> simp [Real.tanh_neg]
  refine ⟨q, hkeep, fun s t ht => hkeep _ (by rw [hh]; exact tanh_pi_mul_le ht),
    fun s t ht => ?_⟩
  set z := endPoint 1 σ (s, t)
  have hzc : σ * discHeight (q z : ℂ) = c := by
    rcases eq_or_lt_of_le ((tanh_pi_mul_le ht).trans_eq (hh s t).symm) with he | he
    · rw [hkeep _ he.ge]
      exact he.symm
    · have hlt : ‖(z : ℂ) - C‖ < R := not_le.1 fun h => he.not_ge ((hside _).1 h)
      have hm0 := norm_pos_iff.2 (hne z)
      have hq : ‖(q z : ℂ) - C‖ = R := by
        change ‖C + ((R / min R ‖(z : ℂ) - C‖ : ℝ) : ℂ) * ((z : ℂ) - C) - C‖ = R
        rw [min_eq_right hlt.le, add_sub_cancel_left, norm_mul, norm_real,
          Real.norm_of_nonneg (div_nonneg hR0.le hm0.le), div_mul_cancel₀ _ hm0.ne']
      refine le_antisymm ((hside _).1 hq.ge) ?_
      by_contra hcon
      have h1 := (hside (q z : ℂ)).2 (le_of_lt (not_le.1 hcon))
      have h2 := sq_norm_sub_center (c * σ) (q z : ℂ)
      rw [show (((c * σ)⁻¹ : ℝ) : ℂ) * I = C by
        rw [hC]; rcases hσ with rfl | rfl <;> simp [div_eq_mul_inv], hq, hR,
        Real.sq_sqrt (by nlinarith)] at h2
      have h3 : (1 + normSq (q z : ℂ)) * (1 - (c * σ)⁻¹ * discHeight (q z : ℂ)) = 0 := by
        have hsq : (c * σ)⁻¹ ^ 2 = c⁻¹ ^ 2 := by rcases hσ with rfl | rfl <;> simp
        rw [hsq] at h2
        linarith
      rw [mul_eq_zero, or_iff_right (by linarith [normSq_nonneg (q z : ℂ)]), sub_eq_zero,
        mul_inv, ← one_div c, show σ⁻¹ = σ by rcases hσ with rfl | rfl <;> norm_num] at h3
      refine hcon (le_of_eq ?_)
      field_simp at h3
      linarith
  have hne' : ∀ w : ℂ, σ * discHeight w = c → w ≠ σ * I ∧ w ≠ -(σ * I) := fun w hw => by
    constructor <;> rintro rfl <;> rcases hσ with rfl | rfl <;>
      simp [discHeight_I, discHeight_neg_I] at hw <;> linarith
  obtain ⟨hn1, hn2⟩ := hne' _ hzc
  obtain ⟨s', t', e⟩ := exists_endPoint_eq 1 hσ (z := q z) (by simpa using hn1) (by simpa using hn2)
  refine ⟨s', ?_⟩
  rw [← e, hh] at hzc
  have : t' = d := mul_left_cancel₀ Real.pi_ne_zero (strictMono_tanh.injective hzc)
  rw [← e, this]

end FloerAnalysis

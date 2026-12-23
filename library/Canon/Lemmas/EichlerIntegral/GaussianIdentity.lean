import Canon.Lemmas.EichlerIntegral.RayIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The series as a combination of two ray integrals

A Gaussian is a Fourier integral of a Gaussian, so the series of `ψ` at a point of the imaginary
axis is a Gaussian average of the boundary values of the generating function; both halves of the
real axis are rotated away from the poles.

## Main results

* `EichlerIntegral.series_ofReal_mul_I`
* `EichlerIntegral.rayIntegral_sub_eq_series`
-/

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {j : ℕ} (ψ : ZMod M → ℂ)

/-- The normalised finite Fourier transform `M ^ (-1/2) ∑ ψ(r) exp (2 π i r k / M)`. -/
def finFourier (ψ : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  (Real.sqrt M : ℂ)⁻¹ * ∑ r, ψ r * ZMod.stdAddChar (r * k)

/-- A Gaussian times a power of degree at most one is integrable. -/
theorem integrable_pow_mul_gauss (hj : j ≤ 1) {b : ℂ} (hb : 0 < b.re) :
    Integrable fun u : ℝ => cexp (-b * (u : ℂ) ^ 2) * (u : ℂ) ^ j := by
  interval_cases j
  · simpa using integrable_cexp_neg_mul_sq hb
  · simpa [mul_comm] using integrable_mul_cexp_neg_mul_sq hb

/-- A Gaussian with at most one power as a Fourier integral. -/
theorem pow_mul_exp_neg_eq_integral (hj : j ≤ 1) {b : ℝ} (hb : 0 < b) (n : ℂ) :
    n ^ j * cexp (-n ^ 2 / (4 * b)) = (Real.sqrt (b / Real.pi) : ℂ) * (-2 * I * b) ^ j *
      ∫ u : ℝ, cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ j * cexp (I * n * u) := by
  have hbre : 0 < (b : ℂ).re := by simpa using hb
  have hsq : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h0 : (Real.sqrt (b / Real.pi) : ℂ) *
      ∫ u : ℝ, cexp (-(b : ℂ) * (u : ℂ) ^ 2) * cexp (I * n * u) = cexp (-n ^ 2 / (4 * b)) := by
    rw [show (fun u : ℝ => cexp (-(b : ℂ) * (u : ℂ) ^ 2) * cexp (I * n * u)) =
        fun u : ℝ => cexp (I * n * u) * cexp (-(b : ℂ) * (u : ℂ) ^ 2) from
      funext fun u => mul_comm _ _, fourierIntegral_gaussian hbre n, hsq, ← mul_assoc,
      ← ofReal_mul, ← Real.sqrt_mul (by positivity),
      div_mul_div_cancel₀ Real.pi_ne_zero, div_self hb.ne', Real.sqrt_one, ofReal_one, one_mul]
  interval_cases j
  · simpa using h0.symm
  set f : ℝ → ℂ := fun u => cexp (-(b : ℂ) * (u : ℂ) ^ 2 + I * n * u)
  have hf : Integrable f := by simpa [f] using integrable_cexp_quadratic hbre (I * n) 0
  have huf : Integrable fun u : ℝ => (u : ℂ) * f u := by
    have hb2 : 0 < ((b / 2 : ℝ) : ℂ).re := by simpa using half_pos hb
    have hg := (integrable_cexp_quadratic hb2 (I * n) 0).bdd_mul
      (f := fun u : ℝ => (u : ℂ) * cexp (-((b / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))
      (c := Real.exp (1 / (b / 2))) (by fun_prop) (Eventually.of_forall fun u => ?_)
    · refine hg.congr (Eventually.of_forall fun u => ?_)
      simp only [f, mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    · have := norm_exp_mul_pow_le (j := 1) le_rfl (b := ((b / 2 : ℝ) : ℂ)) (v := (u : ℂ))
        (half_pos hb) (by rw [norm_real, Real.norm_eq_abs, sq_abs, ← ofReal_pow, re_ofReal_mul,
          ofReal_re])
      rw [pow_one, mul_comm] at this
      exact this.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))))
  have hd : ∀ u : ℝ, HasDerivAt f (-2 * b * ((u : ℂ) * f u) + I * n * f u) u := fun u => by
    have h := (((((hasDerivAt_id (u : ℂ)).pow 2).const_mul (-(b : ℂ))).add
      ((hasDerivAt_id (u : ℂ)).const_mul (I * n))).cexp).comp_ofReal
    exact h.congr_deriv (by simp [f]; ring)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((huf.const_mul _).add (hf.const_mul _)) hf
  rw [integral_add (huf.const_mul _) (hf.const_mul _), integral_const_mul,
    integral_const_mul] at hzero
  have he : ∀ u : ℝ, cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ 1 * cexp (I * n * u) =
      (u : ℂ) * f u := fun u => by
    simp only [f, pow_one, Complex.exp_add]
    ring
  have he0 : ∀ u : ℝ, cexp (-(b : ℂ) * (u : ℂ) ^ 2) * cexp (I * n * u) = f u := fun u => by
    simp only [f, Complex.exp_add]
  simp only [he0] at h0
  simp only [pow_one] at he ⊢
  simp only [he]
  rw [← h0]
  linear_combination (-(I * (Real.sqrt (b / Real.pi) : ℂ))) * hzero +
    (n * (Real.sqrt (b / Real.pi) : ℂ) * ∫ u : ℝ, f u) * I_sq

/-- The damped series as a Gaussian average of the generating function. -/
theorem tsum_damped_eq_integral (hj : j ≤ 1) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∑' n : ℕ, (n : ℂ) ^ j * ψ n * cexp (-(ε : ℂ) * n) * cexp (-(n : ℂ) ^ 2 / (4 * b)) =
      (Real.sqrt (b / Real.pi) : ℂ) * (-2 * I * b) ^ j *
        ∫ u : ℝ, cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ j * gen ψ (ε - I * u) := by
  have hbre : 0 < (b : ℂ).re := by simpa using hb
  set F : ℕ → ℝ → ℂ := fun n u => cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ j *
    (ψ n * cexp (-(n : ℂ) * (ε - I * u))) with hF
  have hnorm : ∀ n u, ‖F n u‖ = ‖ψ n‖ * Real.exp (-ε * n) *
      ‖cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ j‖ := fun n u => by
    have he : ‖cexp (-(n : ℂ) * (ε - I * u))‖ = Real.exp (-ε * n) := by
      rw [norm_exp]
      simp [mul_comm]
    simp only [hF, norm_mul, he]
    ring
  have hint : ∀ n, Integrable (F n) := fun n => by
    refine (((integrable_pow_mul_gauss hj hbre).norm).const_mul
      (‖ψ n‖ * Real.exp (-ε * n))).mono' (by fun_prop) (Eventually.of_forall fun u => (hnorm n u).le)
  have hsum : Summable fun n => ∫ u, ‖F n u‖ := by
    simp only [hnorm, integral_const_mul]
    refine Summable.mul_right _ (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_mul_exp_neg_nat_mul 0 hε).mul_left (∑ r, ‖ψ r‖)))
    rw [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_sum ψ _) (Real.exp_pos _).le
  have hgen : ∀ u : ℝ, cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ j * gen ψ (ε - I * u) =
      ∑' n, F n u := fun u => by
    rw [← (hasSum_gen ψ (s := ε - I * u) (by simpa using hε)).tsum_eq]
    exact tsum_mul_left.symm
  simp only [hgen]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : ∀ u : ℝ, F n u = ψ n * cexp (-(ε : ℂ) * n) *
      (cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ j * cexp (I * n * u)) := fun u => by
    simp only [hF]
    rw [show -(n : ℂ) * (ε - I * u) = -(ε : ℂ) * n + I * n * u by ring, Complex.exp_add]
    ring
  simp only [this, integral_const_mul]
  rw [mul_assoc ((n : ℂ) ^ j), mul_comm _ (cexp (-(n : ℂ) ^ 2 / (4 * b))), ← mul_assoc,
    mul_comm (cexp (-(n : ℂ) ^ 2 / (4 * b))), pow_mul_exp_neg_eq_integral hj hb]
  ring

/-- One half of the real axis rotated away from the poles, with damping `ε` removed. -/
theorem tendsto_integral_Ioi_damped (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) {b : ℝ} (hb : 0 < b)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 4) :
    Tendsto (fun ε : ℝ => ∫ s in Ioi (0 : ℝ),
        cexp (-(b : ℂ) * (s : ℂ) ^ 2) * (s : ℂ) ^ j * gen ψ (ε + σ * I * s)) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) * (cexp ((-σ * β : ℝ) * I) * s) ^ 2) *
        (cexp ((-σ * β : ℝ) * I) * s) ^ j *
          gen ψ (σ * I * (cexp ((-σ * β : ℝ) * I) * s)) * cexp ((-σ * β : ℝ) * I))) := by
  set a := b * Real.cos (2 * β) with ha
  have ha0 : 0 < a := mul_pos hb (two_mul_beta_cos_pos hβ0 hβ)
  have hπ := Real.pi_pos
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hσabs : |-σ * β| = β := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hβ0]
  have hnorm : ∀ w : ℂ, |w.im| ≤ β → ‖cexp (-(b : ℂ) * cexp w ^ 2) * cexp w ^ j‖ ≤
      Real.exp (1 / a) * Real.exp (-Real.exp w.re) := fun w hw => by
    rw [← norm_exp]
    exact norm_exp_mul_pow_le hj ha0 (gauss_re_ge hb hβ hw)
  -- the damped argument stays in the half plane `ε ≤ re`
  have hre : ∀ ε : ℝ, ∀ w : ℂ, w.im ∈ uIcc 0 (-σ * β) →
      ε ≤ ((ε : ℂ) + σ * I * cexp w).re := by
    intro ε w hw
    rw [mul_assoc, add_re, ofReal_re, re_ofReal_mul, I_mul_re, exp_im, le_add_iff_nonneg_right]
    rcases hσ with rfl | rfl
    · rw [uIcc_of_ge (by linarith), mem_Icc] at hw
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hw.2 (by linarith)
      nlinarith [Real.exp_pos w.re]
    · rw [uIcc_of_le (by linarith), mem_Icc] at hw
      have := Real.sin_nonneg_of_nonneg_of_le_pi hw.1 (by linarith)
      nlinarith [Real.exp_pos w.re]
  have hmem : ∀ w : ℂ, w.im ∈ uIcc 0 (-σ * β) → |w.im| ≤ β := fun w hw => by
    have := Set.abs_sub_left_of_mem_uIcc hw
    rwa [sub_zero, sub_zero, hσabs] at this
  have hrot : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) * (cexp ((-σ * β : ℝ) * I) * s) ^ 2) *
        (cexp ((-σ * β : ℝ) * I) * s) ^ j *
          gen ψ (ε + σ * I * (cexp ((-σ * β : ℝ) * I) * s)) * cexp ((-σ * β : ℝ) * I)) =
      ∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) * (s : ℂ) ^ 2) * (s : ℂ) ^ j *
        gen ψ (ε + σ * I * s) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    refine (integral_Ioi_eq_rotate
      (h := fun v => cexp (-(b : ℂ) * v ^ 2) * v ^ j * gen ψ (ε + σ * I * v))
      (C := Real.exp (1 / a) * ((∑ r, ‖ψ r‖) / (1 - Real.exp (-(M * ε)))))
      (fun w hw => ?_) (fun w hw => ?_)).symm
    · refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.comp _
        (differentiableAt_gen ψ (one_sub_exp_ne_zero ?_)) (by fun_prop))
      exact (hε.trans_le (hre ε w hw)).ne'
    · rw [norm_mul]
      calc _ ≤ Real.exp (1 / a) * Real.exp (-Real.exp w.re) *
            ((∑ r, ‖ψ r‖) / (1 - Real.exp (-(M * ε)))) :=
          mul_le_mul (hnorm w (hmem w hw)) (norm_gen_le ψ hε (hre ε w hw)) (norm_nonneg _)
            (by positivity)
        _ = _ := by ring
  refine Tendsto.congr' hrot ?_
  obtain ⟨C, hC0, hC⟩ := exists_norm_gen_le_cone ψ hm hsin
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => Real.exp (1 / a) * C * Real.exp (-s)) ?_ ?_
    ((integrableOn_exp_neg_Ioi 0).const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    refine ContinuousOn.aestronglyMeasurable (fun s (hs : 0 < s) =>
      ContinuousAt.continuousWithinAt ?_) measurableSet_Ioi
    refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) (ContinuousAt.comp
      (differentiableAt_gen ψ (one_sub_exp_ne_zero ?_)).continuousAt (by fun_prop))) (by fun_prop)
    have := hre ε ((Real.log s : ℂ) + (-σ * β : ℝ) * I) (by simp)
    rw [exp_ofReal_add, Real.exp_log hs] at this
    exact (hε.trans_le this).ne'
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) => ?_
    have h1 := hnorm ((Real.log s : ℂ) + (-σ * β : ℝ) * I) (by simpa using hσabs.le)
    rw [exp_ofReal_add, Real.exp_log hs,
      show Real.exp ((Real.log s : ℂ) + (-σ * β : ℝ) * I).re = s by simp [Real.exp_log hs]] at h1
    have h2 : ‖gen ψ ((ε : ℂ) + σ * I * (cexp ((-σ * β : ℝ) * I) * s))‖ ≤ C := by
      have him : |((ε : ℂ) + σ * I * (cexp ((-σ * β : ℝ) * I) * s)).im| ≤ s := by
        rw [mul_assoc, add_im, ofReal_im, zero_add, im_ofReal_mul, I_mul_im,
          exp_ofReal_mul_I_mul_re, abs_mul, abs_mul, abs_of_pos hs]
        rcases hσ with rfl | rfl <;>
          simpa using mul_le_of_le_one_left hs.le (Real.abs_cos_le_one _)
      have hre' : ε + Real.sin β * s = ((ε : ℂ) + σ * I * (cexp ((-σ * β : ℝ) * I) * s)).re := by
        rw [mul_assoc, add_re, ofReal_re, re_ofReal_mul, I_mul_re, exp_ofReal_mul_I_mul_im]
        rcases hσ with rfl | rfl <;> simp
      refine hC _ (by rw [← hre']; nlinarith [mul_le_mul_of_nonneg_left him hsin.le]) fun h => ?_
      rw [h, zero_re] at hre'
      nlinarith [mul_pos hsin hs]
    rw [norm_mul _ (cexp _), norm_exp_ofReal_mul_I, mul_one, norm_mul]
    calc _ ≤ Real.exp (1 / a) * Real.exp (-s) * C :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) => ?_
    refine ((tendsto_const_nhds.mul ?_).mul_const _).mono_left nhdsWithin_le_nhds
    have hc : ContinuousAt (fun ε : ℝ => gen ψ ((ε : ℂ) + σ * I * (cexp ((-σ * β : ℝ) * I) * s)))
        0 := by
      refine ContinuousAt.comp (differentiableAt_gen ψ (one_sub_exp_ne_zero ?_)).continuousAt
        (by fun_prop)
      rw [mul_assoc, add_re, ofReal_re, zero_add, re_ofReal_mul, I_mul_re,
        exp_ofReal_mul_I_mul_im]
      rcases hσ with rfl | rfl <;> simp [hsin.ne', hs.ne']
    simpa using hc.tendsto

/-- The series on the imaginary axis as a combination of the two ray integrals. -/
theorem series_ofReal_mul_I (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) {p : ℂ}
    (hp : ∀ r, ψ (-r) = p * ψ r) (h0 : ψ 0 = 0) {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 4)
    {t : ℝ} (ht : 0 < t) :
    series j ψ (t * I) =
      (Real.sqrt (M / (4 * Real.pi * t) / Real.pi) : ℂ) *
        (-2 * I * (M / (4 * Real.pi * t) : ℝ)) ^ j *
        (rayIntegral ψ j β (M / (4 * Real.pi * t) : ℝ) +
          (-1) ^ (j + 1) * p * rayIntegral ψ j (-β) (M / (4 * Real.pi * t) : ℝ)) := by
  set b : ℝ := M / (4 * Real.pi * t) with hb
  have hb0 : 0 < b := div_pos natCast_pos' (by positivity)
  have hexp : ∀ n : ℕ, cexp (Real.pi * I * (n : ℂ) ^ 2 * (t * I) / M) =
      cexp (-(n : ℂ) ^ 2 / (4 * b)) := fun n => by
    congr 1
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hb]
    push_cast
    field_simp
    linear_combination ((n : ℂ) ^ 2) * I_sq
  have him : 0 < ((t : ℂ) * I).im := by simpa using ht
  have hlhs : Tendsto (fun ε : ℝ => ∑' n : ℕ, (n : ℂ) ^ j * ψ n * cexp (-(ε : ℂ) * n) *
      cexp (-(n : ℂ) ^ 2 / (4 * b))) (𝓝[>] 0) (𝓝 (series j ψ (t * I))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_series j ψ him).norm (fun n => ?_) ?_
    · refine (Continuous.tendsto' (by fun_prop) _ _ ?_).mono_left nhdsWithin_le_nhds
      simp [hexp]
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε) n
      rw [hexp, mul_right_comm, norm_mul (_ * _) (cexp (-(ε : ℂ) * n))]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)
  refine tendsto_nhds_unique hlhs ((Tendsto.congr' ?_
    (((tendsto_integral_Ioi_damped (j := j) ψ hj hm hb0 (σ := -1) (Or.inr rfl) hβ0 hβ).add
      ((tendsto_integral_Ioi_damped (j := j) ψ hj hm hb0 (σ := 1) (Or.inl rfl) hβ0 hβ).const_mul
        ((-1 : ℂ) ^ j))).const_mul ((Real.sqrt (b / Real.pi) : ℂ) * (-2 * I * b) ^ j))).trans
      (le_of_eq ?_))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    rw [tsum_damped_eq_integral ψ hj hb0 hε]
    congr 1
    set f : ℝ → ℂ := fun u => cexp (-(b : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ j * gen ψ (ε - I * u)
    have hgc : Continuous fun u : ℝ => gen ψ ((ε : ℂ) - I * u) :=
      continuous_iff_continuousAt.2 fun u => ContinuousAt.comp
        (differentiableAt_gen ψ (one_sub_exp_ne_zero (by simpa using hε.ne'))).continuousAt
          (by fun_prop)
    have hf : Integrable f := (integrable_pow_mul_gauss hj (b := (b : ℂ)) (by simpa using hb0)
      ).mul_bdd hgc.aestronglyMeasurable
        (Eventually.of_forall fun u => norm_gen_le ψ hε (s := ε - I * u) (by simp))
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hf.integrableOn hf.integrableOn,
      ← integral_const_mul, show (∫ u in Iic (0 : ℝ), f u) = ∫ s in Ioi (0 : ℝ), f (-s) by
        rw [integral_comp_neg_Ioi, neg_zero], add_comm (∫ s in Ioi (0 : ℝ), f (-s))]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [f, sub_eq_add_neg]
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [f, ofReal_neg, ofReal_one, one_mul, neg_sq, mul_neg, sub_neg_eq_add]
      rw [show (-(u : ℂ)) ^ j = (-1) ^ j * (u : ℂ) ^ j from neg_pow _ _]
      ring
  · refine congr_arg 𝓝 ?_
    congr 1
    simp only [neg_neg, one_mul, neg_mul, mul_comm (-1 : ℝ)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp [kernel]
    · rw [rayIntegral, pow_succ, mul_assoc ((-1 : ℂ) ^ j), mul_assoc ((-1 : ℂ) ^ j),
        ← integral_const_mul ((-1 : ℂ) * p)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      have h := gen_neg ψ hp h0 (-I * (cexp ((-β : ℝ) * I) * s))
      simp only [kernel, ofReal_one, one_mul, mul_neg_one, neg_mul]
      simp only [neg_mul] at h
      generalize cexp ((-β : ℝ) * I) * (s : ℂ) = v at h ⊢
      rw [show -(-(I * v)) = I * v by ring] at h
      rw [h]
      ring

/-- The residues of the two rays form the series of the finite Fourier transform. -/
theorem rayIntegral_sub_eq_series (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) {p : ℂ}
    (hp : ∀ r, ψ (-r) = p * ψ r) (h0 : ψ 0 = 0) {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 4)
    {t : ℝ} (ht : 0 < t) :
    rayIntegral ψ j (-β) (M / (4 * Real.pi * t) : ℝ) -
        rayIntegral ψ j β (M / (4 * Real.pi * t) : ℝ) =
      -(2 * Real.pi / Real.sqrt M) * (2 * Real.pi / M) ^ j *
        series j (finFourier ψ) (I / t) := by
  rw [rayIntegral_sub_rayIntegral ψ hj hm hp h0 hβ0 hβ (div_pos natCast_pos' (by positivity)),
    series, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsq : (Real.sqrt M : ℂ) * Real.sqrt M = M := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M), ofReal_natCast]
  have hnum : num ψ (-I * pole M n) = Real.sqrt M * finFourier ψ (n : ZMod M) := by
    rw [finFourier, ← mul_assoc, mul_inv_cancel₀ (by simp [NeZero.ne M]), one_mul, num]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have : r * (n : ZMod M) = (((r.val : ℤ) * n : ℤ) : ZMod M) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.stdAddChar_coe]
    congr 1
    rw [pole]
    push_cast
    ring
  have hexp : -((M / (4 * Real.pi * t) : ℝ) : ℂ) * (pole M n : ℂ) ^ 2 =
      Real.pi * I * (n : ℂ) ^ 2 * (I / t) / M := by
    rw [pole]
    push_cast
    field_simp
    linear_combination (-4 * (n : ℂ) ^ 2) * I_sq
  rw [hnum, hexp, pole]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * n / M) ^ j = (2 * Real.pi / M) ^ j * (n : ℂ) ^ j by
    rw [← mul_pow]; ring]
  have hS : (Real.sqrt M : ℂ) ≠ 0 := by simp [NeZero.ne M]
  field_simp
  linear_combination (-((2 * (Real.pi : ℂ) / M) ^ j * (n : ℂ) ^ j *
    finFourier ψ (n : ZMod M))) * hsq

end EichlerIntegral

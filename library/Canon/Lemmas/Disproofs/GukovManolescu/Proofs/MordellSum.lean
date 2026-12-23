/-
The Borel sum of the series of the mirror image as an integral against `1 / cosh (π t)`.
-/
import Canon.Analysis.BorelSummation
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.SechMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A Borel sum that is a Mordell integral

The series with the coefficients `∫ ((4 t² + 9) / 8) ^ k / k! dt / cosh (π t)` has a Borel transform
that continues analytically along the negative axis, and its Borel sum at every `h < 0` is
`∫ exp (h (4 t² + 9) / 8) dt / cosh (π t)`.

* `Disproofs.GukovManolescu.integral_exp_neg_mul_cos`: the Laplace transform of a circular
  average of cosines is a Gaussian.
* `Disproofs.GukovManolescu.hasBorelSum_mordell`: the Borel sum.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped Topology

namespace Disproofs.GukovManolescu

/-- The mean of an even power of the sine. -/
theorem integral_sin_pow (k : ℕ) :
    ∫ θ in Set.Ioc 0 Real.pi, Real.sin θ ^ (2 * k) =
      Real.pi * (2 * k).factorial / (4 ^ k * (k.factorial : ℝ) ^ 2) := by
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, integral_sin_pow_even, mul_div_assoc]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    push_cast
    field_simp
    ring

/-- The integrand of the factorial is integrable. -/
theorem integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ k) (Set.Ioi 0) := by
  refine (Real.GammaIntegral_convergent (s := k + 1) (by positivity)).congr_fun (fun s _ => ?_)
    measurableSet_Ioi
  simp

/-- The factorial as an integral. -/
theorem integral_exp_neg_mul_pow (k : ℕ) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ k = k.factorial := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  simp

/-- The Laplace transform of the circular averages. -/
theorem integral_exp_neg_mul_cos (r : ℝ) :
    ∫ p : ℝ × ℝ, Real.exp (-p.1) * Real.cos (√p.1 * r * Real.sin p.2)
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioc 0 Real.pi))) =
        Real.pi * Real.exp (-(r ^ 2 / 4)) := by
  set μ := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 Real.pi))
  have hpos : ∀ᵐ p ∂μ, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  set F : ℕ → ℝ × ℝ → ℝ := fun k p => (Real.exp (-p.1) * p.1 ^ k) *
    ((-1) ^ k * r ^ (2 * k) / (2 * k).factorial * Real.sin p.2 ^ (2 * k)) with hF
  have hint : ∀ k, Integrable (F k) μ := fun k =>
    (integrableOn_exp_neg_mul_pow k).mul_prod (Continuous.integrableOn_Ioc
      (f := fun θ => (-1) ^ k * r ^ (2 * k) / (2 * k).factorial * Real.sin θ ^ (2 * k))
      (by fun_prop))
  have hval : ∀ (k : ℕ) (c : ℝ), ∫ p : ℝ × ℝ, (Real.exp (-p.1) * p.1 ^ k) *
      (c * r ^ (2 * k) / (2 * k).factorial * Real.sin p.2 ^ (2 * k)) ∂μ =
        Real.pi * (c * (r ^ 2 / 4) ^ k / k.factorial) := fun k c => by
    rw [integral_prod_mul (fun s : ℝ => Real.exp (-s) * s ^ k) (fun θ : ℝ =>
      c * r ^ (2 * k) / (2 * k).factorial * Real.sin θ ^ (2 * k)), integral_exp_neg_mul_pow,
      integral_const_mul, integral_sin_pow]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hk' : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
    rw [div_pow, ← pow_mul]
    field_simp
  have hnorm : ∀ k, ∫ p, ‖F k p‖ ∂μ = Real.pi * ((r ^ 2 / 4) ^ k / k.factorial) := fun k => by
    rw [← one_mul ((r ^ 2 / 4) ^ k), ← hval k 1]
    refine integral_congr_ae (hpos.mono fun p hp => ?_)
    have h1 : 0 ≤ Real.sin p.2 ^ (2 * k) := (even_two_mul k).pow_nonneg _
    have h2 : 0 ≤ r ^ (2 * k) := (even_two_mul k).pow_nonneg _
    simp only [hF, norm_mul, norm_div, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
    rw [Real.abs_exp, abs_of_pos hp, ← abs_pow, ← abs_pow, abs_of_nonneg h1, abs_of_nonneg h2,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have h := hasSum_integral_of_summable_integral_norm hint (by
    simp only [hnorm]
    exact (Real.summable_pow_div_factorial _).mul_left _)
  have h2 := ((NormedSpace.expSeries_div_hasSum_exp (-(r ^ 2 / 4) : ℝ)).mul_left Real.pi)
  rw [← Real.exp_eq_exp_ℝ] at h2
  have h3 : (fun k => ∫ p, F k p ∂μ) = fun k : ℕ =>
      Real.pi * ((-(r ^ 2 / 4)) ^ k / (k.factorial : ℝ)) := funext fun k => by
    rw [hF, hval, neg_pow (r ^ 2 / 4)]
  rw [h3] at h
  rw [h2.unique h]
  refine integral_congr_ae (hpos.mono fun p hp => ?_)
  have h4 := ((Real.hasSum_cos (√p.1 * r * Real.sin p.2)).mul_left (Real.exp (-p.1))).tsum_eq
  beta_reduce
  rw [← h4]
  refine tsum_congr fun k => ?_
  rw [hF, mul_pow, mul_pow, pow_mul, Real.sq_sqrt hp.le]
  ring

/-- The product of `sechMeasure` and the length on `(0, π]`. -/
noncomputable def discMeasure : Measure (ℝ × ℝ) :=
  sechMeasure.prod (volume.restrict (Set.Ioc 0 Real.pi))

instance : IsFiniteMeasure discMeasure := by
  rw [discMeasure]; infer_instance

/-- The random variable whose Fourier transform is the Borel transform. -/
noncomputable def discVariable (ω : ℝ × ℝ) : ℝ := √((4 * ω.1 ^ 2 + 9) / 2) * Real.sin ω.2

/-- The variable is continuous. -/
theorem continuous_discVariable : Continuous discVariable := by
  unfold discVariable; fun_prop

/-- The variable has exponential moments. -/
theorem integrable_exp_discVariable {r : ℝ} (hr : |r| ≤ 2) :
    Integrable (fun ω => Real.exp (r * discVariable ω)) discMeasure := by
  have h3 : |(3 : ℝ)| < Real.pi := by rw [abs_of_pos three_pos]; exact Real.pi_gt_three
  have h := ((integrable_exp_sechMeasure h3).add
    (integrable_exp_sechMeasure (θ := -3) (by rwa [abs_neg]))).const_mul (Real.exp 6)
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc 0 Real.pi)) :=
    integrable_const _
  refine (h.mul_prod h1).mono' (Continuous.aestronglyMeasurable
    (by have := continuous_discVariable; fun_prop)) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, mul_one]
  have h2 : |discVariable ω| ≤ 3 / 2 * |ω.1| + 3 := by
    rw [discVariable, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg ω.1, sq_abs ω.1]
  have h3 : r * discVariable ω ≤ 6 + 3 * |ω.1| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg r, abs_nonneg (discVariable ω), abs_nonneg ω.1]
  refine (Real.exp_le_exp.2 h3).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases abs_choice ω.1 with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- The exponential moments exist around `r`. -/
theorem mem_interior_discVariable {r : ℝ} (hr : |r| < 2) :
    r ∈ interior (integrableExpSet discVariable discMeasure) :=
  mem_interior.2 ⟨Set.Ioo (-2) 2, fun _ h => integrable_exp_discVariable (abs_lt.2 h).le,
    isOpen_Ioo, abs_lt.1 hr⟩

/-- The moments of even order. -/
theorem integral_discVariable_pow (k : ℕ) :
    ∫ ω, discVariable ω ^ (2 * k) ∂discMeasure =
      Real.pi * (2 * k).factorial / (k.factorial : ℝ) ^ 2 *
        ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure := by
  have h : ∀ ω : ℝ × ℝ, discVariable ω ^ (2 * k) =
      (4 ^ k * ((4 * ω.1 ^ 2 + 9) / 8) ^ k) * Real.sin ω.2 ^ (2 * k) := fun ω => by
    rw [discVariable, mul_pow, pow_mul, Real.sq_sqrt (by positivity), ← mul_pow]
    congr 2
    ring
  simp only [h]
  rw [discMeasure, integral_prod_mul (fun t : ℝ => 4 ^ k * ((4 * t ^ 2 + 9) / 8) ^ k)
    (fun θ => Real.sin θ ^ (2 * k)), integral_const_mul, integral_sin_pow]
  field_simp

/-- The even part of the moment generating function at `z`. -/
noncomputable def discFunction (z : ℂ) : ℂ :=
  (complexMGF discVariable discMeasure z + complexMGF discVariable discMeasure (-z)) / 2

/-- The function is analytic in a strip around the imaginary axis. -/
theorem analyticAt_discFunction {z : ℂ} (hz : |z.re| < 2) : AnalyticAt ℂ discFunction z := by
  have h1 := analyticAt_complexMGF (mem_interior_discVariable hz)
  have h2 := analyticAt_complexMGF (z := -z) (mem_interior_discVariable (by simpa using hz))
  exact (h1.add (h2.fun_comp (by fun_prop))).div_const

/-- The series of the function at `0`. -/
theorem hasSum_discFunction : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun k : ℕ =>
    ((Real.pi / (k.factorial : ℝ) ^ 2 * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure : ℝ) : ℂ) *
      (z ^ 2) ^ k) (discFunction z) := by
  have h0 : (0 : ℂ).re ∈ interior (integrableExpSet discVariable discMeasure) :=
    mem_interior_discVariable (by simp)
  have h := (analyticAt_complexMGF h0).hasFPowerSeriesAt
  rw [hasFPowerSeriesAt_iff] at h
  have ht : Filter.Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℂ))
  filter_upwards [h, ht.eventually h] with z h1 h2
  have h3 := (h1.add h2).div_const 2
  rw [zero_add, zero_add, ← discFunction] at h3
  have hc : ∀ n, iteratedDeriv n (complexMGF discVariable discMeasure) 0 =
      ((∫ ω, discVariable ω ^ n ∂discMeasure : ℝ) : ℂ) := fun n => by
    rw [iteratedDeriv_complexMGF h0, ← integral_complex_ofReal]
    simp
  simp only [FormalMultilinearSeries.coeff_ofScalars, hc, smul_eq_mul] at h3
  refine (((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff fun n hn => ?_).2 h3).congr_fun ?_
  · have hn' : Odd n := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨m, rfl⟩
      exact hn ⟨m, two_mul m⟩
    rw [hn'.neg_pow]
    ring
  · intro k
    simp only [Function.comp_apply]
    rw [integral_discVariable_pow, (even_two_mul k).neg_pow, pow_mul]
    have hk : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
    push_cast
    field_simp
    ring

/-- The values on the imaginary axis. -/
theorem discFunction_I_mul (y : ℝ) :
    discFunction (I * y) = ((∫ ω, Real.cos (y * discVariable ω) ∂discMeasure : ℝ) : ℂ) := by
  have hi : ∀ z : ℂ, z.re = 0 → Integrable (fun ω => exp (z * discVariable ω)) discMeasure :=
    fun z hz => integrable_cexp_mul_of_re_mem_interior_integrableExpSet
      (mem_interior_discVariable (by simp [hz]))
  rw [discFunction, complexMGF, complexMGF, ← integral_add (hi _ (by simp)) (hi _ (by simp)),
    ← integral_div, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- The Laplace transform along the imaginary axis. -/
theorem integral_exp_neg_mul_discVariable {η : ℝ} (hη : 0 ≤ η) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * ∫ ω, Real.cos (√(s * η) * discVariable ω) ∂discMeasure =
      Real.pi * ∫ t, Real.exp (-η * ((4 * t ^ 2 + 9) / 8)) ∂sechMeasure := by
  set E := (volume.restrict (Set.Ioi (0 : ℝ))) with hE
  set U := (volume.restrict (Set.Ioc 0 Real.pi)) with hU
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_pow 0
  have hexp : Integrable (fun s : ℝ => Real.exp (-s)) E := h0
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) sechMeasure := integrable_const _
  have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) U := integrable_const _
  set f : (ℝ × ℝ) × ℝ → ℝ := fun p => Real.exp (-p.1.1) *
    Real.cos (√(p.1.1 * η) * discVariable (p.1.2, p.2)) with hf
  have hfi : Integrable f ((E.prod sechMeasure).prod U) := by
    refine ((hexp.mul_prod h1).mul_prod h2).mono' (Continuous.aestronglyMeasurable
      (by have := continuous_discVariable; fun_prop)) (Filter.Eventually.of_forall fun p => ?_)
    rw [hf, mul_one, mul_one, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  calc ∫ s, Real.exp (-s) * ∫ ω, Real.cos (√(s * η) * discVariable ω) ∂discMeasure ∂E
      = ∫ s, ∫ t, ∫ θ, f ((s, t), θ) ∂U ∂sechMeasure ∂E := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        beta_reduce
        rw [← integral_const_mul, discMeasure, integral_prod]
        refine Integrable.of_bound (Continuous.aestronglyMeasurable
          (by have := continuous_discVariable; fun_prop)) (Real.exp (-s))
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    _ = ∫ t, ∫ s, ∫ θ, f ((s, t), θ) ∂U ∂E ∂sechMeasure :=
        integral_integral_swap hfi.integral_prod_left
    _ = ∫ t, Real.pi * Real.exp (-η * ((4 * t ^ 2 + 9) / 8)) ∂sechMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        beta_reduce
        have h := integral_exp_neg_mul_cos (√η * √((4 * t ^ 2 + 9) / 2))
        rw [integral_prod] at h
        · rw [mul_pow, Real.sq_sqrt hη, Real.sq_sqrt (by positivity)] at h
          rw [show -η * ((4 * t ^ 2 + 9) / 8) = -(η * ((4 * t ^ 2 + 9) / 2) / 4) by ring, ← h]
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
          simp only [hf, discVariable]
          rw [Real.sqrt_mul (le_of_lt hs)]
          ring_nf
        · refine (hexp.mul_prod h2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
            (Filter.Eventually.of_forall fun p => ?_)
          rw [mul_one, norm_mul, Real.norm_eq_abs, Real.abs_exp]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    _ = _ := integral_const_mul _ _

/-- **The Borel sum.**  For `h < 0` the transform continues analytically along the ray of `h`, and
the sum is a Mordell integral. -/
theorem hasBorelSum_mordell (c : ℝ) {h : ℝ} (hh : h < 0) :
    PowerSeries.HasBorelSum (PowerSeries.mk fun k : ℕ =>
        ((c * ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) : ℝ) : ℂ))
      (h : ℂ) ((c * ∫ t : ℝ, Real.exp (h * ((4 * t ^ 2 + 9) / 8)) ∂sechMeasure : ℝ) : ℂ) := by
  set g : ℂ → ℂ := fun ξ => (c * (Real.pi : ℂ)⁻¹) * discFunction (I * (-ξ) ^ (1 / 2 : ℂ)) with hg
  have hsq : ∀ ξ : ℂ, (I * (-ξ) ^ (1 / 2 : ℂ)) ^ 2 = ξ := fun ξ => by
    rw [mul_pow, I_sq, one_div, ← Nat.cast_ofNat, cpow_nat_inv_pow _ two_ne_zero]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hser : HasFPowerSeriesAt g (PowerSeries.borelSeries (PowerSeries.mk fun k : ℕ =>
      ((c * ((k.factorial : ℝ)⁻¹ * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure) : ℝ) : ℂ)))
        0 := by
    rw [hasFPowerSeriesAt_iff]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hasSum_discFunction
    refine Metric.eventually_nhds_iff.2 ⟨ε ^ 2, by positivity, fun {ξ} hξ => ?_⟩
    have hw : dist (I * (-ξ) ^ (1 / 2 : ℂ)) 0 < ε := by
      rw [dist_zero_right] at hξ ⊢
      rw [← hsq ξ, norm_pow] at hξ
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hξ
    have h1 := (hball hw).mul_left (c * (Real.pi : ℂ)⁻¹)
    rw [zero_add]
    refine h1.congr_fun fun k => ?_
    simp only [PowerSeries.borelSeries, FormalMultilinearSeries.coeff_ofScalars,
      PowerSeries.borelTransform, PowerSeries.coeff_mk, hsq, smul_eq_mul]
    push_cast
    field_simp
  have he : ∀ t : ℝ, 0 ≤ t → (-((t : ℂ) * h)) ^ (1 / 2 : ℂ) = (√(t * -h) : ℝ) := fun t ht => by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (mul_nonneg ht (neg_pos.2 hh).le)]
    push_cast
    ring_nf
  have hval : ∀ t : ℝ, 0 ≤ t → g (t * h) =
      ((c * (Real.pi⁻¹ * ∫ ω, Real.cos (√(t * -h) * discVariable ω) ∂discMeasure) : ℝ) : ℂ) := by
    intro t ht
    rw [hg]
    beta_reduce
    rw [he t ht, discFunction_I_mul]
    push_cast
    ring
  refine ⟨g, hser, fun t ht => ?_, ?_⟩
  · rw [Circle.exp_zero, Circle.coe_one, mul_one]
    rcases ht.eq_or_lt with rfl | ht'
    · simpa using hser.analyticAt
    · have hslit : -((t : ℂ) * h) ∈ slitPlane := by
        rw [← ofReal_mul, ← ofReal_neg]
        exact ofReal_mem_slitPlane.2 (by nlinarith)
      have h1 : AnalyticAt ℂ (fun ξ : ℂ => I * (-ξ) ^ (1 / 2 : ℂ)) (t * h) :=
        analyticAt_const.mul (analyticAt_id.neg.cpow analyticAt_const hslit)
      refine analyticAt_const.mul (AnalyticAt.fun_comp (analyticAt_discFunction ?_) h1)
      rw [he t ht]
      simp
  · have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) *
        ∫ ω, Real.cos (√(t * -h) * discVariable ω) ∂discMeasure) (Set.Ioi 0) := by
      have h0 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := by
        simpa using integrableOn_exp_neg_mul_pow 0
      have hm : StronglyMeasurable fun p : ℝ × (ℝ × ℝ) =>
          Real.cos (√(p.1 * -h) * discVariable p.2) :=
        Continuous.stronglyMeasurable (by have := continuous_discVariable; fun_prop)
      refine Integrable.mono' (Integrable.mul_const h0 (discMeasure.real Set.univ))
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).aestronglyMeasurable.mul
          hm.integral_prod_right'.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun ω =>
        Real.abs_cos_le_one _)).trans_eq (one_mul _)
    have h1 := (intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id).const_mul Real.pi⁻¹
    rw [integral_exp_neg_mul_discVariable (neg_pos.2 hh).le, inv_mul_cancel_left₀ Real.pi_ne_zero,
      neg_neg] at h1
    refine ((continuous_ofReal.tendsto _).comp (h1.const_mul c)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Function.comp_apply, id, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hR] at ht
    simp only [Circle.exp_zero, Circle.coe_one, mul_one, one_mul]
    rw [hval t ht.1]
    push_cast
    ring

end Disproofs.GukovManolescu

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

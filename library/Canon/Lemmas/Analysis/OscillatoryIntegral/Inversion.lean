/-
Fourier inversion for oscillatory integrals.
-/
import Canon.Lemmas.Analysis.DampedIntegral
import Canon.Lemmas.Analysis.OscillatoryIntegral.Limit

/-!
# Inversion of oscillatory integrals

The integral of `exp (i ∑ nᵢ ξᵢ) g(ξ, r)` over all variables is `(2π)^k` times the integral of
`g(0, r)`: as a limit of integrals damped by Gaussians of `n`, and as an iterated integral if `g`
is smooth and decays with its derivatives.

## Main results

* `OscillatoryIntegral.tendsto_integral_damped`
* `OscillatoryIntegral.integral_inner`, `OscillatoryIntegral.integral_fourier`
* `OscillatoryIntegral.exists_abs_pow_mul_norm_integral_le`: the decay of Fourier integrals.
-/

open Complex Filter Finset MeasureTheory Module Topology
open scoped ContDiff FourierTransform Matrix Real

namespace OscillatoryIntegral

variable {κ : Type*} [Fintype κ]

theorem exp_neg_mul_sum_sq (c : ℝ) (z : κ → ℝ) :
    Real.exp (-(c * ∑ i, z i ^ 2)) = ∏ i, Real.exp (-c * z i ^ 2) := by
  rw [← Real.exp_sum, ← mul_sum, neg_mul]

theorem integrable_exp_neg_mul_sum_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun z : κ → ℝ => Real.exp (-(c * ∑ i, z i ^ 2)) := by
  simp only [exp_neg_mul_sum_sq]
  exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hc

theorem integral_exp_neg_quarter_sum_sq :
    ∫ z : κ → ℝ, Real.exp (-(1 / 4 * ∑ i, z i ^ 2)) = (2 * √π) ^ Fintype.card κ := by
  simp only [exp_neg_mul_sum_sq]
  rw [integral_fintype_prod_volume_eq_pow (f := fun t : ℝ => Real.exp (-(1 / 4) * t ^ 2)),
    integral_gaussian, Real.sqrt_div Real.pi_pos.le, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  congr 1
  ring

/-- The damped integrand is integrable. -/
theorem integrable_damped {R : Type*} [MeasurableSpace R] {ρ : Measure R} [SFinite ρ]
    {g : (κ → ℝ) × R → ℂ} (hg : Integrable g (volume.prod ρ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : (κ → ℝ) × (κ → ℝ) × R => g p.2 * (cexp ((∑ i, p.1 i * p.2.1 i : ℝ) * I) *
      (Real.exp (-∑ i, (ε * p.1 i) ^ 2) : ℝ))) (volume.prod (volume.prod ρ)) := by
  refine (((integrable_exp_neg_mul_sum_sq (κ := κ) (pow_pos hε 2)).ofReal (𝕜 := ℂ)).mul_prod
    hg).mono (hg.1.comp_snd.mul (Measurable.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun p => le_of_eq ?_)
  simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul, mul_pow, ← mul_sum]
  exact mul_comm _ _

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [MeasurableSpace R] [BorelSpace R] (ρ : Measure R) [ρ.IsAddHaarMeasure]

/-- A function with Schwartz bounds is integrable. -/
theorem integrable_of_bound {V : Type*} [NormedAddCommGroup V] {g : R → V}
    (hg : Continuous g) {C : ℝ} (hC : ∀ q, (1 + ‖q‖) ^ (finrank ℝ R + 1) * ‖g q‖ ≤ C) :
    Integrable g ρ := by
  refine ((integrable_one_add_norm (μ := ρ) (r := ((finrank ℝ R + 1 : ℕ) : ℝ))
    (by simp)).const_mul C).mono' hg.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  exact hC q

/-- **Inversion as a limit of damped integrals.** -/
theorem tendsto_integral_damped {g : (κ → ℝ) × R → ℂ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ q, (1 + ‖q‖) ^ (finrank ℝ ((κ → ℝ) × R) + 1) * ‖g q‖ ≤ K) :
    Tendsto (fun ε : ℝ => ∫ p : (κ → ℝ) × (κ → ℝ) × R,
      g p.2 * (cexp ((∑ i, p.1 i * p.2.1 i : ℝ) * I) *
        (Real.exp (-∑ i, (ε * p.1 i) ^ 2) : ℝ)) ∂volume.prod (volume.prod ρ))
      (𝓝[>] 0) (𝓝 ((2 * π : ℝ) ^ Fintype.card κ * ∫ r, g (0, r) ∂ρ)) := by
  classical
  set s : ℝ := ((finrank ℝ ((κ → ℝ) × R) + 1 : ℕ) : ℝ) with hs
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ _ * ‖g 0‖).trans (hK 0)
  have hle : ∀ q, ‖g q‖ ≤ K * (1 + ‖q.2‖) ^ (-s) := fun q => by
    have h : ‖g q‖ ≤ K * (1 + ‖q‖) ^ (-s) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀' (by positivity)]
      exact hK q
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by gcongr; exact norm_snd_le q) (neg_nonpos.2 (Nat.cast_nonneg _))) hK0)
  have h2 : Integrable (fun x : R => (1 + ‖x‖) ^ (-s)) ρ :=
    integrable_one_add_norm (by rw [hs]; exact_mod_cast Nat.lt_succ_of_le (by simp))
  have hB : Integrable (fun q : (κ → ℝ) × R => Real.exp (-(1 / 4 * ∑ i, q.1 i ^ 2)) *
    (1 + ‖q.2‖) ^ (-s)) (volume.prod ρ) :=
    (integrable_exp_neg_mul_sum_sq (by norm_num)).mul_prod h2
  have hgi : Integrable g (volume.prod ρ) := integrable_of_bound _ hg hK
  -- the integral over `n`
  have key : ∀ ε : ℝ, 0 < ε → ∫ p : (κ → ℝ) × (κ → ℝ) × R,
      g p.2 * (cexp ((∑ i, p.1 i * p.2.1 i : ℝ) * I) *
        (Real.exp (-∑ i, (ε * p.1 i) ^ 2) : ℝ)) ∂volume.prod (volume.prod ρ) =
      (√π ^ Fintype.card κ : ℝ) * ∫ q : (κ → ℝ) × R, g (ε • q.1, q.2) *
        (Real.exp (-(1 / 4 * ∑ i, q.1 i ^ 2)) : ℝ) ∂volume.prod ρ := fun ε hε => by
    have hM : (ε • (1 : Matrix κ κ ℝ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hε.ne'
    have h3 := DampedIntegral.integral_damped (ρ := ρ) hM 0 g (fun _ => 0) (fun _ => 0) ?_
    · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        add_zero, Matrix.vecMul_smul, Matrix.vecMul_one, sub_zero, zero_mul, sum_const_zero,
        ofReal_zero, neg_zero, Complex.exp_zero, one_mul, zero_sub] at h3
      rw [h3]
      congr 2
      funext q
      congr 4
      ring
    · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        add_zero]
      exact integrable_damped hgi hε
  have hlim : Tendsto (fun ε : ℝ => ∫ q : (κ → ℝ) × R, g (ε • q.1, q.2) *
      (Real.exp (-(1 / 4 * ∑ i, q.1 i ^ 2)) : ℝ) ∂volume.prod ρ) (𝓝[>] 0)
      (𝓝 (∫ q : (κ → ℝ) × R, g (0, q.2) *
        (Real.exp (-(1 / 4 * ∑ i, q.1 i ^ 2)) : ℝ) ∂volume.prod ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ε => by fun_prop)
      (Eventually.of_forall fun ε => Eventually.of_forall fun q => ?_) (hB.const_mul K)
      (Eventually.of_forall fun q => ?_)
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hle (ε • q.1, q.2)) (Real.exp_pos _).le
    · have h3 : Continuous fun ε : ℝ => g (ε • q.1, q.2) *
          (Real.exp (-(1 / 4 * ∑ i, q.1 i ^ 2)) : ℝ) := by fun_prop
      exact (h3.tendsto' 0 _ (by rw [zero_smul])).mono_left nhdsWithin_le_nhds
  have hval : (√π ^ Fintype.card κ : ℝ) * ∫ q : (κ → ℝ) × R, g (0, q.2) *
      (Real.exp (-(1 / 4 * ∑ i, q.1 i ^ 2)) : ℝ) ∂volume.prod ρ =
      (2 * π : ℝ) ^ Fintype.card κ * ∫ r, g (0, r) ∂ρ := by
    have h3 := integral_prod_mul (μ := (volume : Measure (κ → ℝ))) (ν := ρ)
      (fun z => ((Real.exp (-(1 / 4 * ∑ i, z i ^ 2)) : ℝ) : ℂ)) fun r => g (0, r)
    simp only [mul_comm (g _)]
    rw [h3, integral_complex_ofReal, integral_exp_neg_quarter_sum_sq, ← mul_assoc, ← ofReal_mul,
      ← mul_pow, ← ofReal_pow]
    congr 3
    nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  rw [← hval]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (key ε hε).symm

/-- The oscillatory integral over `q`, with the frequency `n`. -/
noncomputable def inner (g : (κ → ℝ) × R → ℂ) (n : κ → ℝ) : ℂ :=
  ∫ q : (κ → ℝ) × R, cexp ((∑ i, n i * q.1 i : ℝ) * I) * g q ∂volume.prod ρ

/-- Damped integrals tend to the integral. -/
theorem tendsto_integral_gaussian_mul {G : (κ → ℝ) → ℂ} (hG : Integrable G) :
    Tendsto (fun ε : ℝ => ∫ n, (Real.exp (-∑ i, (ε * n i) ^ 2) : ℝ) * G n) (𝓝[>] 0)
      (𝓝 (∫ n, G n)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε =>
    (by fun_prop : Continuous fun n : κ → ℝ =>
      ((Real.exp (-∑ i, (ε * n i) ^ 2) : ℝ) : ℂ)).aestronglyMeasurable.mul hG.1)
    (Eventually.of_forall fun ε => Eventually.of_forall fun n => ?_) hG.norm
    (Eventually.of_forall fun n => ?_)
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (sum_nonneg fun i _ => sq_nonneg _)))
  · have h : Continuous fun ε : ℝ => ((Real.exp (-∑ i, (ε * n i) ^ 2) : ℝ) : ℂ) * G n := by
      fun_prop
    exact (h.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds

omit [BorelSpace R] in
/-- The damped integral as an iterated one. -/
theorem integral_gaussian_mul_inner {g : (κ → ℝ) × R → ℂ}
    (hgi : Integrable g (volume.prod ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ n, (Real.exp (-∑ i, (ε * n i) ^ 2) : ℝ) * inner ρ g n =
      ∫ p : (κ → ℝ) × (κ → ℝ) × R, g p.2 * (cexp ((∑ i, p.1 i * p.2.1 i : ℝ) * I) *
        (Real.exp (-∑ i, (ε * p.1 i) ^ 2) : ℝ)) ∂volume.prod (volume.prod ρ) := by
  rw [integral_prod _ (integrable_damped hgi hε)]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  change _ * ∫ q, _ ∂_ = _
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  ring

/-- **Inversion as an iterated integral.** -/
theorem integral_inner {g : (κ → ℝ) × R → ℂ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ p r : ℕ, ∃ C : ℝ, ∀ q, (1 + ‖q‖) ^ r * ‖iteratedFDeriv ℝ p g q‖ ≤ C) :
    Integrable (inner ρ g) ∧
      ∫ n, inner ρ g n = (2 * π : ℝ) ^ Fintype.card κ * ∫ r, g (0, r) ∂ρ := by
  have hgc := hg.continuous
  obtain ⟨C, hC⟩ := hb 0 (finrank ℝ ((κ → ℝ) × R) + 1)
  simp only [norm_iteratedFDeriv_zero] at hC
  have hgi : Integrable g (volume.prod ρ) := integrable_of_bound _ hgc hC
  obtain ⟨B, hB⟩ := exists_norm_integral_le (volume.prod ρ) (f := fun _ : Unit => g) (fun _ => hg)
    (fun p r => (hb p r).imp fun C hC _ => hC) (Fintype.card κ + 1)
  have hphase : Continuous fun x : (κ → ℝ) × (κ → ℝ) × R =>
      cexp ((∑ j, x.1 j * x.2.1 j : ℝ) * I) * g x.2 := by fun_prop
  have hBi : Integrable (fun n : κ → ℝ => B * (1 + ‖n‖) ^ (-((Fintype.card κ + 1 : ℕ) : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul B
  have hm : AEStronglyMeasurable (inner ρ g) :=
    (hphase.stronglyMeasurable.integral_prod_right' (ν := volume.prod ρ)).aestronglyMeasurable
  have hi : Integrable (inner ρ g) := hBi.mono' hm (Eventually.of_forall fun n => hB () n)
  refine ⟨hi, tendsto_nhds_unique ((tendsto_integral_gaussian_mul hi).congr' ?_)
    (tendsto_integral_damped ρ hgc hC)⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε using integral_gaussian_mul_inner ρ hgi hε

/-- Inversion in the normalisation of the Fourier transform. -/
theorem integral_fourier {g : (κ → ℝ) × R → ℂ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ p r : ℕ, ∃ C : ℝ, ∀ q, (1 + ‖q‖) ^ r * ‖iteratedFDeriv ℝ p g q‖ ≤ C)
    {G : (κ → ℝ) → ℂ}
    (hG : ∀ η, G η = ∫ q : (κ → ℝ) × R,
      cexp (-(2 * π * ∑ i, q.1 i * η i : ℝ) * I) * g q ∂volume.prod ρ) :
    Integrable G ∧ ∫ η, G η = ∫ r, g (0, r) ∂ρ := by
  obtain ⟨h1, h2⟩ := integral_inner ρ hg hb
  have h3 : G = fun η => inner ρ g ((-(2 * π)) • η) := funext fun η => by
    rw [hG]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, ← ofReal_neg, mul_sum, ← sum_neg_distrib]
    congr 4
    exact sum_congr rfl fun i _ => by ring
  have h4 : (-(2 * π)) ≠ 0 := neg_ne_zero.2 (by positivity)
  rw [h3]
  refine ⟨(integrable_comp_smul_iff volume _ h4).2 h1, ?_⟩
  rw [Measure.integral_comp_smul, h2, finrank_fintype_fun_eq_card, real_smul, ← mul_assoc,
    ← ofReal_pow, ← ofReal_mul, abs_inv, abs_pow, abs_neg, abs_of_pos (by positivity),
    inv_mul_cancel₀ (by positivity), ofReal_one, one_mul]

/-- A Fourier integral decays like every power of the value of its frequency at a vector. -/
theorem exists_abs_pow_mul_norm_integral_le {g : R → ℂ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ p r : ℕ, ∃ C : ℝ, ∀ q, (1 + ‖q‖) ^ r * ‖iteratedFDeriv ℝ p g q‖ ≤ C) (v : R) (m : ℕ) :
    ∃ C : ℝ, ∀ ℓ : R →L[ℝ] ℝ,
      |ℓ v| ^ m * ‖∫ q, cexp (-(2 * π * ℓ q : ℝ) * I) * g q ∂ρ‖ ≤ C := by
  have hi : ∀ p : ℕ, Integrable (fun q => ‖iteratedFDeriv ℝ p g q‖) ρ := fun p => by
    obtain ⟨C, hC⟩ := hb p (finrank ℝ R + 1)
    exact (integrable_of_bound ρ (hg.continuous_iteratedFDeriv (mod_cast le_top)) hC).norm
  let L : R →L[ℝ] (R →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have key := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le L
    (K := 0) (N := ⊤) hg (μ := ρ) (fun k p hk _ => by
      obtain rfl : k = 0 := by simpa using hk
      simpa using hi p) (k := 0) (n := m) le_rfl le_top v
  refine ⟨_, fun ℓ => le_trans (le_of_eq ?_) (key ℓ)⟩
  rw [norm_iteratedFDeriv_zero]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change _ = 𝐞 (-(ℓ q)) • g q
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  refine congrArg (· * g q) (congrArg cexp ?_)
  push_cast
  ring

end OscillatoryIntegral

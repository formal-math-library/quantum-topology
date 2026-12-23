/-
Oscillatory integrals as continuous functionals.
-/
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Limits of oscillatory integrals

The iterated integrals `∫ ∫ exp (i ∑ nᵢ ξᵢ) f(n, ξ, r) d(ξ, r) dn` of smooth functions that decay,
with their derivatives in `(ξ, r)`, like all powers of `(ξ, r)`, but need not decay in `n`, are
continuous for bounded pointwise convergence.  The reason is that the inner integral is a Fourier
transform in `ξ` and decays in `n`.

## Main results

* `OscillatoryIntegral.norm_pow_mul_norm_integral_le`
* `OscillatoryIntegral.tendsto_integral_integral`
-/

open Finset Module MeasureTheory Filter Topology Complex
open scoped ContDiff FourierTransform Real

namespace OscillatoryIntegral

variable {κ R : Type*} [Fintype κ] [NormedAddCommGroup R] [NormedSpace ℝ R]

variable (κ R) in
/-- The pairing of the phases, in the normalisation of the Fourier transform. -/
noncomputable def phasePairing : ((κ → ℝ) × R) →L[ℝ] (κ → ℝ) →L[ℝ] ℝ :=
  -(2 * π)⁻¹ • ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (κ → ℝ) R)).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i)

theorem phasePairing_apply (q : (κ → ℝ) × R) (n : κ → ℝ) :
    phasePairing κ R q n = -((2 * π)⁻¹ * ∑ i, n i * q.1 i) := by
  simp [phasePairing, mul_comm]

variable [MeasurableSpace R]

theorem fourierIntegral_phasePairing (ρ : Measure ((κ → ℝ) × R)) (h : (κ → ℝ) × R → ℂ)
    (n : κ → ℝ) : VectorFourier.fourierIntegral 𝐞 ρ (phasePairing κ R).toLinearMap₁₂ h n =
      ∫ q, cexp ((∑ i, n i * q.1 i : ℝ) * I) * h q ∂ρ := by
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have e : (phasePairing κ R).toLinearMap₁₂ q n = phasePairing κ R q n := rfl
  simp only [e, phasePairing_apply, neg_neg, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 3
  push_cast
  field_simp

variable [FiniteDimensional ℝ R] [BorelSpace R] (ρ : Measure ((κ → ℝ) × R)) [ρ.IsAddHaarMeasure]

/-- An oscillatory integral decays like all powers of its frequency. -/
theorem norm_pow_mul_norm_integral_le {h : (κ → ℝ) × R → ℂ} (hh : ContDiff ℝ ∞ h)
    (hi : ∀ p : ℕ, Integrable (fun q => ‖iteratedFDeriv ℝ p h q‖) ρ) (n : κ → ℝ) (m : ℕ) :
    ‖n‖ ^ m * ‖∫ q, cexp ((∑ i, n i * q.1 i : ℝ) * I) * h q ∂ρ‖ ≤
      (4 * π) ^ m * ∑ p ∈ range (m + 1), ∫ q, ‖iteratedFDeriv ℝ p h q‖ ∂ρ := by
  let v : κ → ℝ := fun i => SignType.sign (n i)
  have hv : ‖((v, 0) : (κ → ℝ) × R)‖ ≤ 1 := by
    rw [Prod.norm_mk, norm_zero]
    refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) zero_le_one
    rcases lt_trichotomy (n i) 0 with h | h | h <;> simp [v, h]
  have hn : ‖n‖ ≤ 2 * π * |phasePairing κ R (v, 0) n| := by
    have e : ∑ i, n i * v i = ∑ i, |n i| := sum_congr rfl fun i _ => self_mul_sign (n i)
    rw [phasePairing_apply, e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹),
      mul_inv_cancel_left₀ (by positivity), abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)).2 fun i =>
      single_le_sum (f := fun i => |n i|) (fun i _ => abs_nonneg _) (mem_univ i)
  have key := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (phasePairing κ R)
    (K := 0) (N := ⊤) hh (μ := ρ) (fun k p hk _ => by
      obtain rfl : k = 0 := by simpa using hk
      simpa using hi p) (k := 0) (n := m) le_rfl le_top (v, 0) n
  rw [norm_iteratedFDeriv_zero, fourierIntegral_phasePairing] at key
  simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, range_one, sum_product,
    sum_singleton, one_mul] at key
  calc _ ≤ (2 * π * |phasePairing κ R (v, 0) n|) ^ m *
        ‖∫ q, cexp ((∑ i, n i * q.1 i : ℝ) * I) * h q ∂ρ‖ := by gcongr
    _ = (2 * π) ^ m * (|phasePairing κ R (v, 0) n| ^ m *
        ‖∫ q, cexp ((∑ i, n i * q.1 i : ℝ) * I) * h q ∂ρ‖) := by rw [mul_pow]; ring
    _ ≤ (2 * π) ^ m * (1 ^ m * 2 ^ m *
        ∑ p ∈ range (m + 1), ∫ q, ‖iteratedFDeriv ℝ p h q‖ ∂ρ) := by
      refine mul_le_mul_of_nonneg_left (key.trans ?_) (by positivity)
      have h0 : 0 ≤ ∑ p ∈ range (m + 1), ∫ q, ‖iteratedFDeriv ℝ p h q‖ ∂ρ :=
        sum_nonneg fun p _ => integral_nonneg fun q => norm_nonneg _
      gcongr
    _ = _ := by
      rw [show (4 : ℝ) * π = 2 * π * 2 by ring, mul_pow (2 * π)]
      ring

/-- A common bound of oscillatory integrals. -/
theorem exists_norm_integral_le {ι : Type*} {f : ι → (κ → ℝ) × R → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ p r : ℕ, ∃ C : ℝ, ∀ i q, (1 + ‖q‖) ^ r * ‖iteratedFDeriv ℝ p (f i) q‖ ≤ C) (m : ℕ) :
    ∃ B : ℝ, ∀ i (n : κ → ℝ), ‖∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i q ∂ρ‖ ≤
      B * (1 + ‖n‖) ^ (-(m : ℝ)) := by
  set r := finrank ℝ ((κ → ℝ) × R) + 1
  have hD : Integrable (fun q : (κ → ℝ) × R => (1 + ‖q‖) ^ (-(r : ℝ))) ρ :=
    integrable_one_add_norm (by simp [r])
  choose C hC using fun p => hb p r
  have hle : ∀ p i q, ‖iteratedFDeriv ℝ p (f i) q‖ ≤ C p * (1 + ‖q‖) ^ (-(r : ℝ)) :=
    fun p i q => by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀' (by positivity)]
      exact hC p i q
  have hi : ∀ p i, Integrable (fun q => ‖iteratedFDeriv ℝ p (f i) q‖) ρ := fun p i =>
    (hD.const_mul (C p)).mono'
      ((hf i).continuous_iteratedFDeriv (mod_cast le_top)).norm.aestronglyMeasurable
      (Eventually.of_forall fun q => by simpa using hle p i q)
  have hI : ∀ p i, ∫ q, ‖iteratedFDeriv ℝ p (f i) q‖ ∂ρ ≤
      C p * ∫ q : (κ → ℝ) × R, (1 + ‖q‖) ^ (-(r : ℝ)) ∂ρ := fun p i => by
    rw [← integral_const_mul]
    exact integral_mono (hi p i) (hD.const_mul _) (hle p i)
  let S : ℕ → ℝ := fun k =>
    (4 * π) ^ k * ∑ p ∈ range (k + 1), C p * ∫ q : (κ → ℝ) × R, (1 + ‖q‖) ^ (-(r : ℝ)) ∂ρ
  have hS : ∀ k i (n : κ → ℝ),
      ‖n‖ ^ k * ‖∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i q ∂ρ‖ ≤ S k := fun k i n =>
    (norm_pow_mul_norm_integral_le ρ (hf i) (hi · i) n k).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hI p i) (by positivity))
  refine ⟨2 ^ (m - 1) * (S 0 + S m), fun i n => ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  calc _ ≤ 2 ^ (m - 1) * (1 ^ m + ‖n‖ ^ m) *
        ‖∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i q ∂ρ‖ :=
        mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg n) m) (norm_nonneg _)
    _ = 2 ^ (m - 1) * (‖n‖ ^ 0 * ‖∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i q ∂ρ‖ +
        ‖n‖ ^ m * ‖∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i q ∂ρ‖) := by
      rw [one_pow, pow_zero]
      ring
    _ ≤ _ := by
      have h1 := hS 0 i n
      have h2 := hS m i n
      gcongr

/-- A limit of functions with a common integrable bound is integrable. -/
theorem integrable_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℕ → α → ℂ}
    {g₀ : α → ℂ} {B : α → ℝ} (hB : Integrable B μ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hgB : ∀ i x, ‖g i x‖ ≤ B x) (hlim : ∀ x, Tendsto (fun i => g i x) atTop (𝓝 (g₀ x))) :
    Integrable g₀ μ :=
  hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop hg (Eventually.of_forall hlim))
    (Eventually.of_forall fun x => le_of_tendsto (hlim x).norm (Eventually.of_forall (hgB · x)))

/-- **Oscillatory integrals are continuous for bounded pointwise convergence.** -/
theorem tendsto_integral_integral {f : ℕ → (κ → ℝ) → (κ → ℝ) × R → ℂ}
    {f₀ : (κ → ℝ) → (κ → ℝ) × R → ℂ}
    (hc : ∀ i, Continuous fun x : (κ → ℝ) × (κ → ℝ) × R => f i x.1 x.2)
    (hf : ∀ i n, ContDiff ℝ ∞ (f i n))
    (hb : ∀ p r : ℕ, ∃ C : ℝ, ∀ i n q, (1 + ‖q‖) ^ r * ‖iteratedFDeriv ℝ p (f i n) q‖ ≤ C)
    (hlim : ∀ n q, Tendsto (fun i => f i n q) atTop (𝓝 (f₀ n q))) :
    (∀ n : κ → ℝ, Integrable (fun q => cexp ((∑ j, n j * q.1 j : ℝ) * I) * f₀ n q) ρ) ∧
      Integrable (fun n : κ → ℝ => ∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f₀ n q ∂ρ) ∧
      Tendsto (fun i => ∫ n : κ → ℝ, ∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i n q ∂ρ) atTop
        (𝓝 (∫ n : κ → ℝ, ∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f₀ n q ∂ρ)) := by
  have hphase : Continuous fun x : (κ → ℝ) × (κ → ℝ) × R =>
      cexp ((∑ j, x.1 j * x.2.1 j : ℝ) * I) := by fun_prop
  set r := finrank ℝ ((κ → ℝ) × R) + 1
  obtain ⟨C, hC⟩ := hb 0 r
  have hCi : Integrable (fun q : (κ → ℝ) × R => C * (1 + ‖q‖) ^ (-(r : ℝ))) ρ :=
    (integrable_one_add_norm (by simp [r])).const_mul C
  have h1 : ∀ n i, AEStronglyMeasurable
      (fun q => cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i n q) ρ := fun n i =>
    ((hphase.mul (hc i)).comp (Continuous.prodMk_right n)).aestronglyMeasurable
  have h2 : ∀ n i q, ‖cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i n q‖ ≤
      C * (1 + ‖q‖) ^ (-(r : ℝ)) := fun n i q => by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    simpa using hC i n q
  have h3 : ∀ n q, Tendsto (fun i => cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i n q) atTop
      (𝓝 (cexp ((∑ j, n j * q.1 j : ℝ) * I) * f₀ n q)) := fun n q => (hlim n q).const_mul _
  have h4 : ∀ n : κ → ℝ, Tendsto (fun i => ∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i n q ∂ρ)
      atTop (𝓝 (∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f₀ n q ∂ρ)) := fun n =>
    tendsto_integral_of_dominated_convergence _ (h1 n) hCi
      (fun i => Eventually.of_forall (h2 n i)) (Eventually.of_forall (h3 n))
  obtain ⟨B, hB⟩ := exists_norm_integral_le ρ (f := fun i : ℕ × (κ → ℝ) => f i.1 i.2)
    (fun i => hf i.1 i.2)
    (fun p r => (hb p r).imp fun C hC i q => hC i.1 i.2 q) (Fintype.card κ + 1)
  have hBi : Integrable (fun n : κ → ℝ => B * (1 + ‖n‖) ^ (-((Fintype.card κ + 1 : ℕ) : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul B
  have h5 : ∀ i, AEStronglyMeasurable
      fun n : κ → ℝ => ∫ q, cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i n q ∂ρ := fun i =>
    ((hphase.mul (hc i)).stronglyMeasurable.integral_prod_right
      (f := fun n q => cexp ((∑ j, n j * q.1 j : ℝ) * I) * f i n q)).aestronglyMeasurable
  exact ⟨fun n => integrable_of_tendsto hCi (h1 n) (h2 n) (h3 n),
    integrable_of_tendsto hBi h5 (fun i n => hB (i, n) n) h4,
    tendsto_integral_of_dominated_convergence _ h5 hBi
      (fun i => Eventually.of_forall fun n => hB (i, n) n) (Eventually.of_forall h4)⟩

end OscillatoryIntegral

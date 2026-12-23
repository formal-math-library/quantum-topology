/-
The gradient of a solution of the Laplace equation with a divergence on the right.
-/
import Canon.Lemmas.FloerAnalysis.LP.DirectionalAverage

/-!
# The Laplace equation in divergence form

If the Laplacian of a test function `u` is the divergence of `f`, then every first derivative of
`u` is obtained from the components of `f` by two Riesz transforms, and so it is bounded by them in
`L^(2^(k+1))`.
-/

open MeasureTheory FourierTransform SchwartzMap LineDeriv Laplacian
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The inverse Fourier transform of a derivative. -/
theorem fourierInv_lineDerivOp_apply (u : 𝓢(V, ℂ)) (v ξ : V) :
    𝓕⁻ (∂_{v} u) ξ = -(2 * Real.pi * Complex.I) * ((⟪v, ξ⟫ : ℂ) * 𝓕⁻ u ξ) := by
  have : (inner ℝ · v : V → ℝ).HasTemperateGrowth := by fun_prop
  rw [fourierInv_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply this, smul_eq_mul,
    Complex.real_smul, real_inner_comm]

/-- **The gradient of a solution of `Δ u = div f` is bounded by `f` in `L^(2^(k+1))`.** -/
theorem exists_eLpNorm_fderiv_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (u : 𝓢(V, ℂ)) (f : ι → 𝓢(V, ℂ)), Δ u = ∑ j, ∂_{b j} (f j) → ∀ v : V,
      eLpNorm (fun x => fderiv ℝ u x v) (2 ^ (k + 1)) (volume : Measure V) ≤
        C * ‖v‖ₑ * ∑ j, eLpNorm (f j) (2 ^ (k + 1)) volume := by
  obtain ⟨A, hA⟩ := exists_eLpNorm_fourier_riesz_le V k
  refine ⟨A * A, fun u f hu v => ?_⟩
  set R : ι → V → ℂ := fun j ξ => ((⟪b j, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * 𝓕⁻ (f j) ξ with hR
  have hfb : ∀ j ξ, ‖𝓕⁻ (f j) ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ (f j)) := fun j =>
    norm_le_seminorm ℝ (𝓕⁻ (f j))
  have hRb := fun j => riesz_mul_integrable_bounded (b j) (𝓕⁻ (f j)).integrable (hfb j)
  have hsum : 𝓕 (fun ξ => ∑ j, R j ξ) = ∑ j, 𝓕 (R j) := by
    funext x
    simp only [Finset.sum_apply, Real.fourier_eq, Finset.smul_sum]
    exact integral_finsetSum _ fun j _ => (Real.fourierIntegral_convergent_iff x).2 (hRb j).1
  have hquot : ((𝓕⁻ (∂_{v} u) : 𝓢(V, ℂ)) : V → ℂ) =
      fun ξ => ((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * ∑ j, R j ξ := by
    funext ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [fourierInv_lineDerivOp_apply]
    have hξ' : (‖ξ‖ : ℂ) ≠ 0 := by simpa using hξ
    have hπ : -(2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    have hn : (∑ j, (⟪b j, ξ⟫ : ℂ) * (⟪b j, ξ⟫ : ℂ)) = (‖ξ‖ : ℂ) ^ 2 := by
      exact_mod_cast (Finset.sum_congr rfl fun j _ => (sq _).symm).trans (b.sum_sq_inner_right ξ)
    have h := congr(𝓕⁻ ($hu) ξ)
    rw [laplacian_eq_sum b] at h
    simp only [FourierTransform.fourierInv_sum, sum_apply, fourierInv_lineDerivOp_apply] at h
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_right_inj' hπ] at h
    have hR' : ∑ j, R j ξ = (∑ j, (⟪b j, ξ⟫ : ℂ) * 𝓕⁻ (f j) ξ) / ‖ξ‖ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [hR, Complex.ofReal_div, div_mul_eq_mul_div]
    have hu' : ∑ j, (⟪b j, ξ⟫ : ℂ) * (-(2 * Real.pi * Complex.I) * ((⟪b j, ξ⟫ : ℂ) * 𝓕⁻ u ξ)) =
        -(2 * Real.pi * Complex.I) * (‖ξ‖ : ℂ) ^ 2 * 𝓕⁻ u ξ := by
      rw [← hn, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [fourierInv_lineDerivOp_apply, hR', ← h, hu', Complex.ofReal_div]
    field_simp
  have hv : (fun x => fderiv ℝ u x v) = 𝓕 fun ξ => ((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * ∑ j, R j ξ := by
    rw [← hquot, ← fourier_coe, fourier_fourierInv_eq]
    rfl
  rw [hv]
  refine (hA v _ (integrable_finsetSum _ fun j _ => (hRb j).1) ⟨_, fun ξ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hRb j).2 ξ)⟩).trans ?_
  rw [hsum]
  have hj : ∀ j, eLpNorm (𝓕 (R j)) (2 ^ (k + 1)) (volume : Measure V) ≤
      A * eLpNorm (f j) (2 ^ (k + 1)) volume := by
    intro j
    have h := hA (b j) _ (𝓕⁻ (f j)).integrable ⟨_, hfb j⟩
    have h1 : ‖b j‖ₑ = 1 := by rw [← ofReal_norm, b.norm_eq_one, ENNReal.ofReal_one]
    rwa [h1, mul_one, ← fourier_coe, fourier_fourierInv_eq] at h
  refine (mul_le_mul' le_rfl ((eLpNorm_sum_le (fun j _ => (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner (hRb j).1).aestronglyMeasurable)
    (one_le_pow₀ one_le_two)).trans (Finset.sum_le_sum fun j _ => hj j))).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ENNReal.coe_mul]
  ring

end FloerAnalysis

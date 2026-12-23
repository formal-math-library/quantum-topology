import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded functions on a linear subspace as tempered distributions

Integration of Schwartz functions against a bounded continuous function on an embedded linear
subspace is a continuous linear functional, so it is a tempered distribution.
-/

open MeasureTheory Filter
open scoped SchwartzMap

noncomputable section

namespace AndersenKashaev

/-- Integration against a bounded continuous function is continuous on Schwartz space. -/
theorem exists_clm_eq_integral_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure E)
    [μ.HasTemperateGrowth] {h : E → ℂ} (hh : Continuous h) {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) :
    ∃ T : 𝓢(E, ℂ) →L[ℂ] ℂ, ∀ f : 𝓢(E, ℂ),
      Integrable (fun x => h x * f x) μ ∧ T f = ∫ x, h x * f x ∂μ := by
  have hint : ∀ f : 𝓢(E, ℂ), Integrable (fun x => h x * f x) μ := fun f =>
    f.integrable.bdd_mul hh.aestronglyMeasurable (Eventually.of_forall hM)
  obtain ⟨s, C, hC0, hC⟩ : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓢(E, ℂ),
      ∫ x, ‖f x‖ ∂μ ≤ C * s.sup (schwartzSeminormFamily ℂ E ℂ) f := by
    rcases Measure.HasTemperateGrowth.exists_integrable (μ := μ) with ⟨n, hn⟩
    refine ⟨Finset.Iic (n, 0), 2 ^ n * ∫ x : E, (1 + ‖x‖) ^ (-(n : ℝ)) ∂μ, by positivity,
      fun f => ?_⟩
    have h' : ∀ x, ‖f x‖ ≤ (1 + ‖x‖) ^ (-(n : ℝ)) *
        (2 ^ n * ((Finset.Iic (n, 0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) f) := by
      intro x
      rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' (by positivity),
        Real.rpow_natCast]
      simpa using SchwartzMap.one_add_le_sup_seminorm_apply (m := (n, 0)) (k := n) (n := 0)
        le_rfl le_rfl f x
    refine (integral_mono (by simpa using f.integrable_pow_mul μ 0) ?_ h').trans (le_of_eq ?_)
    · exact hn.mul_const _
    · unfold schwartzSeminormFamily
      rw [integral_mul_const, ← mul_assoc, mul_comm (2 ^ n : ℝ)]
  refine ⟨SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ x, h x * f x ∂μ)
    (fun f g => by simp only [add_apply, mul_add]; exact integral_add (hint f) (hint g))
    (fun a f => by
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring))
    ⟨s, |M| * C, by positivity, fun f => ?_⟩, fun f => ⟨hint f, rfl⟩⟩
  calc ‖∫ x, h x * f x ∂μ‖ ≤ ∫ x, ‖h x * f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, |M| * ‖f x‖ ∂μ := by
        refine integral_mono (hint f).norm (f.integrable.norm.const_mul _) fun x => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_abs_self M)) (norm_nonneg _)
    _ ≤ |M| * C * s.sup (schwartzSeminormFamily ℂ E ℂ) f := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC f) (abs_nonneg M)

/-- Integration over an embedded linear subspace against a bounded continuous function is a
tempered distribution of the ambient space. -/
theorem exists_clm_eq_integral_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] (e : F →L[ℝ] E)
    (he : Function.Injective e) {h : F → ℂ} (hh : Continuous h) {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) :
    ∃ T : 𝓢(E, ℂ) →L[ℂ] ℂ, ∀ f : 𝓢(E, ℂ),
      Integrable (fun x => h x * f (e x)) μ ∧ T f = ∫ x, h x * f (e x) ∂μ := by
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith e.toLinearMap
    (LinearMap.ker_eq_bot.2 he)
  obtain ⟨T, hT⟩ := exists_clm_eq_integral_mul μ hh hM
  refine ⟨T.comp (SchwartzMap.compCLMOfAntilipschitz ℂ e.hasTemperateGrowth hK), fun f => ?_⟩
  obtain ⟨h₁, h₂⟩ := hT (SchwartzMap.compCLMOfAntilipschitz ℂ e.hasTemperateGrowth hK f)
  exact ⟨by simpa using h₁, by simpa using h₂⟩

end AndersenKashaev

/-
The Weil representation of `SL(2, ℝ)` on the Schwartz functions of the complex numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.Real
import Canon.Lemmas.ComplementaryLemmas.Weil.Gaussian
import Canon.Lemmas.ComplementaryLemmas.Weil.RealModule
import Canon.NumberTheory.Automorphic.JacquetLanglands.Measure
import Mathlib.Analysis.Fourier.Inversion

/-!
# The Weil representation of the complex numbers

The complex numbers are a quadratic extension of the real numbers. The representation of `SL(2, ℝ)`
on the Schwartz functions of `ℂ` has the formulas of Weil for the character `exp(2πix)`.

## Main results

* `ComplementaryLemmas.Weil.isCompact_normOne_complex`
* `ComplementaryLemmas.Weil.isSelfDualFor_complex`
* `ComplementaryLemmas.Weil.exists_weil_formulas_complex`
-/

open MeasureTheory Matrix WeilRep Complex SchwartzMap
open scoped FourierTransform Real NNReal Pointwise RealInnerProductSpace

noncomputable section

namespace ComplementaryLemmas.Weil

/-- The complex conjugation, with trace `2 re x` and norm `|x|²`. -/
def complexInvolution : Algebra.StandardInvolution ℝ ℂ :=
  ⟨conjAe.toLinearMap, (2 : ℝ) • reLm, normSq.toMonoidHom, map_one conjAe,
    fun x y => (map_mul conjAe x y).trans (mul_comm _ _), conj_conj,
    fun x => (add_conj x).trans (by simp), mul_conj, fun x => (mul_comm _ _).trans (mul_conj x)⟩

theorem complexInvolution_norm (x : ℂ) : complexInvolution.norm x = ‖x‖ ^ 2 :=
  normSq_eq_norm_sq x

/-- The complex numbers of absolute value one are compact. -/
theorem isCompact_normOne_complex : IsCompact (normOne complexInvolution.norm : Set ℂˣ) := by
  have h : (normOne complexInvolution.norm : Set ℂˣ) = Set.range Circle.toUnits := by
    ext u
    rw [SetLike.mem_coe, normOne, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map]
    change complexInvolution.norm u = 1 ↔ _
    rw [complexInvolution_norm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    refine ⟨fun hu => ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, Units.ext rfl⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact z.norm_coe
  have h1 : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  rw [h]
  exact isCompact_range (Units.continuous_iff.2 ⟨h1, h1.comp continuous_inv⟩)

/-- The Fourier transform of `ℂ` for the character `exp(4πi re x)`. -/
theorem integral_fourierChar_trace_mul (f : ℂ → ℂ) (x : ℂ) :
    ∫ y, (Real.fourierChar (complexInvolution.trace (x * y)) : ℂ) * f y =
      𝓕⁻ f ((2 : ℝ) • conjLIE x) := by
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h : complexInvolution.trace (x * y) = ⟪y, (2 : ℝ) • conjLIE x⟫ := by
    change (2 : ℝ) * (x * y).re = _
    rw [inner_smul_right, Complex.inner, conjLIE_apply, ← map_mul, conj_re]
  change (Real.fourierChar (complexInvolution.trace (x * y)) : ℂ) * f y =
    (Real.fourierChar ⟪y, (2 : ℝ) • conjLIE x⟫ : ℂ) * f y
  rw [h]

/-- Twice the Lebesgue measure of `ℂ` is self-dual for the character `exp(4πi re x)`. -/
theorem isSelfDualFor_complex :
    ((2 : ℝ≥0) • volume : Measure ℂ).IsSelfDualFor Real.fourierChar complexInvolution.trace := by
  refine ⟨Measure.IsAddHaarMeasure.nnreal_smul _ two_ne_zero, fun f hc hf hF => ?_⟩
  have h1 : ∀ x, ∫ y, (Real.fourierChar (complexInvolution.trace (x * y)) : ℂ) * f y
      ∂((2 : ℝ≥0) • volume) = 2 * 𝓕⁻ f ((2 : ℝ) • conjLIE x) := fun x => by
    rw [integral_smul_nnreal_measure, integral_fourierChar_trace_mul, NNReal.smul_def, real_smul]
    rfl
  simp only [h1] at hF ⊢
  have hi {g : ℂ → ℂ} (hg : Integrable g ((2 : ℝ≥0) • volume)) : Integrable g :=
    (integrable_smul_measure (c := ((2 : ℝ≥0) : ENNReal)) (by simp) (by simp)).1 hg
  have h2 : Integrable (fun x => 𝓕⁻ f ((2 : ℝ) • conjLIE x)) := by
    simpa using (hi hF).const_mul (1 / 2)
  have h3 : Integrable (𝓕⁻ f) := by
    have h4 := conjLIE.measurePreserving.integrable_comp_emb
      conjLIE.toHomeomorph.measurableEmbedding (g := fun x => 𝓕⁻ f ((2 : ℝ) • x))
    exact (integrable_comp_smul_iff volume _ two_ne_zero).1 (h4.1 h2)
  have h4 : Integrable (𝓕 f) := by
    have h5 := h3.comp_neg
    simp only [Real.fourierInv_eq_fourier_neg, neg_neg] at h5
    exact h5
  have h5 := conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding
    (fun x => 𝓕⁻ f ((2 : ℝ) • x))
  have h6 := (hi hf).fourier_fourierInv_eq h4 hc.continuousAt (v := 0)
  rw [Real.fourier_eq] at h6
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h6
  rw [integral_smul_nnreal_measure, integral_const_mul, h5, Measure.integral_comp_smul, h6,
    finrank_real_complex, NNReal.smul_def, real_smul, real_smul]
  norm_num
  ring

theorem coe_sqrtModule {K : Type*} [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] (u : Kˣ) :
    (sqrtModule K u : ℂ) = ((NNReal.sqrt (distribHaarChar K u) : ℝ) : ℂ) := rfl

/-- The sign of a nonzero real number. -/
def signCharacter : ℝˣ →* ℂˣ :=
  (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ)).comp
    (Units.map ((SignType.castHom.comp signHom : ℝ →*₀ ℝ) : ℝ →* ℝ))

/-- **The Weil representation of the complex numbers**, for the character `exp(2πix)`. -/
theorem exists_weil_formulas_complex :
    ∃ r : Representation ℂ (SpecialLinearGroup (Fin 2) ℝ) (schwartzBruhat ℂ),
      (∃ ω : ℝˣ →* ℂˣ, ∀ (a : ℝˣ) (Φ : schwartzBruhat ℂ) (x : ℂ), (r (torus a) Φ : ℂ → ℂ) x =
        ω a * sqrtModule ℂ (Units.map (algebraMap ℝ ℂ) a) *
          (Φ : ℂ → ℂ) (algebraMap ℝ ℂ a * x)) ∧
      (∀ (z : ℝ) (Φ : schwartzBruhat ℂ) (x : ℂ), (r (upper z) Φ : ℂ → ℂ) x =
        Real.fourierChar (z * complexInvolution.norm x) * (Φ : ℂ → ℂ) x) ∧
      ∃ γ : ℂ, ∀ (Φ : schwartzBruhat ℂ) (x : ℂ), (r (weyl ℝ) Φ : ℂ → ℂ) x =
        γ * fourierTransform Real.fourierChar complexInvolution.trace
          (selfDualMeasure Real.fourierChar complexInvolution.trace) Φ
          (complexInvolution.conj x) := by
  obtain ⟨r, -, hu, ht, hw, -⟩ := exists_representation_complex
    (ν := Units.map complexInvolution.norm) fun h => complexInvolution_norm h
  let e := schwartzMapEquiv ℂ
  let R : Representation ℂ (SpecialLinearGroup (Fin 2) ℝ) (schwartzBruhat ℂ) :=
    (e.conjRingEquiv : Module.End ℂ 𝓢(ℂ, ℂ) →* Module.End ℂ (schwartzBruhat ℂ)).comp r
  have hR (g Φ) (x : ℂ) : (R g Φ : ℂ → ℂ) x = r g (e.symm Φ) x := rfl
  have he (Φ : schwartzBruhat ℂ) (x : ℂ) : e.symm Φ x = (Φ : ℂ → ℂ) x :=
    congrFun (coe_schwartzMapEquiv_symm Φ) x
  have hex : ∃ μ : Measure ℂ, μ.IsSelfDualFor Real.fourierChar complexInvolution.trace :=
    ⟨_, isSelfDualFor_complex⟩
  obtain ⟨c, hc, hμ⟩ : ∃ c : ℝ≥0, c ≠ 0 ∧
      selfDualMeasure Real.fourierChar complexInvolution.trace = c • volume := by
    rw [selfDualMeasure, dif_pos hex]
    have := hex.choose_spec.1
    exact ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
      Measure.isAddLeftInvariant_eq_smul hex.choose volume⟩
  refine ⟨R, ⟨signCharacter, fun a Φ x => ?_⟩, fun z Φ x => ?_, 2 * I / c, fun Φ x => ?_⟩
  · rw [hR, ht, he]
    congr 1
    have h1 : (sqrtModule ℂ (Units.map (algebraMap ℝ ℂ) a) : ℂ) = ((|(a : ℝ)| : ℝ) : ℂ) := by
      rw [coe_sqrtModule, distribHaarChar_complex_eq, NNReal.sqrt_sq, coe_nnnorm]
      exact congrArg _ (norm_real _)
    have h2 : (signCharacter a : ℂ) = ((SignType.sign (a : ℝ) : ℝ) : ℂ) := rfl
    rw [h1, h2, ← ofReal_mul, sign_mul_abs]
  · rw [hR, hu, he]
    congr 1
    rw [complexInvolution_norm, Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  · rw [hR, hw, hμ, fourierTransform, integral_smul_nnreal_measure, NNReal.smul_def, real_smul,
      ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hc)]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    change e.symm Φ y * _ = (Φ : ℂ → ℂ) y *
      (Real.fourierChar ((2 : ℝ) * (starRingEnd ℂ x * y).re) : ℂ)
    rw [he, Real.fourierChar_apply]
    congr 2
    push_cast
    ring

end ComplementaryLemmas.Weil

end

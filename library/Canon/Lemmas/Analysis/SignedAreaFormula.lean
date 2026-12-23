/-
The area formula with signs.
-/
import Canon.Lemmas.FloerAnalysis.EN.AreaFormula
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The area formula with signs

For a differentiable map `f` of a finite-dimensional real normed space and a function `g ≥ 0` the
integral of `det f' * (g ∘ f)` over a measurable set is the integral of `g`, weighted by the number
of preimages, which are counted with the signs of the determinants.

## Main results

* `FloerAnalysis.setIntegral_abs_det_mul_eq`: the area formula for real functions.
* `FloerAnalysis.setIntegral_det_mul_eq`: the area formula with signs.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {s : Set E} {g : E → ℝ}

/-- **The area formula** for real functions. -/
theorem setIntegral_abs_det_mul_eq (hs : MeasurableSet s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hi : IntegrableOn (fun x => |(fderiv ℝ f x).det| * g (f x)) s μ) :
    (∀ᵐ y ∂μ, g y ≠ 0 → (s ∩ f ⁻¹' {y}).Finite) ∧
    Integrable (fun y => (s ∩ f ⁻¹' {y}).ncard * g y) μ ∧
    ∫ x in s, |(fderiv ℝ f x).det| * g (f x) ∂μ = ∫ y, (s ∩ f ⁻¹' {y}).ncard * g y ∂μ := by
  have hf' : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x := fun x hx =>
    (hf x hx).hasFDerivAt.hasFDerivWithinAt
  have h1 := lintegral_abs_det_mul_eq_lintegral_encard_mul μ hs hf' hg.ennreal_ofReal
  have h0 (x : E) : ENNReal.ofReal |(fderiv ℝ f x).det| * ENNReal.ofReal (g (f x)) =
      ENNReal.ofReal (|(fderiv ℝ f x).det| * g (f x)) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
  have h2 : ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * ENNReal.ofReal (g (f x)) ∂μ ≠ ∞ := by
    simp only [h0]
    exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun x =>
      mul_nonneg (abs_nonneg _) (hg0 _))).1 hi.2).ne
  have h3 := ae_finite_preimage μ hs hf' hg.ennreal_ofReal h2
  have h4 (y : E) : ((s ∩ f ⁻¹' {y}).ncard : ℝ) =
      ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞).toReal := by
    rcases (s ∩ f ⁻¹' {y}).finite_or_infinite with h | h
    · rw [← h.cast_ncard_eq]
      simp
    · simp [h.ncard, h.encard_eq]
  have h5 : AEStronglyMeasurable (fun y => (s ∩ f ⁻¹' {y}).ncard * g y) μ := by
    simp only [h4]
    exact ((aemeasurable_encard_preimage μ hs hf').ennreal_toReal.mul
      hg.aemeasurable).aestronglyMeasurable
  have h6 : (fun y => ENNReal.ofReal ((s ∩ f ⁻¹' {y}).ncard * g y)) =ᵐ[μ]
      fun y => (s ∩ f ⁻¹' {y}).encard * ENNReal.ofReal (g y) := by
    filter_upwards [h3] with y hy
    rw [ENNReal.ofReal_mul (by positivity)]
    by_cases h : g y = 0
    · simp [h]
    · have h7 := hy (by simpa using lt_of_le_of_ne (hg0 y) (Ne.symm h))
      rw [h4, ENNReal.ofReal_toReal]
      simpa using h7
  have h7 : ∀ᵐ y ∂μ, 0 ≤ (s ∩ f ⁻¹' {y}).ncard * g y := .of_forall fun y => by
    have := hg0 y
    positivity
  refine ⟨?_, ⟨h5, ?_⟩, ?_⟩
  · filter_upwards [h3] with y hy h
    exact hy (by simpa using lt_of_le_of_ne (hg0 y) (Ne.symm h))
  · rw [hasFiniteIntegral_iff_ofReal h7, lintegral_congr_ae h6, ← h1]
    exact h2.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => mul_nonneg (abs_nonneg _) (hg0 _))
      hi.1, integral_eq_lintegral_of_nonneg_ae h7 h5, lintegral_congr_ae h6, ← h1]
    simp only [h0]

/-- **The area formula with signs.** -/
theorem setIntegral_det_mul_eq (hs : MeasurableSet s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hi : IntegrableOn (fun x => (fderiv ℝ f x).det * g (f x)) s μ) :
    (∀ᵐ y ∂μ, g y ≠ 0 → (s ∩ f ⁻¹' {y}).Finite) ∧
    Integrable (fun y => (∑ᶠ x ∈ s ∩ f ⁻¹' {y},
      ((SignType.sign (fderiv ℝ f x).det : ℤ) : ℝ)) * g y) μ ∧
    ∫ x in s, (fderiv ℝ f x).det * g (f x) ∂μ =
      ∫ y, (∑ᶠ x ∈ s ∩ f ⁻¹' {y}, ((SignType.sign (fderiv ℝ f x).det : ℤ) : ℝ)) * g y ∂μ := by
  let d (x : E) : ℝ := (fderiv ℝ f x).det
  have hd : Measurable d :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)
  let S (σ : ℤˣ) : Set E := {x ∈ s | 0 < ((σ : ℤ) : ℝ) * d x}
  have hS (σ : ℤˣ) : MeasurableSet (S σ) :=
    hs.inter (measurableSet_lt measurable_const (measurable_const.mul hd))
  have habs {σ : ℤˣ} {x : E} (hx : x ∈ S σ) : |d x| = ((σ : ℤ) : ℝ) * d x := by
    have h := hx.2
    obtain rfl | rfl := Int.units_eq_one_or σ
    · simpa using (by simpa using h : 0 < d x).le
    · simpa using (by simpa using h : d x < 0).le
  have hdis : Disjoint (S 1) (S (-1)) := disjoint_left.2 fun x hx hx' =>
    (by simpa using hx.2 : 0 < d x).not_gt (by simpa using hx'.2)
  have hi' (σ : ℤˣ) : IntegrableOn (fun x => |d x| * g (f x)) (S σ) μ := by
    refine IntegrableOn.congr_fun (f := fun x => ((σ : ℤ) : ℝ) * (d x * g (f x)))
      ((hi.mono_set (sep_subset _ _)).const_mul _) (fun x hx => ?_) (hS σ)
    simp only [habs hx, mul_assoc]
  have key (σ : ℤˣ) := setIntegral_abs_det_mul_eq μ (hS σ) (fun x hx => hf x hx.1) hg hg0 (hi' σ)
  have hfib : ∀ᵐ y ∂μ, s ∩ f ⁻¹' {y} = (S 1 ∩ f ⁻¹' {y}) ∪ (S (-1) ∩ f ⁻¹' {y}) := by
    filter_upwards [ae_forall_det_ne_zero μ fun x hx =>
      (hf x hx).hasFDerivAt.hasFDerivWithinAt] with y hy
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => ⟨h.1.1, h.2⟩) fun h => ⟨h.1.1, h.2⟩⟩
    rcases lt_or_gt_of_ne (hy x hx.1 hx.2) with h | h
    · exact .inr ⟨⟨hx.1, by simpa using h⟩, hx.2⟩
    · exact .inl ⟨⟨hx.1, by simpa using h⟩, hx.2⟩
  have hfin : ∀ᵐ y ∂μ, g y ≠ 0 → (s ∩ f ⁻¹' {y}).Finite := by
    filter_upwards [hfib, (key 1).1, (key (-1)).1] with y h h1 h2 h0
    exact h ▸ (h1 h0).union (h2 h0)
  have hsum : (fun y => (∑ᶠ x ∈ s ∩ f ⁻¹' {y}, ((SignType.sign (d x) : ℤ) : ℝ)) * g y) =ᵐ[μ]
      fun y => (S 1 ∩ f ⁻¹' {y}).ncard * g y - (S (-1) ∩ f ⁻¹' {y}).ncard * g y := by
    filter_upwards [hfib, (key 1).1, (key (-1)).1] with y h h1 h2
    by_cases h0 : g y = 0
    · simp [h0]
    have h3 (σ : ℤˣ) (hf : (S σ ∩ f ⁻¹' {y}).Finite) :
        ∑ᶠ x ∈ S σ ∩ f ⁻¹' {y}, ((SignType.sign (d x) : ℤ) : ℝ) =
          ((σ : ℤ) : ℝ) * (S σ ∩ f ⁻¹' {y}).ncard := by
      have h4 : ∀ x ∈ S σ ∩ f ⁻¹' {y}, ((SignType.sign (d x) : ℤ) : ℝ) = ((σ : ℤ) : ℝ) := by
        intro x hx
        have h := hx.1.2
        obtain rfl | rfl := Int.units_eq_one_or σ
        · simp [sign_pos (by simpa using h : 0 < d x)]
        · simp [sign_neg (by simpa using h : d x < 0)]
      rw [finsum_mem_congr rfl h4, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const,
        ncard_eq_toFinset_card _ hf, nsmul_eq_mul, mul_comm]
    rw [← sub_mul, h, finsum_mem_union ?_ (h1 h0) (h2 h0), h3 _ (h1 h0), h3 _ (h2 h0)]
    · simp [sub_eq_add_neg]
    · exact hdis.mono inter_subset_left inter_subset_left
  refine ⟨hfin, ((key 1).2.1.sub (key (-1)).2.1).congr hsum.symm, ?_⟩
  rw [integral_congr_ae hsum, integral_sub (key 1).2.1 (key (-1)).2.1, ← (key 1).2.2,
    ← (key (-1)).2.2]
  have h1 (σ : ℤˣ) : ∫ x in S σ, |d x| * g (f x) ∂μ =
      ((σ : ℤ) : ℝ) * ∫ x in S σ, d x * g (f x) ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (hS σ) fun x hx => by simp only [habs hx, mul_assoc]
  have h2 : ∫ x in s, d x * g (f x) ∂μ = ∫ x in S 1 ∪ S (-1), d x * g (f x) ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs
      (union_subset (sep_subset _ _) (sep_subset _ _)) fun x hx => mul_eq_zero_of_left ?_ _
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h | h
    · exact hx.2 (.inr ⟨hx.1, by simpa using h⟩)
    · exact hx.2 (.inl ⟨hx.1, by simpa using h⟩)
  have h3 (σ : ℤˣ) : IntegrableOn (fun x => d x * g (f x)) (S σ) μ := hi.mono_set (sep_subset _ _)
  refine h2.trans ((setIntegral_union hdis (hS _) (h3 _) (h3 _)).trans ?_)
  change _ = (∫ x in S 1, |d x| * g (f x) ∂μ) - ∫ x in S (-1), |d x| * g (f x) ∂μ
  rw [h1, h1]
  simp

end FloerAnalysis

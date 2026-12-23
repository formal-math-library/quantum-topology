/-
The multiplicity of the image of a differentiable map.
-/
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The signed multiplicity of a differentiable map

For a map `f` of a finite-dimensional space to itself that is differentiable on a set `s` of
finite integral of the absolute Jacobian, the integrals `∫_s ρ (f x) det (f' x)` are the integrals
`∫ ρ N` for an integrable function `N` with integer values: the number of preimages counted with
the sign of the Jacobian.

## Main results

* `MeasureTheory.exists_map_withDensity_eq_multiplicity`: on the set where the Jacobian does not
  vanish, the image of its absolute value is a density with values in the natural numbers.
* `MeasureTheory.exists_signed_multiplicity`: the signed statement.
-/

open Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E}

/-- Where the Jacobian does not vanish, the push-forward of its absolute value is a density with
values in the natural numbers or `∞`. -/
theorem exists_map_withDensity_eq_multiplicity (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hdet : ∀ x ∈ s, (f' x).det ≠ 0) :
    ∃ g : E → ℝ≥0∞, Measurable g ∧ (∀ y, g y = ∞ ∨ ∃ m : ℕ, g y = m) ∧
      Measure.map f ((μ.restrict s).withDensity fun x => ENNReal.ofReal |(f' x).det|) =
        μ.withDensity g := by
  classical
  let r : (E →L[ℝ] E) → ℝ≥0 := fun A =>
    if h : A.det ≠ 0 then
      if ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : E →L[ℝ] E)‖₊ = 0 then 1
      else ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : E →L[ℝ] E)‖₊⁻¹ / 2
    else 1
  have rpos : ∀ A, r A ≠ 0 := fun A => by
    simp only [r]
    split_ifs with h₁ h₂
    · exact one_ne_zero
    · simpa using h₂
    · exact one_ne_zero
  obtain ⟨t, A, hdisj, hmeas, hcov, happ, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' r rpos
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, measurable_zero, fun y => Or.inr ⟨0, by simp⟩, by simp⟩
  have hinj : ∀ n, InjOn f (s ∩ t n) := fun n => by
    obtain ⟨y, hy, hAy⟩ := hA hne n
    have hn : (A n).det ≠ 0 := hAy ▸ hdet y hy
    have h := happ n
    refine ApproximatesLinearOn.injOn
      (f' := (A n).toContinuousLinearEquivOfDetNeZero hn) (c := r (A n))
      (by simpa using h) ?_
    by_cases h0 : ‖(((A n).toContinuousLinearEquivOfDetNeZero hn).symm : E →L[ℝ] E)‖₊ = 0
    · left
      refine ⟨fun a b => ?_⟩
      have hz : (((A n).toContinuousLinearEquivOfDetNeZero hn).symm : E →L[ℝ] E) = 0 :=
        nnnorm_eq_zero.1 h0
      have e : ∀ a : E, a = 0 := fun a => by
        rw [← ((A n).toContinuousLinearEquivOfDetNeZero hn).symm_apply_apply a]
        exact DFunLike.congr_fun hz _
      rw [e a, e b]
    · right
      simp only [r, dif_pos hn, if_neg h0]
      exact NNReal.half_lt_self (inv_ne_zero h0)
  have hpm : ∀ n, MeasurableSet (s ∩ t n) := fun n => hs.inter (hmeas n)
  have hd : ∀ n, ∀ x ∈ s ∩ t n, HasFDerivWithinAt f (f' x) (s ∩ t n) x :=
    fun n x hx => (hf' x hx.1).mono inter_subset_left
  have him : ∀ n, MeasurableSet (f '' (s ∩ t n)) :=
    fun n => measurable_image_of_fderivWithin (hpm n) (hd n) (hinj n)
  refine ⟨∑' n, (f '' (s ∩ t n)).indicator 1, ?_, fun y => ?_, ?_⟩
  · have e : (∑' n, (f '' (s ∩ t n)).indicator (1 : E → ℝ≥0∞)) =
        fun y => ∑' n, (f '' (s ∩ t n)).indicator (1 : E → ℝ≥0∞) y :=
      funext fun y => tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)
    rw [e]
    exact Measurable.tsum fun n => measurable_one.indicator (him n)
  · rw [tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]
    have e : (fun n => (f '' (s ∩ t n)).indicator (1 : E → ℝ≥0∞) y) =
        {n | y ∈ f '' (s ∩ t n)}.indicator 1 := by
      funext n
      by_cases h : y ∈ f '' (s ∩ t n)
      · rw [indicator_of_mem h, indicator_of_mem (show n ∈ {n | y ∈ f '' (s ∩ t n)} from h)]
        rfl
      · rw [indicator_of_notMem h,
          indicator_of_notMem (show n ∉ {n | y ∈ f '' (s ∩ t n)} from h)]
    rw [e, ← tsum_subtype]
    simp only [Pi.one_apply, ENNReal.tsum_one]
    cases ENat.card {n | y ∈ f '' (s ∩ t n)} with
    | top => exact Or.inl rfl
    | coe m => exact Or.inr ⟨m, rfl⟩
  · have hdisj' : Pairwise (Function.onFun Disjoint fun n => s ∩ t n) := fun i j hij =>
      (hdisj hij).mono inter_subset_right inter_subset_right
    have hU : μ.restrict s = Measure.sum fun n => μ.restrict (s ∩ t n) := by
      conv_lhs => rw [show s = ⋃ n, s ∩ t n by rw [← inter_iUnion, inter_eq_left.2 hcov]]
      exact Measure.restrict_iUnion hdisj' hpm
    rw [withDensity_tsum fun n => measurable_one.indicator (him n), hU, withDensity_sum]
    rw [Measure.map_sum]
    · exact congrArg Measure.sum (funext fun n => by
        rw [map_withDensity_abs_det_fderiv_eq_addHaar μ (hpm n).nullMeasurableSet (hd n) (hinj n),
          withDensity_indicator_one (him n)])
    · rw [← withDensity_sum, ← hU]
      exact (ContinuousOn.aemeasurable
        (fun x hx => (hf' x hx).continuousWithinAt) hs).mono_ac
          (withDensity_absolutelyContinuous _ _)

/-- For a map differentiable on an open set containing `s` with integrable Jacobian on `s`, the
integrals `∫_s ρ (f x) det (fderiv ℝ f x)` are `∫ ρ N` for an integrable integer-valued `N`. -/
theorem exists_signed_multiplicity (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hint : IntegrableOn (fun x => (fderiv ℝ f x).det) s μ) :
    ∃ N : E → ℝ, Integrable N μ ∧ (∀ y, ∃ n : ℤ, N y = n) ∧
      ∀ ρ : E → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
        ∫ x in s, ρ (f x) * (fderiv ℝ f x).det ∂μ = ∫ y, ρ y * N y ∂μ := by
  let d : E → ℝ := fun x => (fderiv ℝ f x).det
  have hdm : Measurable d :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)
  have key : ∀ S : Set E, MeasurableSet S → S ⊆ s → (∀ x ∈ S, d x ≠ 0) →
      ∃ N : E → ℝ, Integrable N μ ∧ (∀ y, ∃ n : ℤ, N y = n) ∧
        ∀ ρ : E → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
          ∫ x in S, ρ (f x) * |d x| ∂μ = ∫ y, ρ y * N y ∂μ := by
    intro S hS hSs hne
    obtain ⟨g, hgm, hgv, hmap⟩ := exists_map_withDensity_eq_multiplicity μ hS
      (fun x hx => (hf x (hSs hx)).hasFDerivAt.hasFDerivWithinAt) hne
    have hfm : AEMeasurable f (μ.restrict S) := ContinuousOn.aemeasurable
      (fun x hx => (hf x (hSs hx)).continuousAt.continuousWithinAt) hS
    have hfm' : AEMeasurable f
        ((μ.restrict S).withDensity fun x => ENNReal.ofReal |d x|) :=
      hfm.mono_ac (withDensity_absolutelyContinuous _ _)
    have hfin : ∫⁻ y, g y ∂μ ≠ ∞ := by
      have h1 : μ.withDensity g univ = ∫⁻ x in S, ENNReal.ofReal |d x| ∂μ := by
        rw [← hmap, Measure.map_apply_of_aemeasurable hfm' MeasurableSet.univ, preimage_univ,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      rw [h1]
      have h2 := (hint.mono_set hSs).abs.hasFiniteIntegral
      simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs, abs_abs] at h2
      exact h2.ne
    have hlt : ∀ᵐ y ∂μ, g y < ∞ := ae_lt_top hgm hfin
    refine ⟨fun y => (g y).toReal, integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hfin,
      fun y => ?_, fun ρ hρ _ => ?_⟩
    · rcases hgv y with h | ⟨m, h⟩
      · exact ⟨0, by simp [h]⟩
      · exact ⟨m, by simp [h]⟩
    · have h1 : ∫ y, ρ y ∂(μ.withDensity g) = ∫ y, ρ y * (g y).toReal ∂μ := by
        rw [integral_withDensity_eq_integral_toReal_smul hgm hlt]
        simp only [smul_eq_mul, mul_comm]
      rw [← h1, ← hmap, integral_map hfm' hρ.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul (show Measurable fun x => ENNReal.ofReal |d x|
            from (continuous_abs.measurable.comp hdm).ennreal_ofReal)
          (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]
  have hp : MeasurableSet (s ∩ {x | 0 < d x}) := hs.inter (measurableSet_lt measurable_const hdm)
  have hn : MeasurableSet (s ∩ {x | d x < 0}) := hs.inter (measurableSet_lt hdm measurable_const)
  obtain ⟨P, hPi, hPz, hP⟩ := key _ hp inter_subset_left fun x hx => ne_of_gt hx.2
  obtain ⟨Q, hQi, hQz, hQ⟩ := key _ hn inter_subset_left fun x hx => ne_of_lt hx.2
  refine ⟨P - Q, hPi.sub hQi, fun y => ?_, fun ρ hρ hb => ?_⟩
  · obtain ⟨a, ha⟩ := hPz y
    obtain ⟨b, hb⟩ := hQz y
    exact ⟨a - b, by simp [ha, hb]⟩
  · obtain ⟨C, hC⟩ := hb
    have hsplit : ∀ x, s.indicator (fun x => ρ (f x) * d x) x =
        (s ∩ {x | 0 < d x}).indicator (fun x => ρ (f x) * |d x|) x -
          (s ∩ {x | d x < 0}).indicator (fun x => ρ (f x) * |d x|) x := by
      intro x
      by_cases hx : x ∈ s
      · rcases lt_trichotomy (d x) 0 with h | h | h
        · simp [Set.indicator, hx, h, h.not_gt, abs_of_neg h]
        · simp [Set.indicator, hx, h]
        · simp [Set.indicator, hx, h, h.not_gt, abs_of_pos h]
      · simp [Set.indicator, hx]
    have hfm : AEMeasurable f (μ.restrict s) := ContinuousOn.aemeasurable
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hs
    have hi : IntegrableOn (fun x => ρ (f x) * |d x|) s μ :=
      hint.abs.bdd_mul (hρ.comp_aemeasurable hfm).aestronglyMeasurable
        (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC (f x)))
    have hρN : ∀ N : E → ℝ, Integrable N μ → Integrable (fun y => ρ y * N y) μ := fun N hN =>
      hN.bdd_mul hρ.aestronglyMeasurable
        (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hC y))
    have e1 : ∫ x in s, ρ (f x) * (fderiv ℝ f x).det ∂μ =
        (∫ x in s ∩ {x | 0 < d x}, ρ (f x) * |d x| ∂μ) -
          ∫ x in s ∩ {x | d x < 0}, ρ (f x) * |d x| ∂μ := by
      rw [← integral_indicator hs, ← integral_indicator hp, ← integral_indicator hn,
        ← integral_sub
          ((integrable_indicator_iff hp).2 (hi.mono_set inter_subset_left))
          ((integrable_indicator_iff hn).2 (hi.mono_set inter_subset_left))]
      exact integral_congr_ae (Eventually.of_forall hsplit)
    rw [e1, hP ρ hρ ⟨C, hC⟩, hQ ρ hρ ⟨C, hC⟩, ← integral_sub (hρN P hPi) (hρN Q hQi)]
    simp only [Pi.sub_apply, mul_sub]

end MeasureTheory

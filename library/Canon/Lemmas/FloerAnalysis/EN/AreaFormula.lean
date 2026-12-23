/-
The area formula with multiplicity for differentiable maps of a finite-dimensional space.
-/
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The area formula with multiplicity

For a map `f` of a finite-dimensional real normed space, differentiable on a measurable set `s`
and not assumed injective, the integral over `s` of `|det f'| * (g ∘ f)` is the integral of `g`
weighted by the number of preimages in `s`.  The pieces of positive and of negative determinant
taken separately give the formula for the signed count of preimages, which is the degree.

## Main results

* `FloerAnalysis.lintegral_abs_det_mul_eq_lintegral_encard_mul`: the area formula.
* `FloerAnalysis.ae_forall_det_ne_zero`: almost every point is a regular value.
* `FloerAnalysis.ae_finite_preimage`: where `g` does not vanish, almost every fibre is finite
  when the integral is.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E}

/-- Almost every point is a regular value of a map differentiable on a set. -/
theorem ae_forall_det_ne_zero (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ∀ᵐ y ∂μ, ∀ x ∈ s, f x = y → (f' x).det ≠ 0 := by
  have h : μ (f '' {x | x ∈ s ∧ (f' x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x hx => (hf' x hx.1).mono fun _ hy => hy.1) fun x hx => hx.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with y hy x hx hxy hdet
  exact hy ⟨x, ⟨hx, hdet⟩, hxy⟩

/-- A set on which the determinant of the derivative does not vanish is covered by countably
many disjoint measurable sets on each of which the map is injective. -/
theorem exists_injOn_partition (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hdet : ∀ x ∈ s, (f' x).det ≠ 0) :
    ∃ t : ℕ → Set E, Pairwise (Disjoint on t) ∧ (∀ n, MeasurableSet (t n)) ∧
      (s ⊆ ⋃ n, t n) ∧ ∀ n, InjOn f (s ∩ t n) := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨fun n => if n = 0 then univ else ∅,
      fun i j hij => by rcases eq_or_ne i 0 with rfl | hi <;> simp [onFun, *, hij.symm],
      fun n => by rcases eq_or_ne n 0 with rfl | hn <;> simp [*],
      fun x _ => mem_iUnion.2 ⟨0, by simp⟩,
      fun n x _ y _ _ => Subsingleton.elim x y⟩
  let r : (E →L[ℝ] E) → ℝ≥0 := fun A => if h : A.det = 0 then 1 else
    ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : E →L[ℝ] E)‖₊⁻¹ / 2
  have hpos : ∀ e : E ≃L[ℝ] E, 0 < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := fun e =>
    inv_pos.2 (e.subsingleton_or_nnnorm_symm_pos.resolve_left
      (not_subsingleton_iff_nontrivial.2 hE))
  obtain ⟨t, A, hdisj, hmeas, hcover, happ, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' r (fun A => by
      by_cases h : A.det = 0
      · simp [r, h]
      · simp only [r, h, dite_false]
        exact (half_pos (hpos _)).ne')
  refine ⟨t, hdisj, hmeas, hcover, fun n => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨y, hy, hAy⟩ := hA hs n
  have h : (A n).det ≠ 0 := hAy ▸ hdet y hy
  have hr : r (A n) = _ := dif_neg h
  refine ApproximatesLinearOn.injOn (f' := (A n).toContinuousLinearEquivOfDetNeZero h) ?_
    (Or.inr (half_lt_self (hpos _)))
  simpa [hr] using happ n

/-- The number of points of a countable disjoint union of sets is the sum of their numbers. -/
theorem encard_iUnion_eq_tsum {α ι : Type*} {s : ι → Set α} (h : Pairwise (Disjoint on s)) :
    ((⋃ i, s i).encard : ℝ≥0∞) = ∑' i, ((s i).encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, ← (Set.unionEqSigmaOfDisjoint h).symm.tsum_eq fun _ => (1 : ℝ≥0∞),
    ENNReal.tsum_sigma']
  simp_rw [ENNReal.tsum_set_one]

/-- A set whose points all have the same value `y` under a map injective on it has at most one
point; its number is the indicator of the image at `y`. -/
theorem encard_inter_preimage_singleton {α β : Type*} {f : α → β} {s : Set α} (hf : InjOn f s)
    (y : β) : ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = (f '' s).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  by_cases hy : y ∈ f '' s
  · obtain ⟨x, hx, rfl⟩ := hy
    have h : s ∩ f ⁻¹' {f x} = {x} := by
      ext z
      constructor
      · rintro ⟨hz, hzx⟩
        exact hf hz hx hzx
      · rintro rfl
        exact ⟨hx, rfl⟩
    rw [h, indicator_of_mem (mem_image_of_mem f hx), encard_singleton]
    simp
  · have h : s ∩ f ⁻¹' {y} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hy ⟨x, hx.1, hx.2⟩
    rw [h, indicator_of_notMem hy]
    simp

/-- Off the critical values the preimage count is measurable and satisfies the area formula. -/
theorem aux_of_det_ne_zero (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hdet : ∀ x ∈ s, (f' x).det ≠ 0) :
    Measurable (fun y => ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) ∧ ∀ g : E → ℝ≥0∞, Measurable g →
      ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ =
        ∫⁻ y, (s ∩ f ⁻¹' {y}).encard * g y ∂μ := by
  obtain ⟨t, hdisj, hmeas, hcover, hinj⟩ := exists_injOn_partition hf' hdet
  have hpart : s = ⋃ n, s ∩ t n := by rw [← inter_iUnion, inter_eq_left.2 hcover]
  have hd : Pairwise (Disjoint on fun n => s ∩ t n) := fun i j hij =>
    (hdisj hij).mono inter_subset_right inter_subset_right
  have hst : ∀ n, MeasurableSet (s ∩ t n) := fun n => hs.inter (hmeas n)
  have hd' : ∀ n, ∀ x ∈ s ∩ t n, HasFDerivWithinAt f (f' x) (s ∩ t n) x := fun n x hx =>
    (hf' x hx.1).mono inter_subset_left
  have him : ∀ n, MeasurableSet (f '' (s ∩ t n)) := fun n =>
    measurable_image_of_fderivWithin (hst n) (hd' n) (hinj n)
  have hcount : ∀ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) =
      ∑' n, (f '' (s ∩ t n)).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
    conv_lhs => rw [hpart, iUnion_inter]
    rw [encard_iUnion_eq_tsum fun i j hij => (hd hij).mono inter_subset_left inter_subset_left]
    exact tsum_congr fun n => encard_inter_preimage_singleton (hinj n) y
  refine ⟨?_, fun g hg => ?_⟩
  · simp_rw [hcount]
    exact Measurable.tsum fun n => measurable_const.indicator (him n)
  conv_lhs => rw [hpart]
  rw [lintegral_iUnion hst hd]
  simp_rw [hcount, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun n => by exact ((measurable_const.indicator (him n)).mul hg).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hst n) (hd' n) (hinj n),
    ← lintegral_indicator (him n)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ f '' (s ∩ t n) <;> simp [hy]

variable {μ}

/-- The measurable subset of `s` on which the determinant of the derivative does not vanish,
up to a set of measure zero. -/
theorem exists_measurableSet_det_ne_zero (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ∃ s₀ ⊆ s, MeasurableSet s₀ ∧ (∀ x ∈ s₀, (f' x).det ≠ 0) ∧
      μ {x | x ∈ s ∧ x ∉ s₀ ∧ (f' x).det ≠ 0} = 0 := by
  obtain ⟨D, hD, hDe⟩ := ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
    (aemeasurable_fderivWithin μ hs hf')
  rw [Filter.EventuallyEq, ae_restrict_iff' hs, ae_iff] at hDe
  set N := toMeasurable μ {x | ¬(x ∈ s → (f' x).det = D x)}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact hDe
  refine ⟨(s ∩ D ⁻¹' {0}ᶜ) \ N, fun x hx => hx.1.1,
    ((hs.inter (hD (measurableSet_singleton 0).compl)).diff (measurableSet_toMeasurable _ _)),
    fun x hx => ?_, measure_mono_null (fun x hx => ?_) hN⟩
  · have : (f' x).det = D x := by
      by_contra h
      exact hx.2 (subset_toMeasurable _ _ fun h' => h (h' hx.1.1))
    rw [this]
    exact hx.1.2
  · by_contra h
    refine hx.2.1 ⟨⟨hx.1, ?_⟩, h⟩
    have : (f' x).det = D x := by
      by_contra h1
      exact h (subset_toMeasurable _ _ fun h' => h1 (h' hx.1))
    rw [Set.mem_preimage, ← this]
    exact hx.2.2

/-- The preimage count is, almost everywhere, that of a measurable set without critical points,
and the two sets have the same integral of any multiple of the Jacobian. -/
theorem exists_regular_part (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ∃ s₀ ⊆ s, MeasurableSet s₀ ∧ (∀ x ∈ s₀, (f' x).det ≠ 0) ∧
      (∀ᵐ y ∂μ, s ∩ f ⁻¹' {y} = s₀ ∩ f ⁻¹' {y}) ∧
      ∀ g : E → ℝ≥0∞, ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ =
        ∫⁻ x in s₀, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ := by
  obtain ⟨s₀, hsub, hs₀, hdet, hnull⟩ := exists_measurableSet_det_ne_zero (μ := μ) hs hf'
  refine ⟨s₀, hsub, hs₀, hdet, ?_, fun g => ?_⟩
  · have h : μ (f '' {x | x ∈ s ∧ x ∉ s₀ ∧ (f' x).det ≠ 0}) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        (fun x hx => ((hf' x hx.1).mono fun _ hy => hy.1).differentiableWithinAt) hnull
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h, ae_forall_det_ne_zero μ hf'] with y hy hy'
    ext x
    refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨hsub hx.1, hx.2⟩⟩
    by_contra hx₀
    exact hy ⟨x, ⟨hx.1, hx₀, hy' x hx.1 hx.2⟩, hx.2⟩
  · rw [← lintegral_indicator hs, ← lintegral_indicator hs₀]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    by_cases hx₀ : x ∈ s₀
    · simp [hx₀, hsub hx₀]
    by_cases hxs : x ∈ s
    · have : (f' x).det = 0 := not_not.1 fun h => hx ⟨hxs, hx₀, h⟩
      simp [hxs, hx₀, this]
    · simp [hxs, hx₀]

variable (μ)

/-- The number of preimages in a measurable set is almost everywhere measurable. -/
theorem aemeasurable_encard_preimage (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    AEMeasurable (fun y => ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μ := by
  obtain ⟨s₀, hsub, hs₀, hdet, hae, -⟩ := exists_regular_part (μ := μ) hs hf'
  refine ⟨_, (aux_of_det_ne_zero μ hs₀ (fun x hx => (hf' x (hsub hx)).mono hsub) hdet).1, ?_⟩
  filter_upwards [hae] with y hy
  rw [hy]

/-- **Area formula with multiplicity.** -/
theorem lintegral_abs_det_mul_eq_lintegral_encard_mul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ =
      ∫⁻ y, (s ∩ f ⁻¹' {y}).encard * g y ∂μ := by
  obtain ⟨s₀, hsub, hs₀, hdet, hae, hint⟩ := exists_regular_part (μ := μ) hs hf'
  rw [hint g, (aux_of_det_ne_zero μ hs₀ (fun x hx => (hf' x (hsub hx)).mono hsub) hdet).2 g hg]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with y hy
  rw [hy]

/-- Where `g` does not vanish, almost every fibre is finite when the integral of
`|det f'| * (g ∘ f)` is. -/
theorem ae_finite_preimage (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {g : E → ℝ≥0∞} (hg : Measurable g)
    (hfin : ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ ≠ ∞) :
    ∀ᵐ y ∂μ, g y ≠ 0 → (s ∩ f ⁻¹' {y}).Finite := by
  rw [lintegral_abs_det_mul_eq_lintegral_encard_mul μ hs hf' hg] at hfin
  filter_upwards [ae_lt_top' ((aemeasurable_encard_preimage μ hs hf').mul hg.aemeasurable) hfin]
    with y hy hg0
  rw [← encard_lt_top_iff, ← ENat.toENNReal_lt_top]
  exact (ENNReal.mul_lt_top_iff.1 hy).elim (fun h => h.1) fun h => h.elim
    (fun h => by simp [h]) fun h => absurd h hg0

end FloerAnalysis

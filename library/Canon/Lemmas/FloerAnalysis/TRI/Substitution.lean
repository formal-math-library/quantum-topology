/-
Substitution of a change of variable, followed by a field of linear maps, as an operator on `L^p`.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Substitutions on `L^p`

The transfer between two strip charts of a polygon sends the jet of a map to the jet in the other
chart: on a set `A` it is `x ↦ M x (η (τ x))` for an injective differentiable `τ` with Jacobian
bounded below and a bounded field `M` given by the chain rule and a cut-off, and it is zero off
`A`.

## Main results

* `FloerAnalysis.map_restrict_le_smul_of_le_det`: the push forward of Lebesgue measure by such a
  `τ` is bounded by a multiple of Lebesgue measure.
* `FloerAnalysis.substitution`, `FloerAnalysis.coeFn_substitution`: the bounded operator.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

section Jacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- An injective differentiable map of `A` into `B` with Jacobian at least `δ` pushes the measure
on `A` to at most `δ⁻¹` times the measure on `B`. -/
theorem map_restrict_le_smul_of_le_det {A B : Set E} (hA : MeasurableSet A) {τ : E → E}
    {τ' : E → E →L[ℝ] E} (hd : ∀ x ∈ A, HasFDerivWithinAt τ (τ' x) A x) (hi : InjOn τ A)
    (hAB : MapsTo τ A B) {δ : ℝ} (hδ : 0 < δ) (hdet : ∀ x ∈ A, δ ≤ |(τ' x).det|) :
    Measure.map τ (μ.restrict A) ≤ (ENNReal.ofReal δ)⁻¹ • μ.restrict B := by
  have hm : AEMeasurable τ (μ.restrict A) :=
    (show ContinuousOn τ A from fun x hx => (hd x hx).continuousWithinAt).aemeasurable hA
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply_of_aemeasurable hm hs, Measure.smul_apply, smul_eq_mul]
  obtain ⟨t, ht, htm, hts⟩ : ∃ t, t ⊆ A ∩ τ ⁻¹' s ∧ MeasurableSet t ∧
      μ.restrict A (τ ⁻¹' s) = μ t := by
    have hn : NullMeasurableSet (τ ⁻¹' s) (μ.restrict A) := hm.nullMeasurable hs
    obtain ⟨t, hts, ht, hte⟩ := hn.exists_measurable_subset_ae_eq
    refine ⟨A ∩ t, inter_subset_inter_right A hts, hA.inter ht, ?_⟩
    rw [← measure_congr hte, Measure.restrict_apply ht, inter_comm]
  rw [hts, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hδ).ne') (Or.inl ENNReal.ofReal_ne_top)]
  calc μ t * ENNReal.ofReal δ = ∫⁻ _ in t, ENNReal.ofReal δ ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in t, ENNReal.ofReal |(τ' x).det| ∂μ :=
        setLIntegral_mono' htm fun x hx => ENNReal.ofReal_le_ofReal (hdet x (ht hx).1)
    _ = μ (τ '' t) := lintegral_abs_det_fderiv_eq_addHaar_image μ htm
        (fun x hx => (hd x (ht hx).1).mono fun y hy => (ht hy).1) (hi.mono fun y hy => (ht hy).1)
    _ ≤ μ (s ∩ B) := measure_mono (image_subset_iff.2 fun x hx => ⟨(ht hx).2, hAB (ht hx).1⟩)
    _ = μ.restrict B s := (Measure.restrict_apply hs).symm

end Jacobian

section Operator

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- What a substitution needs: `A` is measurable, `τ` pushes `ν` on `A` to at most `c` times `μ`,
and `M` is measurable and bounded by `C` there. -/
structure IsSubstitution (ν : Measure β) (μ : Measure α) (A : Set β) (τ : β → α)
    (M : β → F →L[ℝ] G) (c : ℝ≥0) (C : ℝ≥0) : Prop where
  measurableSet : MeasurableSet A
  aemeasurable : AEMeasurable τ (ν.restrict A)
  map_le : Measure.map τ (ν.restrict A) ≤ (c : ℝ≥0∞) • μ
  aestronglyMeasurable : AEStronglyMeasurable M (ν.restrict A)
  ae_bound : ∀ᵐ x ∂ν.restrict A, ‖M x‖₊ ≤ C

variable {A : Set β} {τ : β → α} {M : β → F →L[ℝ] G} {c C : ℝ≥0}

/-- The substituted function. -/
def substitutionFun (A : Set β) (τ : β → α) (M : β → F →L[ℝ] G) (η : α → F) : β → G :=
  A.indicator fun x => M x (η (τ x))

omit [Fact (1 ≤ p)] in
theorem IsSubstitution.eLpNorm_le (h : IsSubstitution ν μ A τ M c C) (η : Lp F p μ) :
    MemLp (substitutionFun A τ M η) p ν ∧
      eLpNorm (substitutionFun A τ M η) p ν ≤
        (C : ℝ≥0∞) * ((c : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm η p μ) := by
  have hη : AEStronglyMeasurable η (Measure.map τ (ν.restrict A)) :=
    (Lp.aestronglyMeasurable η).mono_ac (Measure.absolutelyContinuous_of_le_smul h.map_le)
  have hm : AEStronglyMeasurable (fun x => M x (η (τ x))) (ν.restrict A) :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂ h.aestronglyMeasurable
      (hη.comp_aemeasurable h.aemeasurable)
  have hb : eLpNorm (fun x => M x (η (τ x))) p (ν.restrict A) ≤
      (C : ℝ≥0∞) * ((c : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm η p μ) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (h.ae_bound.mono fun x hx =>
      ((M x).le_opNNNorm _).trans (mul_le_mul_of_nonneg_right hx zero_le)) p).trans ?_
    rw [ENNReal.smul_def, smul_eq_mul]
    refine mul_le_mul_right (α := ℝ≥0∞) ?_ _
    rw [show (fun x => η (τ x)) = η ∘ τ from rfl, ← eLpNorm_map_measure hη h.aemeasurable]
    exact (eLpNorm_le_of_measure_le_smul h.map_le).trans_eq (smul_eq_mul _ _)
  have he : eLpNorm (substitutionFun A τ M η) p ν =
      eLpNorm (fun x => M x (η (τ x))) p (ν.restrict A) :=
    eLpNorm_indicator_eq_eLpNorm_restrict h.measurableSet
  refine ⟨⟨(aestronglyMeasurable_indicator_iff h.measurableSet).2 hm, ?_⟩, he.trans_le hb⟩
  refine he.trans_lt (hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.mul_lt_top ?_ (Lp.eLpNorm_lt_top η))))
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top

omit [Fact (1 ≤ p)] in
theorem IsSubstitution.congr_ae (h : IsSubstitution ν μ A τ M c C) {η η' : α → F}
    (he : η =ᵐ[μ] η') : substitutionFun A τ M η =ᵐ[ν] substitutionFun A τ M η' := by
  have h1 : η =ᵐ[Measure.map τ (ν.restrict A)] η' :=
    (Measure.absolutelyContinuous_of_le_smul h.map_le).ae_le he
  filter_upwards [(ae_restrict_iff' h.measurableSet).1 (ae_eq_comp h.aemeasurable h1)] with x hx
  by_cases hxA : x ∈ A
  · simp only [substitutionFun, indicator_of_mem hxA]
    exact congrArg (M x) (hx hxA)
  · simp [substitutionFun, hxA]

/-- The substitution as a linear map on `L^p`. -/
def substitutionLinear (h : IsSubstitution ν μ A τ M c C) : Lp F p μ →ₗ[ℝ] Lp G p ν where
  toFun η := (h.eLpNorm_le η).1.toLp _
  map_add' η η' := by
    ext1
    filter_upwards [(h.eLpNorm_le (η + η')).1.coeFn_toLp, (h.eLpNorm_le η).1.coeFn_toLp,
      (h.eLpNorm_le η').1.coeFn_toLp, h.congr_ae (Lp.coeFn_add η η'),
      Lp.coeFn_add ((h.eLpNorm_le η).1.toLp _) ((h.eLpNorm_le η').1.toLp _)] with x h0 h1 h2 h3 h4
    rw [h0, h4, Pi.add_apply, h1, h2, h3]
    by_cases hx : x ∈ A <;> simp [substitutionFun, hx]
  map_smul' a η := by
    ext1
    filter_upwards [(h.eLpNorm_le (a • η)).1.coeFn_toLp, (h.eLpNorm_le η).1.coeFn_toLp,
      h.congr_ae (Lp.coeFn_smul a η), Lp.coeFn_smul a ((h.eLpNorm_le η).1.toLp _)]
      with x h0 h1 h2 h3
    rw [RingHom.id_apply, h0, h3, Pi.smul_apply, h1, h2]
    by_cases hx : x ∈ A <;> simp [substitutionFun, hx]

/-- **Substitution.**  The bounded operator `η ↦ 1_A · M (η ∘ τ)` between the `L^p` spaces. -/
def substitution (h : IsSubstitution ν μ A τ M c C) : Lp F p μ →L[ℝ] Lp G p ν :=
  (substitutionLinear h).mkContinuous (C * (c : ℝ) ^ (1 / p).toReal) fun η => by
    show ‖(h.eLpNorm_le η).1.toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    refine (ENNReal.toReal_mono ?_ (h.eLpNorm_le η).2).trans_eq ?_
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top)
        (Lp.eLpNorm_ne_top η))
    · simp [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_assoc]

theorem coeFn_substitution (h : IsSubstitution ν μ A τ M c C) (η : Lp F p μ) :
    substitution h η =ᵐ[ν] substitutionFun A τ M η :=
  (h.eLpNorm_le η).1.coeFn_toLp

end Operator

end FloerAnalysis

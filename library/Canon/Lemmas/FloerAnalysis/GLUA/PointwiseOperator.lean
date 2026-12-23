/-
Operators between spaces of `p`-integrable functions given by a bounded field of linear maps.
-/
import Mathlib.MeasureTheory.Function.Holder

/-!
# Pointwise operators

A bounded measurable field `P` of continuous linear maps between normed spaces acts on `L^p`, and
the norm of this action is at most the bound of `P`.  A first order operator
`ξ ↦ ∂ξ/∂s + A ∂ξ/∂t + C ξ` acting on the jets `(ξ, ∂ξ/∂s, ∂ξ/∂t)` is of this form, as is the
multiplication of a jet by a cut-off function, so that their estimates reduce to estimates at a
point.

## Main results

* `FloerAnalysis.GLUA.pointwiseOperator`: the operator of a bounded field.
* `FloerAnalysis.GLUA.norm_pointwiseOperator_le`: an essential bound of the field bounds it.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.GLUA

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A field of linear maps that is strongly measurable and essentially bounded. -/
def IsBoundedField (μ : Measure α) (P : α → E →L[ℝ] F) : Prop :=
  AEStronglyMeasurable P μ ∧ ∃ C : ℝ, ∀ᵐ x ∂μ, ‖P x‖ ≤ C

theorem IsBoundedField.of_bound {P : α → E →L[ℝ] F} (hP : AEStronglyMeasurable P μ) (C : ℝ)
    (h : ∀ x, ‖P x‖ ≤ C) : IsBoundedField μ P :=
  ⟨hP, C, .of_forall h⟩

omit [Fact (1 ≤ p)] in
/-- The values of a bounded field at a function in `L^p` form a function in `L^p`. -/
theorem IsBoundedField.memLp_apply {P : α → E →L[ℝ] F} (hP : IsBoundedField μ P)
    (f : Lp E p μ) : MemLp (fun x => P x (f x)) p μ := by
  obtain ⟨hPm, C, hC⟩ := hP
  refine (Lp.memLp f).of_le_mul (c := C)
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂ hPm
      (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hC] with x h
  exact ((P x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The pointwise values of a bounded field, as a linear map on `L^p`. -/
def pointwiseLinearMap (P : α → E →L[ℝ] F) (hP : IsBoundedField μ P) :
    Lp E p μ →ₗ[ℝ] Lp F p μ where
  toFun f := MemLp.toLp _ (hP.memLp_apply f)
  map_add' f g := by
    ext1
    filter_upwards [(hP.memLp_apply (f + g)).coeFn_toLp, (hP.memLp_apply f).coeFn_toLp,
      (hP.memLp_apply g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add (MemLp.toLp _ (hP.memLp_apply f)) (MemLp.toLp _ (hP.memLp_apply g))]
      with x h h₁ h₂ h₃ h₄
    rw [h, h₄, Pi.add_apply, h₁, h₂, h₃, Pi.add_apply, map_add]
  map_smul' c f := by
    ext1
    filter_upwards [(hP.memLp_apply (c • f)).coeFn_toLp, (hP.memLp_apply f).coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (MemLp.toLp _ (hP.memLp_apply f))] with x h h₁ h₂ h₃
    rw [RingHom.id_apply, h, h₃, Pi.smul_apply, h₁, h₂, Pi.smul_apply, map_smul]

omit [Fact (1 ≤ p)] in
/-- An essential bound of the field bounds the pointwise operator. -/
theorem norm_pointwiseLinearMap_le (P : α → E →L[ℝ] F) (hP : IsBoundedField μ P) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖P x‖ ≤ C) (f : Lp E p μ) :
    ‖pointwiseLinearMap P hP f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (c := C) ?_
  have e : pointwiseLinearMap P hP f = MemLp.toLp _ (hP.memLp_apply f) := rfl
  rw [e]
  filter_upwards [(hP.memLp_apply f).coeFn_toLp, hC] with x h hx
  rw [h]
  exact ((P x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The operator of a bounded field on `L^p`. -/
def pointwiseOperator (P : α → E →L[ℝ] F) (hP : IsBoundedField μ P) :
    Lp E p μ →L[ℝ] Lp F p μ :=
  (pointwiseLinearMap (p := p) P hP).mkContinuous (max hP.2.choose 0) fun f =>
    norm_pointwiseLinearMap_le P hP
      (hP.2.choose_spec.mono fun _ h => h.trans (le_max_left _ _)) f

theorem coeFn_pointwiseOperator (P : α → E →L[ℝ] F) (hP : IsBoundedField μ P) (f : Lp E p μ) :
    pointwiseOperator P hP f =ᵐ[μ] fun x => P x (f x) :=
  (hP.memLp_apply f).coeFn_toLp

/-- An essential bound of the field bounds the norm of the operator. -/
theorem norm_pointwiseOperator_le (P : α → E →L[ℝ] F) (hP : IsBoundedField μ P) {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖P x‖ ≤ C) :
    ‖(pointwiseOperator P hP : Lp E p μ →L[ℝ] Lp F p μ)‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀ fun f => norm_pointwiseLinearMap_le P hP hC f

end FloerAnalysis.GLUA

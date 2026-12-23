/-
Smooth complex valued forms and their real and imaginary parts.
-/
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Cochains
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Complexification

/-!
# Complex valued forms on a manifold

The smooth complex valued forms on a manifold are the complexification of the smooth real forms.

## Main definitions

* `FurtherNotions.DeligneWeight.complexForms I M q`: the smooth complex valued forms of degree `q`.
* `FurtherNotions.DeligneWeight.complexFormDeriv I M q`: the exterior derivative.
* `FurtherNotions.DeligneWeight.complexFormsEquiv I M q`: the real and the imaginary part.
-/

open Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open FurtherNotions.WeightFiltration

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {q : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]

/-- A form with the values composed with a continuous linear map is smooth. -/
theorem isSmoothForm_comp_continuousLinearMap (L : V →L[ℝ] V₁)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] V} (h : IsSmoothForm I η) :
    IsSmoothForm I fun x => L.compContinuousAlternatingMap (η x) := fun x₀ =>
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin q) L).contDiff.comp_contDiffOn
    (h x₀)).congr fun _ _ => rfl

variable (I M) in
/-- The complex vector space of the **smooth complex valued forms** of degree `q`. -/
def complexForms (q : ℕ) : Submodule ℂ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ) where
  carrier := {η | IsSmoothForm I η}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isSmoothForm_zero
  smul_mem' c _ h := isSmoothForm_comp_continuousLinearMap (c • ContinuousLinearMap.id ℝ ℂ) h

variable (I M) in
/-- The exterior derivative of complex valued forms. -/
def complexFormDeriv (q : ℕ) : complexForms I M q →ₗ[ℂ] complexForms I M (q + 1) where
  toFun η := ⟨extDeriv I η.1, η.2.extDeriv⟩
  map_add' η θ := Subtype.ext (extDeriv_add η.2 θ.2)
  map_smul' c η := Subtype.ext <| funext fun x =>
    extDeriv_comp_continuousLinearMap (c • ContinuousLinearMap.id ℝ ℂ) η.2 x

variable (I M) in
/-- The real and the imaginary part of complex valued forms. -/
def complexFormsEquiv (q : ℕ) : complexForms I M q ≃ₗ[ℂ] Complexification (smoothForms I M q) where
  toFun η := (⟨_, isSmoothForm_comp_continuousLinearMap Complex.reCLM η.2⟩,
    ⟨_, isSmoothForm_comp_continuousLinearMap Complex.imCLM η.2⟩)
  map_add' η θ := rfl
  map_smul' c η := by
    refine Prod.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
      (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
    · exact Complex.mul_re _ _
    · exact Complex.mul_im _ _
  invFun u := ⟨fun x => Complex.ofRealCLM.compContinuousAlternatingMap (u.1.1 x) +
      Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap (u.2.1 x),
    (complexForms I M q).add_mem (isSmoothForm_comp_continuousLinearMap Complex.ofRealCLM u.1.2)
      ((complexForms I M q).smul_mem _
        (isSmoothForm_comp_continuousLinearMap Complex.ofRealCLM u.2.2))⟩
  left_inv η := Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun v => by
    change ((η.1 x v).re : ℂ) + Complex.I * ((η.1 x v).im : ℂ) = η.1 x v
    rw [mul_comm, Complex.re_add_im]
  right_inv u := by
    refine Prod.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
      (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
    · change ((u.1.1 x v : ℂ) + Complex.I * (u.2.1 x v : ℂ)).re = u.1.1 x v
      simp
    · change ((u.1.1 x v : ℂ) + Complex.I * (u.2.1 x v : ℂ)).im = u.2.1 x v
      simp

/-- The real and the imaginary part of a derivative. -/
theorem complexFormsEquiv_complexFormDeriv (η : complexForms I M q) :
    complexFormsEquiv I M (q + 1) (complexFormDeriv I M q η) =
      Complexification.map (formDeriv I M q) (complexFormsEquiv I M q η) :=
  Prod.ext (Subtype.ext (funext fun x =>
      (extDeriv_comp_continuousLinearMap Complex.reCLM η.2 x).symm))
    (Subtype.ext (funext fun x => (extDeriv_comp_continuousLinearMap Complex.imCLM η.2 x).symm))

end FurtherNotions.DeligneWeight

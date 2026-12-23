/-
The algebraic clauses of the non-semisimple TQFT theorem: the twist values and the modified
trace.
-/
import Canon.DGGPR.Statements
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lyubashenko.Proofs.SurgeryAlgebra

/-!
# The scalars `Δ±` and the modified trace

* `DGGPR.twist_values_ne_zero`: the twist values of the integral are nonzero.
* `DGGPR.exists_projectiveTrace`: the modified trace on the projective objects exists and is
  unique up to a nonzero scalar.
-/

open CategoryTheory MonoidalCategory

universe v

namespace DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- The twist values `Δ±` of a nonzero two-sided integral of a factorizable finite ribbon
category are nonzero. -/
theorem twist_values_ne_zero (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    (hw : ∃ w : F ⊗ F ⟶ 𝟙_ C,
      TensorCat.IsLeftCoendPairing F i w ∧ TensorCat.IsNondegeneratePairing w)
    {m : F ⊗ F ⟶ F} (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C)) :
    dp ≠ 0 ∧ dm ≠ 0 := by
  obtain ⟨w, hw, hnd⟩ := hw
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  have hθF' : ∀ X : C, i X ≫ θF.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    rw [Iso.comp_inv_eq, Category.assoc, hθF, ← comp_whiskerRight_assoc]
    simp
  refine ⟨fun h => hF.integral_comp_twist_ne_zero hθ hw.2 hnd hγ hm he hΛi.2 hΛ
    (g := θF.hom ≫ ε) (fun X => (reassoc_of% hθF X) ε |>.trans
      (congrArg (θ.hom.app X ▷ (ᘁX : C) ≫ ·) (he X))) (by rw [hdp, h, zero_smul]),
    fun h => hF.integral_comp_inv_twist_ne_zero hθ hw.2 hnd hm he hΛi.2 hΛ
    (g := θF.inv ≫ ε) (fun X => (reassoc_of% hθF' X) ε |>.trans
      (congrArg (θ.inv.app X ▷ (ᘁX : C) ≫ ·) (he X))) (by rw [hdm, h, zero_smul])⟩

/-- A unimodular finite ribbon category has a nonzero modified trace on its projective objects,
unique up to a nonzero scalar. -/
theorem exists_projectiveTrace (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) :
    ∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      t ≠ 0 ∧ ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      ∀ t', ModifiedTrace.IsRightTrace θ (isProjective C) t' → t' ≠ 0 →
        ∃ c : k, c ≠ 0 ∧ t' = c • t := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := TensorCat.isFiniteTensorCategory_of_isTensor k C
  exact ModifiedTrace.exists_isRightTrace_isProjective k hθ hu

end DGGPR

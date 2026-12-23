/-
A list of the simple objects of a modular category as a family of colours.
-/
import Canon.Homfly.GraphBasis.Proofs.Count.FamilyWeight
import Canon.Homfly.GraphBasis.Proofs.Manifold.LoopGraph
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.TensorCat.Dominates
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The simple objects as a family of colours

A list of the simple objects of a modular category whose simple objects have scalar endomorphisms
is a family of colours: the endomorphisms of a member are the scalars, there is no other morphism
between two members than zero, and every identity is a combination of morphisms through members.
The loop of the unit colour has a non-zero value.

## Main results

* `SkeinStructure.GraphBasis.exists_smul_id_of_listing`,
  `SkeinStructure.GraphBasis.hom_eq_zero_of_listing`,
  `SkeinStructure.GraphBasis.id_mem_span_of_listing`,
  `SkeinStructure.GraphBasis.dominates_of_listing`: the family.
* `SkeinStructure.GraphBasis.exists_eval_loopExpr_unit`: the loop.
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {ι : Type*} {V : ι → C}

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- A member of a list of the simple objects has scalar endomorphisms. -/
theorem exists_smul_id_of_listing (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (e : ι ≃ TensorCat.SimpleClass C) (he : ∀ i, Nonempty ((e i).out ≅ V i)) (i : ι)
    (f : V i ⟶ V i) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := (hS (V i) (Simple.of_iso (he i).some.symm)).2 f
  exact ⟨c, hc.symm.trans (TensorCat.algebraMap_end_apply (V i) c)⟩

/-- Two members of a list of the simple objects have no morphism between them but zero. -/
theorem hom_eq_zero_of_listing (hmod : TensorCat.IsModular k θ)
    (e : ι ≃ TensorCat.SimpleClass C) (he : ∀ i, Nonempty ((e i).out ≅ V i)) {i j : ι}
    (hij : i ≠ j) (f : V i ⟶ V j) : f = 0 := by
  obtain ⟨ab, rfl⟩ := hmod.1.1.abelian
  have hV : ∀ l, Simple (V l) := fun l => Simple.of_iso (he l).some.symm
  have := hV i
  have := hV j
  by_contra hf
  have := isIso_of_hom_simple hf
  exact hij (e.injective ((TensorCat.SimpleClass.mk_out (e i)).symm.trans
    (((TensorCat.SimpleClass.mk_eq_mk_iff _ _).2
      ⟨(he i).some ≪≫ asIso f ≪≫ (he j).some.symm⟩).trans (TensorCat.SimpleClass.mk_out (e j)))))

/-- **Every identity is a combination of morphisms through the members** of a list of the simple
objects. -/
theorem id_mem_span_of_listing (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (e : ι ≃ TensorCat.SimpleClass C) (he : ∀ i, Nonempty ((e i).out ≅ V i)) (A : C) :
    𝟙 A ∈ Submodule.span k {f : A ⟶ A | ∃ (i : ι) (a : A ⟶ V i) (b : V i ⟶ A), f = a ≫ b} := by
  classical
  obtain ⟨ab, rfl⟩ := hmod.1.1.abelian
  have := hmod.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hmod.1.1.monoidalLinear
  obtain ⟨rigid⟩ := hmod.1.1.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have : Finite (Canon.SimpleClass C) := Canon.IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let f : ι ≃ Canon.SimpleClass C := e.trans TensorCat.otherSimpleClassEquiv.symm
  have hf : ∀ i, Nonempty ((f i).rep ≅ V i) := he
  obtain ⟨z, hz⟩ := ((Canon.isCompleteSimpleFamily_rep k (C := C)).composition_bijective A A).2
    (𝟙 A)
  rw [← hz]
  clear hz
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of s t =>
    rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b =>
      obtain ⟨i, rfl⟩ := f.surjective s
      obtain ⟨u⟩ := hf i
      refine Submodule.subset_span ⟨i, a ≫ u.hom, u.inv ≫ b, ?_⟩
      simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- **A list of the simple objects dominates.** -/
theorem dominates_of_listing (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (e : ι ≃ TensorCat.SimpleClass C) (he : ∀ i, Nonempty ((e i).out ≅ V i)) :
    TensorCat.Dominates k V := fun X Y f => by
  have h := Submodule.apply_mem_span_image_of_mem_span (Linear.leftComp k Y f)
    (id_mem_span_of_listing hmod hS e he Y)
  rw [Linear.leftComp_apply, Category.comp_id] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨i, a, b, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨i, f ≫ a, b, (Category.assoc f a b).symm⟩

/-- **The loop of the unit colour** is a non-zero multiple of the empty diagram. -/
theorem exists_eval_loopExpr_unit (hmod : TensorCat.IsModular k θ) :
    ∃ a : k, a ≠ 0 ∧ RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id
        (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) := by
  suffices h : ∀ A : C, (A ≅ 𝟙_ C) → IsIso (RibbonDiagramB.eval θ (loopExpr A)) by
    have := h (𝟙_ C) (Iso.refl _)
    obtain ⟨a, ha⟩ := hmod.1.1.unit_end.2 (RibbonDiagramB.eval θ (loopExpr (𝟙_ C)))
    have ha' : RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) = a • 𝟙 (𝟙_ C) :=
      ha.symm.trans (TensorCat.algebraMap_end_apply _ a)
    refine ⟨a, fun h0 => ?_, by rw [RibbonDiagramB.eval_id]; exact ha'⟩
    subst h0
    rw [zero_smul] at ha'
    have h1 : 𝟙 (𝟙_ C) = 0 :=
      (IsIso.hom_inv_id (RibbonDiagramB.eval θ (loopExpr (𝟙_ C)))).symm.trans
        ((congrArg (· ≫ inv (RibbonDiagramB.eval θ (loopExpr (𝟙_ C)))) ha').trans
          Limits.zero_comp)
    exact one_ne_zero (α := k) (hmod.1.1.unit_end.1 (by rw [map_one, map_zero]; exact h1))
  intro A e
  let _ : ExactPairing A (𝟙_ C) := exactPairingCongrLeft e
  let u : Aᘁ ≅ 𝟙_ C := rightDualIso HasRightDual.exact inferInstance
  obtain ⟨hε, hη⟩ := ExactPairing.isIso_of_tensorIso (X := A) (Y' := Aᘁ)
    (tensorIso e u ≪≫ λ_ _) (tensorIso u e ≪≫ λ_ _)
  simp only [loopExpr, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_cup,
    RibbonDiagramB.eval_crossing, RibbonDiagramB.eval_cap, RibbonDiagramB.eval_id,
    RibbonDiagramB.obj_tensor, RibbonDiagramB.obj_of_true, RibbonDiagramB.obj_of_false]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' hη inferInstance)
    (IsIso.comp_isIso' inferInstance hε)

end SkeinStructure.GraphBasis

end

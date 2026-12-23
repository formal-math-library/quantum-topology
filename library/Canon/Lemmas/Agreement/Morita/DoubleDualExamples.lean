/-
The double dual of the representations of a finite group and an internal Hom in a dual category.
-/
import Canon.Lemmas.Agreement.Morita.DoubleDualEquivalence
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FiberDual
import Canon.Lemmas.TensorCat.GroupTheoretical.LagrangianRecognition
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.TensorCat.InternalHom
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The double dual in examples

* `RefAgreement.isTensorEquivalent_doubleDualCat_self`: a fusion category is tensor equivalent to
  its double dual with respect to itself.
* `RefAgreement.isFusion_doubleDualCat`: for a fusion category and an indecomposable semisimple
  module category the double dual is a fusion category.
* `RefAgreement.isEquivalence_canonicalFunctor_fdRep`: for the representations of a finite group
  acting on vector spaces through the fibre functor the canonical functor is an equivalence.
* `RefAgreement.isPointed_doubleDualCat_fdRep_iff`: that double dual is pointed exactly when the
  representations are, while the dual category is always pointed
  (`RefAgreement.isPointed_moduleEnd_fdRep`).
* `RefAgreement.exists_internalHom_evaluation_regular`: EGNO Example 7.12.8 for the trivial
  algebra: for the evaluation action on `C`, the internal Hom from `W` to `N` is right
  multiplication by `Y ⊗ N`, with `Y` paired with `W`.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open MonoidalOpposite groupCohomology

namespace RefAgreement

section General

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  [TensorCat.IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The canonical functor makes the double dual tensor equivalent to the fusion category. -/
theorem isTensorEquivalent_doubleDualCat (hM : IsIndecomposableModuleCategory C M) :
    IsTensorEquivalent k C (doubleDualCat k C M) :=
  let h := isTensorFunctor_and_isEquivalence_canonicalFunctor k C M hM
  ⟨(canonicalFunctor k C M).1, inferInstance, h.1, h.2⟩

/-- For a fusion category and an indecomposable semisimple module category the double dual is a
fusion category. -/
theorem isFusion_doubleDualCat (hM : IsIndecomposableModuleCategory C M) :
    IsFusion k (doubleDualCat k C M) :=
  (isTensorEquivalent_doubleDualCat k C M hM).isFusion

/-- A fusion category acting on itself is tensor equivalent to its double dual. -/
theorem isTensorEquivalent_doubleDualCat_self :
    IsTensorEquivalent k C (doubleDualCat k C C) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : ∀ Z : C, PreservesFiniteColimits (tensorRight Z) :=
    fun Z => TensorCat.preservesFiniteColimits_tensorRight Z
  have := isExactModuleCategory_self k C
  have : IsFusion k (ModuleEnd k C C)ᴹᵒᵖ := (isTensorEquivalent_mop_moduleEnd_self C).isFusion
  exact isTensorEquivalent_doubleDualCat k C C
    (GroupTheoretical.isIndecomposableModuleCategory_of_isFusion
      (GroupTheoretical.isFusion_moduleEnd_of_mop (k := k) (C := C) (M := C)))

end General

section Fibre

attribute [local instance] fiberAction actionLinear_fiber

variable (G : Type) [Group G] [Finite G]

/-- Vector spaces form an indecomposable module category over the representations of a finite
group acting through the fibre functor. -/
theorem isIndecomposable_fdRep :
    IsIndecomposableModuleCategory (FDRep ℂ G) (FGModuleCat.{0} ℂ) := by
  have := fdRep_isFusion (k := ℂ) (G := G)
  have := isExactModuleCategory_fiber ℂ G
  have : TensorCat.IsSemisimple (FGModuleCat.{0} ℂ) := fgModuleCat_isSemisimple
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ G ℂˣ))
  have : IsFusion ℂ (ModuleEnd ℂ (FDRep ℂ G) (FGModuleCat.{0} ℂ))ᴹᵒᵖ :=
    (isTensorEquivalent_vecG_mop_moduleEnd_fdRep ℂ G).isFusion
  exact GroupTheoretical.isIndecomposableModuleCategory_of_isFusion
    (GroupTheoretical.isFusion_moduleEnd_of_mop (k := ℂ) (C := FDRep ℂ G)
      (M := FGModuleCat.{0} ℂ))

/-- For the representations of a finite group acting on vector spaces through the fibre functor
the double dual is tensor equivalent to the representations by the canonical functor. -/
theorem isEquivalence_canonicalFunctor_fdRep :
    haveI := fdRep_isFusion (k := ℂ) (G := G)
    (canonicalFunctor ℂ (FDRep ℂ G) (FGModuleCat.{0} ℂ)).1.IsEquivalence ∧
      IsTensorEquivalent ℂ (FDRep ℂ G) (doubleDualCat ℂ (FDRep ℂ G) (FGModuleCat.{0} ℂ)) := by
  have := fdRep_isFusion (k := ℂ) (G := G)
  have : TensorCat.IsFiniteAbelian ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFiniteAbelian
  have : TensorCat.IsSemisimple (FGModuleCat.{0} ℂ) := fgModuleCat_isSemisimple
  exact ⟨(isTensorFunctor_and_isEquivalence_canonicalFunctor ℂ _ _ (isIndecomposable_fdRep G)).2,
    isTensorEquivalent_doubleDualCat ℂ _ _ (isIndecomposable_fdRep G)⟩

/-- That double dual is pointed exactly when the representations are. -/
theorem isPointed_doubleDualCat_fdRep_iff :
    TensorCat.IsPointed (doubleDualCat ℂ (FDRep ℂ G) (FGModuleCat.{0} ℂ)) ↔
      TensorCat.IsPointed (FDRep ℂ G) :=
  have h := (isEquivalence_canonicalFunctor_fdRep G).2
  ⟨TensorCat.IsPointed.of_isTensorEquivalent h, TensorCat.IsPointed.of_isTensorEquivalent' h⟩

/-- The dual category of the representations of a finite group with respect to the fibre functor
is pointed. -/
theorem isPointed_moduleEnd_fdRep :
    TensorCat.IsPointed (ModuleEnd ℂ (FDRep ℂ G) (FGModuleCat.{0} ℂ)) := by
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ G ℂˣ))
  have h := TensorCat.IsPointed.of_isTensorEquivalent'
    (isTensorEquivalent_vecG_mop_moduleEnd_fdRep ℂ G) (VecG.isPointed ℂ 1)
  intro F hF
  have : Simple (mop F) :=
    simple_obj (mopEquiv (ModuleEnd ℂ (FDRep ℂ G) (FGModuleCat ℂ))).functor F
  obtain ⟨Y, _, hε, hη⟩ := h (mop F) this
  exact IsInvertible.of_tensorIso (X := F) (Y := unmop Y)
    ((unmopEquiv _).functor.mapIso (asIso (ε_ (mop F) Y)))
    ((unmopEquiv _).functor.mapIso (asIso (η_ (mop F) Y)).symm)

end Fibre

section Regular

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- EGNO Example 7.12.8 for the trivial algebra: for the dual category acting on `C` by
evaluation the internal Hom from `W` to `N` is right multiplication by `Y ⊗ N`, where `Y` is
paired with `W` with evaluation `W ⊗ Y ⟶ 𝟙`. -/
theorem exists_internalHom_evaluation_regular (W N Y : C) [ExactPairing Y W] :
    letI := evaluationAction k C C
    ∃ ih : InternalHom (ModuleEnd k C C) W N, ih.obj = rightMul k C (Y ⊗ N) := by
  let _ := evaluationAction k C C
  let ev : W ⊗ (Y ⊗ N) ⟶ N := (tensorLeftHomEquiv (Y ⊗ N) Y W N).symm (𝟙 _)
  let Φ : ∀ F : ModuleEnd k C C, (F ⟶ rightMul k C (Y ⊗ N)) → (F.toFunctor.obj W ⟶ N) :=
    fun F ν => (ModuleEnd.natTrans ν).app W ≫ ev
  have hev : ∀ {A : C} (a : A ⟶ Y ⊗ N), W ◁ a ≫ ev = (tensorLeftHomEquiv A Y W N).symm a :=
    fun a => by simp [ev, tensorLeftHomEquiv]
  have hreg : ∀ A : C, Function.Bijective (Φ (rightMul k C A)) := fun A => by
    have hν : ∀ ν : rightMul k C A ⟶ rightMul k C (Y ⊗ N), Φ _ ν =
        (tensorLeftHomEquiv A Y W N).symm
          ((λ_ A).inv ≫ (ModuleEnd.natTrans ν).app (𝟙_ C) ≫ (λ_ (Y ⊗ N)).hom) := fun ν => by
      rw [← hev]
      exact congrArg (· ≫ ev) (natTrans_app_eq_whiskerLeft k C ν W)
    refine ⟨fun ν ν' e => ModuleEnd.hom_ext fun m => ?_, fun g => ?_⟩
    · rw [hν, hν] at e
      rw [natTrans_app_eq_whiskerLeft k C ν m, natTrans_app_eq_whiskerLeft k C ν' m,
        (tensorLeftHomEquiv A Y W N).symm.injective e]
    · refine ⟨rightMulMap k C (tensorLeftHomEquiv A Y W N g), ?_⟩
      rw [hν]
      refine (congrArg _ ?_).trans ((tensorLeftHomEquiv A Y W N).symm_apply_apply g)
      change (λ_ A).inv ≫ 𝟙_ C ◁ (tensorLeftHomEquiv A Y W N g) ≫ (λ_ (Y ⊗ N)).hom = _
      simp
  have hbij : ∀ F : ModuleEnd k C C, Function.Bijective (Φ F) := fun F => by
    let i := rightMulObjIso k C F
    have hΦ : ∀ ν, Φ F ν = (ModuleEnd.natTrans i.inv).app W ≫ Φ _ (i.hom ≫ ν) := fun ν =>
      (congrArg (fun t => (ModuleEnd.natTrans t).app W ≫ ev) (i.inv_hom_id_assoc ν)).symm.trans
        (Category.assoc _ _ _)
    refine ⟨fun ν ν' e => ?_, fun g => ?_⟩
    · rw [hΦ, hΦ] at e
      have hi : IsIso ((ModuleEnd.natTrans i.inv).app W) :=
        ⟨(ModuleEnd.natTrans i.hom).app W,
          congrArg (fun t => (ModuleEnd.natTrans t).app W) i.inv_hom_id,
          congrArg (fun t => (ModuleEnd.natTrans t).app W) i.hom_inv_id⟩
      exact (cancel_epi i.hom).1 ((hreg _).1 ((cancel_epi _).1 e))
    · obtain ⟨ν, hν⟩ := (hreg _).2 ((ModuleEnd.natTrans i.hom).app W ≫ g)
      refine ⟨i.inv ≫ ν, ?_⟩
      rw [hΦ, i.hom_inv_id_assoc, hν, ← Category.assoc]
      change (ModuleEnd.natTrans (i.inv ≫ i.hom)).app W ≫ g = g
      rw [i.inv_hom_id]
      exact Category.id_comp g
  refine ⟨{ obj := rightMul k C (Y ⊗ N)
            homEquiv := fun F => (Equiv.ofBijective (Φ F) (hbij F)).symm
            homEquiv_naturality := fun {F F'} f g => ?_ }, rfl⟩
  apply (hbij F).1
  obtain ⟨ν, rfl⟩ := (hbij F').2 g
  erw [Equiv.ofBijective_apply_symm_apply (Φ F) (hbij F), Equiv.ofBijective_symm_apply_apply]
  exact (Category.assoc _ _ _).symm

end Regular

end RefAgreement

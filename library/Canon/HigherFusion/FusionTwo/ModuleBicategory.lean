import Canon.HigherFusion.FusionTwo.ModuleTransformation
import Canon.Lemmas.HigherFusion.FusionTwo.Module.Modifications
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationCoherence

/-!
# The 2-category of module 2-functors

Module 2-functors between two fixed module 2-categories, module transformations and module
modifications form a bicategory, whose 2-morphisms compose as modifications do.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.bicategory`: the bicategory of module 2-functors.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

namespace Transformation

/-- The identity modification is a module modification. -/
theorem isModuleModification_id {F G : ModuleTwoFunctor A B} (θ : Transformation F G) :
    IsModuleModification (𝟙 θ.trans) := by
  intro c m
  simp only [Pseudofunctor.StrongTrans.homCategory_id_as_app, Bicategory.whiskerLeft_id,
    Category.id_comp]
  change _ = _ ≫ B.act.map₂ (𝟙 (𝟙 c ×ₘ θ.trans.app m)) ▷ G.χApp c m
  rw [B.act.map₂_id, id_whiskerRight, Category.comp_id]

/-- Module modifications compose. -/
theorem IsModuleModification.comp {F G : ModuleTwoFunctor A B} {θ θ' θ'' : Transformation F G}
    {Γ : θ.trans ⟶ θ'.trans} {Δ : θ'.trans ⟶ θ''.trans} (h : IsModuleModification Γ)
    (h' : IsModuleModification Δ) : IsModuleModification (Γ ≫ Δ) := by
  intro c m
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, whiskerLeft_comp, Category.assoc]
  rw [h' c m, ← Category.assoc, h c m, Category.assoc, ← comp_whiskerRight, ← B.act.map₂_comp]
  simp

end Transformation

open Transformation

/-- Module 2-functors with module transformations as arrows. -/
instance categoryStruct : CategoryStruct (ModuleTwoFunctor A B) where
  Hom := Transformation
  id := Transformation.id
  comp := Transformation.comp

/-- The comparison of a composite of module transformations. -/
theorem comp_comparison {F G H : ModuleTwoFunctor A B} (θ : F ⟶ G) (φ : G ⟶ H) :
    (θ ≫ φ).comparison = θ.compComparison φ := rfl

/-- The transformation underlying a composite of module transformations. -/
theorem comp_trans {F G H : ModuleTwoFunctor A B} (θ : F ⟶ G) (φ : G ⟶ H) :
    (θ ≫ φ).trans = θ.trans ≫ φ.trans := rfl

/-- The transformation underlying an identity module transformation. -/
theorem id_trans (F : ModuleTwoFunctor A B) : (𝟙 F : F ⟶ F).trans = 𝟙 F.toPseudofunctor := rfl

/-- The comparison of an identity module transformation. -/
theorem id_comparison (F : ModuleTwoFunctor A B) : (𝟙 F : F ⟶ F).comparison = idComparison F :=
  rfl

/-- Module transformations with module modifications as arrows. -/
instance homCategory (F G : ModuleTwoFunctor A B) : Category (F ⟶ G) where
  Hom θ θ' := {Γ : θ.trans ⟶ θ'.trans // IsModuleModification Γ}
  id θ := ⟨𝟙 θ.trans, isModuleModification_id θ⟩
  comp Γ Δ := ⟨Γ.1 ≫ Δ.1, Γ.2.comp Δ.2⟩
  id_comp Γ := Subtype.ext (Category.id_comp Γ.1)
  comp_id Γ := Subtype.ext (Category.comp_id Γ.1)
  assoc Γ Δ Θ := Subtype.ext (Category.assoc Γ.1 Δ.1 Θ.1)

/-- An invertible modification that is a module modification is an isomorphism of module
transformations. -/
def isoMk {F G : ModuleTwoFunctor A B} {θ θ' : F ⟶ G} (e : θ.trans ≅ θ'.trans)
    (h : IsModuleModification e.hom) : θ ≅ θ' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, inv_mem e h⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- Whiskering a module modification on the left. -/
def whiskerLeftModification {F G H : ModuleTwoFunctor A B} (θ : F ⟶ G) {φ φ' : G ⟶ H}
    (Γ : φ ⟶ φ') : θ ≫ φ ⟶ θ ≫ φ' :=
  ⟨θ.trans ◁ Γ.1, fun c m => whiskerLeft_mem Γ.2 c m⟩

/-- Whiskering a module modification on the right. -/
def whiskerRightModification {F G H : ModuleTwoFunctor A B} {θ θ' : F ⟶ G}
    (Γ : θ ⟶ θ') (φ : G ⟶ H) : θ ≫ φ ⟶ θ' ≫ φ :=
  ⟨Γ.1 ▷ φ.trans, fun c m => whiskerRight_mem Γ.2 φ c m⟩

/-- The associator of module transformations. -/
def associatorIso {F G H K : ModuleTwoFunctor A B} (θ : F ⟶ G) (φ : G ⟶ H) (ψ : H ⟶ K) :
    (θ ≫ φ) ≫ ψ ≅ θ ≫ φ ≫ ψ :=
  isoMk (α_ θ.trans φ.trans ψ.trans) fun c m => by
    have h := associator_comparison θ φ ψ c m
    simp only [compComparison, pasteNat, ActionData.mergeRight, ActionData.actHomIso,
      Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc] at h
    simp only [comp_trans, Pseudofunctor.StrongTrans.comp_app,
      comp_comparison, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom, compComparison, ActionData.actHomIso,
      Pseudofunctor.StrongTrans.associator_hom_as_app, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom,
      comp_whiskerRight, Category.assoc]
    exact h

/-- The left unitor of module transformations. -/
def leftUnitorIso {F G : ModuleTwoFunctor A B} (θ : F ⟶ G) :
    𝟙 F ≫ θ ≅ θ :=
  isoMk (λ_ θ.trans) fun c m => by
    have h := leftUnitor_comparison θ c m
    simp only [pasteNat, ActionData.mergeRight, ActionData.actHomIso,
      Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc] at h
    simp only [comp_trans, id_trans, Pseudofunctor.StrongTrans.comp_app,
      comp_comparison, id_comparison, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom, compComparison, ActionData.actHomIso,
      Pseudofunctor.StrongTrans.leftUnitor_hom_as_app, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      comp_whiskerRight, Category.assoc]
    exact h

/-- The right unitor of module transformations. -/
def rightUnitorIso {F G : ModuleTwoFunctor A B} (θ : F ⟶ G) :
    θ ≫ 𝟙 G ≅ θ :=
  isoMk (ρ_ θ.trans) fun c m => by
    have h := rightUnitor_comparison θ c m
    simp only [pasteNat, ActionData.mergeRight, ActionData.actHomIso,
      Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc] at h
    simp only [comp_trans, id_trans, Pseudofunctor.StrongTrans.comp_app,
      comp_comparison, id_comparison, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom, compComparison, ActionData.actHomIso,
      Pseudofunctor.StrongTrans.rightUnitor_hom_as_app, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, 
      comp_whiskerRight, Category.assoc]
    exact h

/-- The *2-category of module 2-functors* from `A` to `B`: module 2-functors, module
transformations and module modifications, with the whiskerings, associators and unitors of
modifications.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: 2-categories are bicategories. -/
instance bicategory : Bicategory (ModuleTwoFunctor A B) where
  whiskerLeft θ _ _ Γ := whiskerLeftModification θ Γ
  whiskerRight Γ φ := whiskerRightModification Γ φ
  associator θ φ ψ := associatorIso θ φ ψ
  leftUnitor θ := leftUnitorIso θ
  rightUnitor θ := rightUnitorIso θ
  whiskerLeft_id _ _ := Subtype.ext (Bicategory.whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Subtype.ext (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Subtype.ext (Bicategory.id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Subtype.ext (Bicategory.comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Subtype.ext (Bicategory.id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Subtype.ext (Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id _ := Subtype.ext (Bicategory.whiskerRight_id _)
  whiskerRight_comp _ _ _ := Subtype.ext (Bicategory.whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ := Subtype.ext (Bicategory.whisker_assoc _ _ _)
  whisker_exchange _ _ := Subtype.ext (Bicategory.whisker_exchange _ _)
  pentagon _ _ _ _ := Subtype.ext (Bicategory.pentagon _ _ _ _)
  triangle _ _ := Subtype.ext (Bicategory.triangle _ _)

end HigherFusion.ModuleTwoFunctor

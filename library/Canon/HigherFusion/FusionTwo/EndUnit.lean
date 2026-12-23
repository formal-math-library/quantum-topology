import Canon.HigherFusion.FusionTwo.EndAssociator
import Canon.HigherFusion.FusionTwo.ModuleUnitor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.UnitorNatural

/-!
# The unit of `End_C(M)`

The identity module 2-functor is a unit for composition, up to the equivalences with identity
components.

## Main definitions

* `HigherFusion.LinearModuleEnd.unit`: the identity as an object of `End_C(M)`.
* `HigherFusion.LinearModuleEnd.tensorUnit`: the unit with its unitors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

namespace ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}

/-- The naturality of the transformations `(1)F → F` in `F` is a module modification. -/
theorem leftUnitNat_mem (θ : F ⟶ G) :
    Transformation.IsModuleModification
      (θ := (preTransformation (ModuleTwoFunctor.id A) θ ≫
        (leftUnitTransformation G : (ModuleTwoFunctor.id A).comp G ⟶ G) :
        (ModuleTwoFunctor.id A).comp F ⟶ G))
      (θ' := ((leftUnitTransformation F : (ModuleTwoFunctor.id A).comp F ⟶ F) ≫ θ :
        (ModuleTwoFunctor.id A).comp F ⟶ G))
      (leftUnitTransNatural θ.trans).hom := fun c m => by
  rw [comp_comparison_hom, comp_comparison_hom]
  exact ChangeComparison.core_natural (preComparison (ModuleTwoFunctor.id A) θ c m)
    (θ.comparison c m) (leftUnitχIso F c m) (leftUnitχIso G c m)
    (B.actIdIso c _) (B.actIdIso c _) _ _ (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)) _ _
    (B.toActionData.mergeRight_id_left c _) (B.toActionData.mergeRight_id_right c _)
    (B.toActionData.map₂_comp_inv_actHomIso c (ρ_ _).hom (λ_ _))
    (preComparison_id θ c m)

/-- The naturality of the transformations `F(1) → F` in `F` is a module modification. -/
theorem rightUnitNat_mem (θ : F ⟶ G) :
    Transformation.IsModuleModification
      (θ := (postTransformation θ (ModuleTwoFunctor.id B) ≫
        (rightUnitTransformation G : G.comp (ModuleTwoFunctor.id B) ⟶ G) :
        F.comp (ModuleTwoFunctor.id B) ⟶ G))
      (θ' := ((rightUnitTransformation F : F.comp (ModuleTwoFunctor.id B) ⟶ F) ≫ θ :
        F.comp (ModuleTwoFunctor.id B) ⟶ G))
      (rightUnitTransNatural θ.trans).hom := fun c m => by
  rw [comp_comparison_hom, comp_comparison_hom]
  exact ChangeComparison.core_natural (postComparison θ (ModuleTwoFunctor.id B) c m)
    (θ.comparison c m) (rightUnitχIso F c m) (rightUnitχIso G c m)
    (B.actIdIso c _) (B.actIdIso c _) _ _ (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)) _ _
    (B.toActionData.mergeRight_id_left c _) (B.toActionData.mergeRight_id_right c _)
    (B.toActionData.map₂_comp_inv_actHomIso c (ρ_ _).hom (λ_ _))
    (postComparison_id θ c m)

/-- The transformations `(1)F → F` against a horizontal composite with an identity. -/
def leftUnitHcompIso (θ : F ⟶ G) :
    hcompTransformation (𝟙 (ModuleTwoFunctor.id A)) θ ≫
        (leftUnitTransformation G : (ModuleTwoFunctor.id A).comp G ⟶ G) ≅
      (leftUnitTransformation F : (ModuleTwoFunctor.id A).comp F ⟶ F) ≫ θ :=
  whiskerRightIso (whiskerRightIso (postWhiskerIdIso (ModuleTwoFunctor.id A) F) _ ≪≫ λ_ _) _ ≪≫
    isoMk (leftUnitTransNatural θ.trans) (leftUnitNat_mem θ)

/-- The transformations `F(1) → F` against a horizontal composite with an identity. -/
def rightUnitHcompIso (θ : F ⟶ G) :
    hcompTransformation θ (𝟙 (ModuleTwoFunctor.id B)) ≫
        (rightUnitTransformation G : G.comp (ModuleTwoFunctor.id B) ⟶ G) ≅
      (rightUnitTransformation F : F.comp (ModuleTwoFunctor.id B) ⟶ F) ≫ θ :=
  whiskerRightIso (whiskerLeftIso _ (preWhiskerIdIso G (ModuleTwoFunctor.id B)) ≪≫ ρ_ _) _ ≪≫
    isoMk (rightUnitTransNatural θ.trans) (rightUnitNat_mem θ)

/-- The identity is the composite of `(1)F → F` and its opposite. -/
def leftUnitUnitIso (F : ModuleTwoFunctor A B) :
    𝟙 ((ModuleTwoFunctor.id A).comp F) ≅
      (leftUnitTransformation F : (ModuleTwoFunctor.id A).comp F ⟶ F) ≫
      leftUnitTransformationInv F :=
  isoMk (leftUnitTransUnit F.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom, id_comparison]
    exact ChangeComparison.core_cancel (leftUnitχIso F c m) (B.actIdIso c _) _
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
      (B.toActionData.mergeRight_id_left c _)
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id

/-- The identity is the composite of `F → (1)F` and its opposite. -/
def leftUnitCounitIso (F : ModuleTwoFunctor A B) :
    𝟙 (F) ≅ (leftUnitTransformationInv F : F ⟶ (ModuleTwoFunctor.id A).comp F) ≫
      leftUnitTransformation F :=
  isoMk (leftUnitTransCounit F.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom, id_comparison]
    exact ChangeComparison.core_cancel (leftUnitχIso F c m).symm (B.actIdIso c _) _
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
      (B.toActionData.mergeRight_id_left c _)
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id

/-- The identity is the composite of `F(1) → F` and its opposite. -/
def rightUnitUnitIso (F : ModuleTwoFunctor A B) :
    𝟙 (F.comp (ModuleTwoFunctor.id B)) ≅
      (rightUnitTransformation F : F.comp (ModuleTwoFunctor.id B) ⟶ F) ≫
      rightUnitTransformationInv F :=
  isoMk (rightUnitTransUnit F.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom, id_comparison]
    exact ChangeComparison.core_cancel (rightUnitχIso F c m) (B.actIdIso c _) _
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
      (B.toActionData.mergeRight_id_left c _)
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id

/-- The identity is the composite of `F → F(1)` and its opposite. -/
def rightUnitCounitIso (F : ModuleTwoFunctor A B) :
    𝟙 (F) ≅ (rightUnitTransformationInv F : F ⟶ F.comp (ModuleTwoFunctor.id B)) ≫
      rightUnitTransformation F :=
  isoMk (rightUnitTransCounit F.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom, id_comparison]
    exact ChangeComparison.core_cancel (rightUnitχIso F c m).symm (B.actIdIso c _) _
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
      (B.toActionData.mergeRight_id_left c _)
      (B.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id

end ModuleTwoFunctor

namespace LinearModuleEnd

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The identity module 2-functor as an object of `End_C(M)`. -/
def unit : LinearModuleEnd k A := ⟨ModuleTwoFunctor.id A, isLinear_id k⟩

/-- The unit constraint of tensoring with the unit on the left is that of the tensor product. -/
theorem mapId_sectR_tensor (X : LinearModuleEnd k A) :
    (((Bicategory.Prod.sectR (unit k A) (LinearModuleEnd k A)).toPseudofunctor.comp
        (tensor k A)).mapId X).hom =
      ((tensor k A).mapId (unit k A, X)).hom := by
  change (tensor k A).map₂ (𝟙 (𝟙 (unit k A, X))) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The left unitor transformation. -/
def leftUnitorHom :
    (Bicategory.Prod.sectR (unit k A) (LinearModuleEnd k A)).toPseudofunctor.comp
        (tensor k A) ⟶
      Pseudofunctor.id (LinearModuleEnd k A) where
  app X := InducedBicategory.mkHom (leftUnitTransformation X.1)
  naturality f := InducedBicategory.isoMk (leftUnitHcompIso f.hom)
  naturality_naturality η := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m =>
      leftUnit_natural_component _ (η.hom.1.as.app m)))
  naturality_id X := by
    rw [mapId_sectR_tensor]
    exact InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => leftUnit_id_component (a := m) X.1.toPseudofunctor))
  naturality_comp {X Y Z} f g := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m =>
      leftUnit_comp_component (a := m) X.1.toPseudofunctor f.hom.trans g.hom.trans))

/-- The unit constraint of tensoring with the unit on the right is that of the tensor product. -/
theorem mapId_sectL_tensor (X : LinearModuleEnd k A) :
    (((Bicategory.Prod.sectL (LinearModuleEnd k A) (unit k A)).toPseudofunctor.comp
        (tensor k A)).mapId X).hom =
      ((tensor k A).mapId (X, unit k A)).hom := by
  change (tensor k A).map₂ (𝟙 (𝟙 (X, unit k A))) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The right unitor transformation. -/
def rightUnitorHom :
    (Bicategory.Prod.sectL (LinearModuleEnd k A) (unit k A)).toPseudofunctor.comp
        (tensor k A) ⟶
      Pseudofunctor.id (LinearModuleEnd k A) where
  app X := InducedBicategory.mkHom (rightUnitTransformation X.1)
  naturality f := InducedBicategory.isoMk (rightUnitHcompIso f.hom)
  naturality_naturality η := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m =>
      rightUnit_natural_component (η.hom.1.as.app m)))
  naturality_id X := by
    rw [mapId_sectL_tensor]
    exact InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => rightUnit_id_component (X.1.obj m)))
  naturality_comp f g := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m =>
      rightUnit_comp_component (f.hom.trans.app m) (g.hom.trans.app m)))

/-- The left unitor transformation is an equivalence. -/
theorem leftUnitorHom_isEquivalence : Bicategory.IsEquivalence (leftUnitorHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X =>
    ⟨InducedBicategory.mkHom (leftUnitTransformationInv X.1),
      ⟨InducedBicategory.isoMk (leftUnitUnitIso X.1)⟩,
      ⟨InducedBicategory.isoMk (leftUnitCounitIso X.1).symm⟩⟩

/-- The right unitor transformation is an equivalence. -/
theorem rightUnitorHom_isEquivalence : Bicategory.IsEquivalence (rightUnitorHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X =>
    ⟨InducedBicategory.mkHom (rightUnitTransformationInv X.1),
      ⟨InducedBicategory.isoMk (rightUnitUnitIso X.1)⟩,
      ⟨InducedBicategory.isoMk (rightUnitCounitIso X.1).symm⟩⟩

/-- The identity module 2-functor as a unit for composition: adjoint equivalences from `(1)F` and
from `F(1)` to `F`, pseudonatural in `F`, whose component transformations have identity components.

Convention: composition is diagrammatic; the inverse of each unitor is any inverse equivalence, unique up to isomorphism.
Original citation: Gurski, Coherence in three-dimensional category theory.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definitions 11.6.1, 11.6.4, 11.6.10
and Proposition 11.6.9 (identities for composition)
-/
noncomputable def tensorUnit : TensorUnit (tensorAssociator k A) where
  unit := unit k A
  leftUnitor := Bicategory.Equivalence.mkOfAdjointifyCounit
    (leftUnitorHom_isEquivalence k A).choose_spec.1.some
    (leftUnitorHom_isEquivalence k A).choose_spec.2.some
  rightUnitor := Bicategory.Equivalence.mkOfAdjointifyCounit
    (rightUnitorHom_isEquivalence k A).choose_spec.1.some
    (rightUnitorHom_isEquivalence k A).choose_spec.2.some

end LinearModuleEnd

end HigherFusion

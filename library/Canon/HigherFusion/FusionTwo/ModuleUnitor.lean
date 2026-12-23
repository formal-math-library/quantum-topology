import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Unitor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeComparison
import Canon.Lemmas.HigherFusion.FusionTwo.Module.UnitorOmega

/-!
# Units of the composition of module 2-functors

The composites of a module 2-functor with identities are joined to it, in either direction, by
module transformations with identity components.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.leftUnitTransformation`,
  `HigherFusion.ModuleTwoFunctor.rightUnitTransformation` and their inverses.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

/-- The module transformation `(1)F → F` with identity components. -/
def leftUnitTransformation : Transformation ((ModuleTwoFunctor.id A).comp F) F where
  trans := leftUnitTrans F.toPseudofunctor
  comparison c m := whiskerRightIso (leftUnitχIso F c m) (𝟙 _) ≪≫
    (Transformation.id F).comparison c m
  comparison_naturality f x :=
    ((compχNat_id_left F f x).whiskerRight (idNat (F.map (A.actHom f x)))).comp
      (idComparison_naturality F f x)
  assoc_axiom a b m := by
    erw [B.toActionData.mergeSquare_whiskerRight a (leftUnitχIso F b m) (idComparison F b m)]
    exact ChangeComparison.core_assoc _ _ _ _ _ _ _ _ _ _ (compω_id_left F a b m)
      (idComparison_assoc_axiom F a b m)
  unit_axiom m := (ChangeComparison.core_unit _ _ _ _ _ (compγ_id_left F m)).trans
    (idComparison_unit_axiom F m)

/-- The module transformation `F → (1)F` with identity components. -/
def leftUnitTransformationInv : Transformation F ((ModuleTwoFunctor.id A).comp F) where
  trans := leftUnitTransInv F.toPseudofunctor
  comparison c m := whiskerRightIso (leftUnitχIso F c m).symm (𝟙 _) ≪≫
    idComparison ((ModuleTwoFunctor.id A).comp F) c m
  comparison_naturality f x :=
    ((SquareComm.inv _ _ (compχNat_id_left F f x)).whiskerRight
      (idNat (((ModuleTwoFunctor.id A).comp F).map (A.actHom f x)))).comp
      (idComparison_naturality ((ModuleTwoFunctor.id A).comp F) f x)
  assoc_axiom a b m := by
    erw [B.toActionData.mergeSquare_whiskerRight a (leftUnitχIso F b m).symm
      (idComparison ((ModuleTwoFunctor.id A).comp F) b m)]
    exact ChangeComparison.core_assoc _ _ _ _ _ _ _ _ _ _
      (ChangeComparison.core_symm _ _ _ (B.actHomIso (Iso.refl (𝟙 a)) (leftUnitχIso F b m)) _
        (compω_id_left F a b m))
      (idComparison_assoc_axiom ((ModuleTwoFunctor.id A).comp F) a b m)
  unit_axiom m := (ChangeComparison.core_unit _ _ _ _ _
      ((Iso.eq_comp_inv (whiskerRightIso (leftUnitχIso F _ m) _)).2 (compγ_id_left F m)).symm).trans
    (idComparison_unit_axiom ((ModuleTwoFunctor.id A).comp F) m)

/-- The module transformation `F(1) → F` with identity components. -/
def rightUnitTransformation : Transformation (F.comp (ModuleTwoFunctor.id B)) F where
  trans := rightUnitTrans F.toPseudofunctor
  comparison c m := whiskerRightIso (rightUnitχIso F c m) (𝟙 _) ≪≫
    (Transformation.id F).comparison c m
  comparison_naturality f x :=
    ((compχNat_id_right F f x).whiskerRight (idNat (F.map (A.actHom f x)))).comp
      (idComparison_naturality F f x)
  assoc_axiom a b m := by
    erw [B.toActionData.mergeSquare_whiskerRight a (rightUnitχIso F b m) (idComparison F b m)]
    exact ChangeComparison.core_assoc _ _ _ _ _ _ _ _ _ _ (compω_id_right F a b m)
      (idComparison_assoc_axiom F a b m)
  unit_axiom m := (ChangeComparison.core_unit _ _ _ _ _ (compγ_id_right F m)).trans
    (idComparison_unit_axiom F m)

/-- The module transformation `F → F(1)` with identity components. -/
def rightUnitTransformationInv : Transformation F (F.comp (ModuleTwoFunctor.id B)) where
  trans := rightUnitTransInv F.toPseudofunctor
  comparison c m := whiskerRightIso (rightUnitχIso F c m).symm (𝟙 _) ≪≫
    idComparison (F.comp (ModuleTwoFunctor.id B)) c m
  comparison_naturality f x :=
    ((SquareComm.inv _ _ (compχNat_id_right F f x)).whiskerRight
      (idNat ((F.comp (ModuleTwoFunctor.id B)).map (A.actHom f x)))).comp
      (idComparison_naturality (F.comp (ModuleTwoFunctor.id B)) f x)
  assoc_axiom a b m := by
    erw [B.toActionData.mergeSquare_whiskerRight a (rightUnitχIso F b m).symm
      (idComparison (F.comp (ModuleTwoFunctor.id B)) b m)]
    exact ChangeComparison.core_assoc _ _ _ _ _ _ _ _ _ _
      (ChangeComparison.core_symm _ _ _ (B.actHomIso (Iso.refl (𝟙 a)) (rightUnitχIso F b m)) _
        (compω_id_right F a b m))
      (idComparison_assoc_axiom (F.comp (ModuleTwoFunctor.id B)) a b m)
  unit_axiom m := (ChangeComparison.core_unit _ _ _ _ _
      ((Iso.eq_comp_inv (whiskerRightIso (rightUnitχIso F _ m) _)).2
        (compγ_id_right F m)).symm).trans
    (idComparison_unit_axiom (F.comp (ModuleTwoFunctor.id B)) m)

end HigherFusion.ModuleTwoFunctor

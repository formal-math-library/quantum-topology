import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Associator
import Canon.Lemmas.HigherFusion.FusionTwo.Module.AssociatorComparison

/-!
# Associativity of the composition of module 2-functors

The two bracketings of a composite of three module 2-functors are joined, in either direction, by
a module transformation with identity components.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.assocTransformation`,
  `HigherFusion.ModuleTwoFunctor.assocTransformationInv`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}
  (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D) (G : ModuleTwoFunctor D R)

/-- The module transformation `(EF)G → E(FG)` with identity components. -/
def assocTransformation : Transformation ((E.comp F).comp G) (E.comp (F.comp G)) where
  trans := assocTrans E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor
  comparison c m := whiskerRightIso (assocχIso E F G c m) (𝟙 _) ≪≫
    (Transformation.id (E.comp (F.comp G))).comparison c m
  comparison_naturality f x :=
    ((compχNat_bracketing E F G f x).whiskerRight
      (idNat ((E.comp (F.comp G)).map (A.actHom f x)))).comp
      (idComparison_naturality (E.comp (F.comp G)) f x)
  assoc_axiom a b m := by
    erw [R.toActionData.mergeSquare_whiskerRight a (assocχIso E F G b m)
      (idComparison (E.comp (F.comp G)) b m)]
    exact ChangeComparison.core_assoc _ _ _ _ _ _ _ _ _ _ (compω_bracketing' E F G a b m)
      (idComparison_assoc_axiom (E.comp (F.comp G)) a b m)
  unit_axiom m := (ChangeComparison.core_unit _ _ _ _ _ (compγ_bracketing E F G m)).trans
    (idComparison_unit_axiom (E.comp (F.comp G)) m)

/-- The module transformation `E(FG) → (EF)G` with identity components. -/
def assocTransformationInv : Transformation (E.comp (F.comp G)) ((E.comp F).comp G) where
  trans := assocTransInv E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor
  comparison c m := whiskerRightIso (assocχIso E F G c m).symm (𝟙 _) ≪≫
    idComparison ((E.comp F).comp G) c m
  comparison_naturality f x :=
    ((SquareComm.inv _ _ (compχNat_bracketing E F G f x)).whiskerRight
      (idNat (((E.comp F).comp G).map (A.actHom f x)))).comp
      (idComparison_naturality ((E.comp F).comp G) f x)
  assoc_axiom a b m := by
    erw [R.toActionData.mergeSquare_whiskerRight a (assocχIso E F G b m).symm
      (idComparison ((E.comp F).comp G) b m)]
    exact ChangeComparison.core_assoc _ _ _ _ _ _ _ _ _ _
      (ChangeComparison.core_symm _ _ _ (R.actHomIso (Iso.refl (𝟙 a)) (assocχIso E F G b m)) _
        (compω_bracketing' E F G a b m))
      (idComparison_assoc_axiom ((E.comp F).comp G) a b m)
  unit_axiom m := (ChangeComparison.core_unit _ _ _ _ _
      ((Iso.eq_comp_inv (whiskerRightIso (assocχIso E F G _ m) _)).2
        (compγ_bracketing E F G m)).symm).trans
    (idComparison_unit_axiom ((E.comp F).comp G) m)

end HigherFusion.ModuleTwoFunctor

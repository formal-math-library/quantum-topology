/-
The slides of one torus, as squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.RightModule
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Row

/-!
# The slides of a torus as compatible squares

The multiplication carries the action of `A` on `A ⊗ A` by the first factor to its action on
itself by the associator.  The slide of a torus to the first input compares this square with
itself pulled along the torus, by the map of right modules which it is.

## Main definitions

* `BordismPresentation.JoinSwap.mulCarries`: the multiplication carrying the first-factor action.

## Main results

* `BordismPresentation.JoinSwap.exists_pull_iotaL`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData
open BordismPresentation.MappingClass BordismPresentation.Planar BordismPresentation.ScalarSlide

noncomputable section

namespace BordismPresentation.JoinSwap

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u}}

/-- The multiplication carries the action of `A` on `A ⊗ A` by the first factor to itself. -/
abbrev mulCarries (D : ModularObjectData N) :
    Push.Forest.Carries (pairAction D) D.mul D.mul :=
  Pseudomonoid.assocInv D.mul D.assoc ≪≫ (α_ _ _ _).symm

variable {D : ModularObjectData N} (h : D.IsRibbon)

/-- **Sliding a torus to the first input compares with the associator pulled along it.** -/
theorem exists_pull_iotaL :
    ∃ z, IsCompatible (pull (torus D) (mulCarries D))
      (BicatSquare.paste (mulCarries D) (u' := tensorHom (torus D) (𝟙 D.obj)) (v' := torus D)
        (h := D.mul) (iotaL h)) z (iotaL h).symm := by
  refine ⟨rightModuleCell N.monoidal.toTensorAssociator D.mul (iotaL h) ≪≫ (α_ _ _ _).symm, ?_⟩
  let X := N.monoidal.tensorHom (torus D) (𝟙 (N.monoidal.tensorObj D.obj D.obj))
  let A := Pseudomonoid.assocInv D.mul D.assoc
  let I := N.monoidal.tensorInterchange (torus D) D.mul
  show N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ (iotaL h).inv ≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (A ≪≫ (α_ _ _ _).symm) (torus D) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (iotaL h) ≪≫ (α_ _ _ _).symm).hom =
    ((α_ _ _ _).symm ≪≫ whiskerRightIso I.symm D.mul ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso X (A ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).hom ≫
      ((rightModuleCell N.monoidal.toTensorAssociator D.mul (iotaL h)).hom ≫
        (α_ _ _ _).inv) ▷ D.mul
  rw [comp_whiskerRight, rightModuleCell_iotaL h]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ I.inv ▷ D.mul ⊗≫ X ◁ (A.hom ≫ A.inv) ⊗≫ I.hom ▷ D.mul ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ (iotaL h).inv ⊗≫ A.hom ▷ torus D ⊗≫
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁
          (iotaL h).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (I.inv ≫ I.hom) ▷ D.mul ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ (iotaL h).inv ⊗≫ A.hom ▷ torus D ⊗≫
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁
          (iotaL h).hom ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end BordismPresentation.JoinSwap

/-
Lifted actions pass the right unitor and 1-cells on the other factor.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation

/-!
# Actions past a factor

A 1-cell commutes with two actions of one object by a cell between the two ways round.  An action
on `X` acts on `X ⊗ Y` by its lift; a 1-cell on the other factor and the right unitor commute
with lifted actions.

## Main definitions

* `Push.Equivariant`: cells showing that a 1-cell commutes with two actions;
  `Push.Equivariant.comp`, `Push.Equivariant.inverse`: composites and inverses.
* `Push.liftAct`: an action lifted to a product.
* `Push.tensorPast`, `Push.rightUnitorPast`: the structure 1-cells commute.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Push

section

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {X : B}

/-- A cell showing that `F : X ⟶ Y` commutes with an action on `X` and one on `Y` of the same
object. -/
abbrev Equivariant {P Y : B} (p : S.tensorObj P X ⟶ X) (q : S.tensorObj P Y ⟶ Y)
    (F : X ⟶ Y) : Type w :=
  S.tensorHom (𝟙 P) F ≫ q ≅ p ≫ F

/-- Composites of equivariant 1-cells are equivariant. -/
def Equivariant.comp {P Y Z : B} {p : S.tensorObj P X ⟶ X} {q : S.tensorObj P Y ⟶ Y}
    {r : S.tensorObj P Z ⟶ Z} {F : X ⟶ Y} {G : Y ⟶ Z} (e : Equivariant p q F)
    (e' : Equivariant q r G) : Equivariant p r (F ≫ G) :=
  whiskerRightIso (S.tensorCompLeft P F G) r ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ e' ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso e G ≪≫ α_ _ _ _

end

variable {N : SymMonBicat.{w, v, u}}

/-- An action on `X`, lifted to `X ⊗ Y` on the first factor. -/
abbrev liftAct {P X : N.carrier} (p : N.monoidal.tensorObj P X ⟶ X) (Y : N.carrier) :
    N.monoidal.tensorObj P (N.monoidal.tensorObj X Y) ⟶ N.monoidal.tensorObj X Y :=
  N.monoidal.assocInvApp P X Y ≫ N.monoidal.tensorHom p (𝟙 Y)

variable {P X Y Z : N.carrier} {p : N.monoidal.tensorObj P X ⟶ X}
  {q : N.monoidal.tensorObj P Y ⟶ Y}

/-- An inverse of an equivariant equivalence is equivariant. -/
def Equivariant.inverse {F : X ⟶ Y} {G : Y ⟶ X} (η : 𝟙 X ≅ F ≫ G) (ε : G ≫ F ≅ 𝟙 Y)
    (e : Equivariant p q F) : Equivariant q p G :=
  whiskerLeftIso _ ((ρ_ p).symm ≪≫ whiskerLeftIso p η ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso e.symm G ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((N.monoidal.tensorCompLeft P G F).symm ≪≫
      N.monoidal.tensorHomIso (Iso.refl _) ε ≪≫ N.monoidal.tensorIdIso P Y) _ ≪≫ λ_ _

/-- A 1-cell on the other factor commutes with a lifted action. -/
def tensorPast (p : N.monoidal.tensorObj P X ⟶ X) (g : Y ⟶ Z) :
    Equivariant (liftAct p Y) (liftAct p Z) (N.monoidal.tensorHom (𝟙 X) g) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (N.monoidal.assocInvNat (𝟙 P) (𝟙 X) g ≪≫
      whiskerLeftIso _ (N.monoidal.tensorHomIso (N.monoidal.tensorIdIso P X) (Iso.refl g))) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (N.monoidal.tensorInterchange p g).symm ≪≫ (α_ _ _ _).symm

/-- The right unitor commutes with an action and its lift to a product with the unit object. -/
def rightUnitorPast (p : N.monoidal.tensorObj P X ⟶ X) :
    Equivariant (liftAct p N.monoidal.tensorUnit.unit) p (N.monoidal.tensorUnit.rApp X) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (N.monoidal.assocCounitIso P X N.monoidal.tensorUnit.unit).symm _ ≪⊗≫
    whiskerLeftIso (N.monoidal.assocInvApp P X N.monoidal.tensorUnit.unit)
      (whiskerRightIso (N.monoidal.twoUnitors.rightApp P X) p ≪≫
        (N.monoidal.tensorUnit.rNat p).symm) ≪⊗≫ Iso.refl _

end BordismPresentation.Push

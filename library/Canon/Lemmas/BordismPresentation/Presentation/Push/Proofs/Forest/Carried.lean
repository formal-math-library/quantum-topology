/-
Maps carrying one action to another, and the exchange of a strand with an action.
-/
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Exchange

/-!
# Carried actions

For an object `a` a 1-morphism `F : X ⟶ Y` carries `p : a ⊗ X ⟶ X` to `p' : a ⊗ Y ⟶ Y` by a square
`(1 ⊗ F) ≫ p' ≅ p ≫ F`.  An action on `X` shifts to `a ⊗ X` by exchanging the acting factor with
the new one.  Shifting is functorial on these squares, the exchange of two new factors carries
doubly shifted actions to themselves, and a square between two actions is flipped by the
cancellation of two exchanges.

## Main definitions

* `Push.Forest.Carries`, `Push.Forest.Carries.comp`, `Push.Forest.Carries.id`.
* `Push.Forest.shift`, `Push.Forest.Carries.shift`, `Push.Forest.swapCarries`.
* `Push.Forest.Carries.flip`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {a X Y Z : M}

/-- `F` carries the action `p` to the action `p'`. -/
abbrev Carries (p : tensorObj a X ⟶ X) (p' : tensorObj a Y ⟶ Y) (F : X ⟶ Y) :=
  BicatSquare p p' (tensorHom (𝟙 a) F) F

variable {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {p'' : tensorObj a Z ⟶ Z}
  {F : X ⟶ Y} {G : Y ⟶ Z}

/-- Carrying composes. -/
abbrev Carries.comp (e : Carries p p' F) (e' : Carries p' p'' G) : Carries p p'' (F ≫ G) :=
  BicatSquare.changeSides (compTensorLeft a F G) (Iso.refl _) (BicatSquare.comp e e')

/-- The identity carries an action to itself. -/
abbrev Carries.id (p : tensorObj a X ⟶ X) : Carries p p (𝟙 X) :=
  BicatSquare.changeSides (tensorId a X).symm (Iso.refl _) (BicatSquare.idSides p)

/-- An action shifted past a new factor. -/
abbrev shift (p : tensorObj a X ⟶ X) : tensorObj a (tensorObj a X) ⟶ tensorObj a X :=
  swapHead a a X ≫ tensorHom (𝟙 a) p

/-- What carries an action carries, behind a new factor, the shifted action. -/
abbrev Carries.shift (e : Carries p p' F) :
    Carries (Forest.shift p) (Forest.shift p') (tensorHom (𝟙 a) F) :=
  BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) F)
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e)

/-- A doubly shifted action as a word of exchanges and the action. -/
def shiftTwice (p : tensorObj a X ⟶ X) :
    (swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 a) p) ≅
      Forest.shift (Forest.shift p) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _)

/-- The exchange of two factors commutes with the exchange of a third with both. -/
def swapPast (a X : M) :
    BicatSquare (swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X))
      (swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X))
      (tensorHom (𝟙 a) (swapHead a a X)) (swapHead a a (tensorObj a X)) :=
  (swapHeadBraid a a a X).symm ≪≫ (α_ _ _ _).symm

/-- The exchange of two factors carries a doubly shifted action to itself. -/
def swapCarries (p : tensorObj a X ⟶ X) :
    Carries (Forest.shift (Forest.shift p)) (Forest.shift (Forest.shift p)) (swapHead a a X) :=
  BicatSquare.changeEnds (shiftTwice p) (shiftTwice p)
    (BicatSquare.paste (swapPast a X)
      (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
          (swapHead a a (tensorObj a X)) (swapHead a a X)))

variable {q : tensorObj a X ⟶ X}

/-- When `q` carries the shift of `p` to `p`, then `p` carries that of `q` to `q`. -/
def Carries.flip (e : Carries (Forest.shift p) p q) : Carries (Forest.shift q) q p :=
  (λ_ _).symm ≪≫ whiskerRightIso (swapHeadInvolution a a X).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ e.symm) ≪≫ (α_ _ _ _).symm

end BordismPresentation.Push.Forest

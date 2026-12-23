/-
Cells between composites of pants, cups, caps and pairs at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic

/-!
# Caps, cups and pairs at the head followed by each other

A cap followed by a cup is a 1-cell on the first factor, a cup followed by a cap one on the unit,
and a pair followed by pants is a cup.  The caps of the two newest slots can be removed in either
order, or padded by a cap and a cup before pants.

## Main definitions

* `Push.Forest.capCup`, `Push.Forest.cupCap`, `Push.Forest.coevPants`.
* `Push.Forest.transposeDrop`, `Push.Forest.joinPadded`, `Push.Forest.loopPadded`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (i : unit ⟶ a) (e : a ⟶ unit)

/-- A cap followed by a cup at the head is their composite on the first factor. -/
def capCup (c : M) : capHead e c ≫ cupHead i c ≅ tensorHom (e ≫ i) (𝟙 c) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
    whiskerRightIso (leftUnitor c).unit.symm _ ≪≫ λ_ _) ≪≫ compTensorRight e i c

/-- A cup followed by a cap at the head is their composite on the unit. -/
def cupCap (c : M) :
    cupHead i c ≫ capHead e c ≅
      (leftUnitor c).inv ≫ tensorHom (i ≫ e) (𝟙 c) ≫ (leftUnitor c).hom :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorRight i e c) _)

/-- A pair at the head followed by pants is the cup of their composite. -/
def coevPants (k : unit ⟶ tensorObj a a) (c : M) :
    coevHead k c ≫ pantsHead m c ≅ cupHead (k ≫ m) c :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
    whiskerRightIso (associator a a c).unit.symm _ ≪≫ λ_ _) ≪≫ compTensorRight k m c)

/-- The caps of the two newest slots in either order. -/
def transposeDrop (q : ℕ) :
    dropAll e (q + 2) ≅ swapHead a a (slots a q) ≫ dropAll e (q + 2) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso ((capHeadNat e (capHead e (slots a q))).symm ≪≫
      whiskerRightIso ((ρ_ _).symm ≪≫ (capSlide e (slots a q)).symm) _ ≪≫ α_ _ _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

variable {m i} (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)

/-- The caps of the two newest slots are, padded by a cap and a cup on the older, pants and a
cap. -/
def joinPadded (q : ℕ) :
    dropAll e (q + 2) ≅
      tensorHom (𝟙 a) (tensorHom (e ≫ i) (𝟙 (slots a q))) ≫
        pantsHead m (slots a q) ≫ dropAll e (q + 1) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso ((capHeadNat e (capHead e (slots a q))).symm ≪≫
      whiskerRightIso ((ρ_ _).symm ≪≫
        whiskerLeftIso _ (pantsRightUnit r (slots a q)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (compTensorLeft a _ _ ≪≫
            tensorIso (Iso.refl _) (capCup i e (slots a q))) _) _) _ ≪≫
    α_ _ _ _ ≪≫ α_ _ _ _

variable (m) (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- A pair of one colour is a cup acting by the colour. -/
def loopPadded (k : unit ⟶ tensorObj a a) {q : ℕ} (c : Fin q) :
    pairAct m k c c ≅ cupHead (k ≫ m) (slots a q) ≫ act m q c :=
  whiskerLeftIso _ (merge m α q c) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (coevPants m k (slots a q)) _

end BordismPresentation.Push.Forest

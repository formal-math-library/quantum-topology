/-
A pair of an older colour is a pair behind the newest slot.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.CupCups
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.LoopPairs

/-!
# Pairs behind the newest slot

A pair of one older colour is, read as a cup acting by the colour, the pair of the colour before
behind a new first factor.  When cups and caps commute with merges they carry a pair as their
squares at it say.

## Main definitions

* `Push.Forest.cupThenShift`, `Push.Forest.pairBehind`.

## Main results

* `Push.Forest.isCompatible_pairBehind_cup`, `Push.Forest.isCompatible_pairBehind_cap`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}

/-- A cup acting by a shifted action is the cup acting by the action, behind a new factor. -/
def cupThenShift (z : unit ⟶ a) (p : tensorObj a X ⟶ X) :
    cupHead z (tensorObj a X) ≫ shift p ≅ tensorHom (𝟙 a) (cupHead z X ≫ p) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (cupSwap z X) _ ≪≫ compTensorLeft a _ _

/-- A cup carries a cup acting by an action as its square at them. -/
theorem isCompatible_cupCarries_cupThenShift (i z : unit ⟶ a) (p : tensorObj a X ⟶ X) :
    IsCompatible (BicatSquare.paste (cupHeadNat z (cupHead i X)) (cupCarries i p))
      (Iso.symm (cupHeadNat i (cupHead z X ≫ p)) :
        BicatSquare (cupHead z X ≫ p) (tensorHom (𝟙 a) (cupHead z X ≫ p)) (cupHead i X)
          (cupHead i X))
      (Iso.refl _) (cupThenShift z p) := by
  have hN := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (cupHeadNat i (cupHead z X)) (cupHeadNat i p))
    (Iso.refl _) (compTensorLeft a _ _)).isCompatible_symm
  rw [← cupHeadNat_comp, BicatSquare.comp_symm] at hN
  have hc : IsCompatible (cupCarries i p)
      (BicatSquare.paste
        (Iso.symm (cupSlide i X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
            (cupHead i (tensorObj a X)))
        (Iso.symm (cupHeadNat i p) :
          BicatSquare p (tensorHom (𝟙 a) p) (cupHead i (tensorObj a X)) (cupHead i X)))
      (λ_ p).symm (Iso.refl _).symm :=
    (BicatSquare.isCompatible_changeEnds _ _ _).symm
  convert (hc.pasteLeft (cupHeadNat z (cupHead i X))).trans
    ((isCompatible_paste_assoc _ _ _).symm.trans
      (((isCompatible_cupSlide_cupSwap i z X).pasteRight _).trans hN)) using 1
  · ext
    simp
  · ext
    simp [cupThenShift]

/-- A cap carries a cup acting by a shifted action as its square at them. -/
theorem isCompatible_capCarries_cupThenShift (e : a ⟶ unit) (z : unit ⟶ a)
    (p : tensorObj a X ⟶ X) :
    IsCompatible (BicatSquare.paste (cupHeadNat z (capHead e X)) (capCarries e p))
      (Iso.symm (capHeadNat e (cupHead z X ≫ p)) :
        BicatSquare (tensorHom (𝟙 a) (cupHead z X ≫ p)) (cupHead z X ≫ p) (capHead e X)
          (capHead e X))
      (cupThenShift z p) (Iso.refl _) := by
  have hN := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (capHeadNat e (cupHead z X)) (capHeadNat e p))
    (compTensorLeft a _ _) (Iso.refl _)).isCompatible_symm
  rw [← capHeadNat_comp, BicatSquare.comp_symm] at hN
  have hc : IsCompatible (capCarries e p)
      (BicatSquare.paste
        (Iso.symm (capSlide e X) :
          BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
            (capHead e (tensorObj a X)))
        (Iso.symm (capHeadNat e p) :
          BicatSquare (tensorHom (𝟙 a) p) p (capHead e (tensorObj a X)) (capHead e X)))
      (Iso.refl _).symm (λ_ p).symm :=
    (BicatSquare.isCompatible_changeEnds _ _ _).symm
  convert (hc.pasteLeft (cupHeadNat z (capHead e X))).trans
    ((isCompatible_paste_assoc _ _ _).symm.trans
      (((isCompatible_capSlide_cupSwap e z X).pasteRight _).trans hN)) using 1
  · ext
    simp [cupThenShift]
  · ext
    simp

variable (m : tensorObj a a ⟶ a)
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (k : unit ⟶ tensorObj a a) {q : ℕ}

/-- A pair of an older colour is a pair behind the newest slot. -/
def pairBehind (c : Fin q) :
    pairAct m k c.succ c.succ ≅ tensorHom (𝟙 a) (pairAct m k c c) :=
  loopPadded m α k c.succ ≪≫ cupThenShift (k ≫ m) (act m q c) ≪≫
    tensorIso (Iso.refl _) (loopPadded m α k c).symm

variable {m α} (c : Fin q)

/-- A cup which commutes with the merge of a colour carries its pair as the square of the cup. -/
theorem isCompatible_pairBehind_cup (i : unit ⟶ a)
    (hi : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (cupCarries i (act m q c))) (cupCarries i (act m q c)))
      (BicatSquare.paste (pantsHeadNat m (cupHead i (slots a q))) (cupCarries i (act m q c)))
      (merge m α q c) (merge m α (q + 1) c.succ)) :
    IsCompatible
      (pairSquare k (c := c) (d := c) (c' := c.succ) (d' := c.succ)
        (cupCarries i (act m q c)) (cupCarries i (act m q c)))
      (Iso.symm (cupHeadNat i (pairAct m k c c)) :
        BicatSquare (pairAct m k c c) (tensorHom (𝟙 a) (pairAct m k c c))
          (cupHead i (slots a q)) (cupHead i (slots a q)))
      (Iso.refl _) (pairBehind m α k c) := by
  have h₁ := isCompatible_loopPadded (q' := q + 1) α k (c := c) (c' := c.succ)
    (H := cupHead i (slots a q)) (cupCarries i (act m q c)) hi
  have h₃ := IsNatural.isCompatible_symm (p := (loopPadded m α k c).symm)
    (q := tensorIso (Iso.refl (𝟙 a)) (loopPadded m α k c).symm)
    (cupHeadNat_natural i (loopPadded m α k c).inv)
  convert (h₁.trans (isCompatible_cupCarries_cupThenShift i (k ≫ m) (act m q c))).trans
    h₃ using 1
  · ext
    simp
  · exact (Iso.trans_assoc _ _ _).symm

/-- A cap which commutes with the merge of a colour carries its pair as the square of the cap. -/
theorem isCompatible_pairBehind_cap (e : a ⟶ unit)
    (he : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (capCarries e (act m q c))) (capCarries e (act m q c)))
      (BicatSquare.paste (pantsHeadNat m (capHead e (slots a q))) (capCarries e (act m q c)))
      (merge m α (q + 1) c.succ) (merge m α q c)) :
    IsCompatible
      (pairSquare k (c := c.succ) (d := c.succ) (c' := c) (d' := c)
        (capCarries e (act m q c)) (capCarries e (act m q c)))
      (Iso.symm (capHeadNat e (pairAct m k c c)) :
        BicatSquare (tensorHom (𝟙 a) (pairAct m k c c)) (pairAct m k c c)
          (capHead e (slots a q)) (capHead e (slots a q)))
      (pairBehind m α k c) (Iso.refl _) := by
  have h₁ := isCompatible_loopPadded (q := q + 1) (q' := q) α k (c := c.succ) (c' := c)
    (H := capHead e (slots a q)) (capCarries e (act m q c)) he
  have h₃ := IsNatural.isCompatible_symm
    (p := tensorIso (Iso.refl (𝟙 a)) (loopPadded m α k c).symm) (q := (loopPadded m α k c).symm)
    (capHeadNat_natural e (loopPadded m α k c).inv)
  convert (h₁.trans (isCompatible_capCarries_cupThenShift e (k ≫ m) (act m q c))).trans h₃ using 1
  · exact (Iso.trans_assoc _ _ _).symm
  · ext
    simp

end BordismPresentation.Push.Forest

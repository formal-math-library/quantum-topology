/-
A pair of one colour inserted among the slots, along squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.LoopPairs

/-!
# A pair of one colour inserted

A cell from a cup to a pair followed by pants inserts a pair of any colour among the slots: the
colour absorbs a cup and merges it with the pair.  A square which commutes with the absorption and
with the merge of the colour carries the inserted pair to the inserted pair.

## Main definitions

* `Push.Forest.pairInsert`, `Push.Forest.pairRemove`.

## Main results

* `Push.Forest.pairInsert_natural`, `Push.Forest.pairRemove_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) (k : unit ⟶ tensorObj a a) {q q' : ℕ}

/-- A pair of one colour inserted. -/
def pairInsert (θ : i ⟶ k ≫ m) (c : Fin q) : 𝟙 (slots a q) ⟶ pairAct m k c c :=
  (absorb m l q c).inv ≫ ((SymmetricMonoidalBicategoryData.leftUnitor _).inv ◁ tensorHom₂ θ
    (𝟙 (𝟙 (slots a q)))) ▷ act m q c ≫ (loopPadded m α k c).inv

/-- A pair of one colour removed. -/
def pairRemove (θ : k ≫ m ⟶ i) (c : Fin q) : pairAct m k c c ⟶ 𝟙 (slots a q) :=
  (loopPadded m α k c).hom ≫
    ((SymmetricMonoidalBicategoryData.leftUnitor _).inv ◁ tensorHom₂ θ (𝟙 (𝟙 (slots a q)))) ▷
      act m q c ≫ (absorb m l q c).hom

variable {α l k}

section Cups

variable {H : slots a q ⟶ slots a q'} {c : Fin q} {c' : Fin q'}
  (e : Carries (act m q c) (act m q' c') H)

/-- Cells of cups pass a square which carries a colour. -/
theorem cupCell_natural {x y : unit ⟶ a} (θ : x ⟶ y) :
    H ◁ ((SymmetricMonoidalBicategoryData.leftUnitor _).inv ◁
          tensorHom₂ θ (𝟙 (𝟙 (slots a q')))) ▷ act m q' c' ≫
        (BicatSquare.paste (cupHeadNat y H) e).hom =
      (BicatSquare.paste (cupHeadNat x H) e).hom ≫
        (((SymmetricMonoidalBicategoryData.leftUnitor _).inv ◁
          tensorHom₂ θ (𝟙 (𝟙 (slots a q)))) ▷ act m q c) ▷ H := by
  have h := cupHeadNat_cell θ H
  simp only [BicatSquare.IsNatural, Iso.symm_hom] at h
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq] at h
  generalize (SymmetricMonoidalBicategoryData.leftUnitor (slots a q)).inv ◁
    tensorHom₂ θ (𝟙 (𝟙 (slots a q))) = t at h ⊢
  generalize (SymmetricMonoidalBicategoryData.leftUnitor (slots a q')).inv ◁
    tensorHom₂ θ (𝟙 (𝟙 (slots a q'))) = t' at h ⊢
  simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (H ◁ t' ≫ (cupHeadNat y H).hom) ▷ act m q' c' ⊗≫
        cupHead y (slots a q) ◁ e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (cupHeadNat x H).hom ▷ act m q' c' ⊗≫
        (t ▷ (tensorHom (𝟙 a) H ≫ act m q' c') ≫ cupHead y (slots a q) ◁ e.hom) ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable
  (hm : IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
    (BicatSquare.paste (pantsHeadNat m H) e) (merge m α q c) (merge m α q' c'))
  (ha : IsCompatible (BicatSquare.paste (cupHeadNat i H) e) (BicatSquare.id H)
    (absorb m l q c) (absorb m l q' c'))
include hm ha

/-- A square commuting with the absorption and the merge of a colour carries an inserted pair. -/
theorem pairInsert_natural (θ : i ⟶ k ≫ m) :
    H ◁ pairInsert α l k θ c' ≫ (pairSquare k e e).hom =
      (BicatSquare.id H).hom ≫ pairInsert α l k θ c ▷ H := by
  have h₁ : H ◁ (loopPadded m α k c').inv ≫ (pairSquare k e e).hom =
      (BicatSquare.paste (cupHeadNat (k ≫ m) H) e).hom ≫ (loopPadded m α k c).inv ▷ H := by
    have h := isCompatible_loopPadded α k e hm
    simp only [BicatSquare.IsCompatible] at h
    rw [← cancel_epi (H ◁ (loopPadded m α k c').hom), reassoc_of% h, whiskerLeft_hom_inv_assoc,
      hom_inv_whiskerRight, Category.comp_id]
  have h₃ : H ◁ (absorb m l q' c').inv ≫ (BicatSquare.paste (cupHeadNat i H) e).hom =
      (BicatSquare.id H).hom ≫ (absorb m l q c).inv ▷ H := by
    simp only [BicatSquare.IsCompatible] at ha
    rw [← cancel_epi (H ◁ (absorb m l q' c').hom), reassoc_of% ha, whiskerLeft_hom_inv_assoc,
      hom_inv_whiskerRight, Category.comp_id]
  have h₂ := cupCell_natural e θ
  simp only [pairInsert, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃]

/-- A square commuting with the absorption and the merge of a colour carries a removed pair. -/
theorem pairRemove_natural (θ : k ≫ m ⟶ i) :
    H ◁ pairRemove α l k θ c' ≫ (BicatSquare.id H).hom =
      (pairSquare k e e).hom ≫ pairRemove α l k θ c ▷ H := by
  have h₁ := isCompatible_loopPadded α k e hm
  have h₂ := cupCell_natural e θ
  simp only [BicatSquare.IsCompatible] at h₁ ha
  simp only [pairRemove, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [ha, reassoc_of% h₂, reassoc_of% h₁]

end Cups

end BordismPresentation.Push.Forest

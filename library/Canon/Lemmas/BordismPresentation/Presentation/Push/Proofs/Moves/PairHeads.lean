/-
The square of a 1-cell from two circles, read through their bracketing.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadCells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Elbows

/-!
# Two circles at the head

The reading of two circles is their bracketing, and the unit of its inverse is the unit of the
bracketing.  So the square of a 1-cell from two circles at the head inserts the inverse bracketing.

## Main definitions

* `Push.pairReadingInvIso`: the inverse of the reading of two circles.

## Main results

* `Push.isCompatible_headSquare_pair`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest tensorId tensorHom tensorHom₂ tensorIso
  tensorObj tensorComp_id associatorReadingIso)
open Canon.SymmetricMonoidalComputad (Word)

noncomputable section

namespace BordismPresentation.Push

section

variable {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategoryData M]

/-- The unit of an identity tensored with an identity, with both factors read away. -/
theorem tensorLeft_id_unit (a c : M) :
    ((Canon.WeakInverse.tensorLeft a
        (⟨(λ_ (𝟙 c)).symm, λ_ (𝟙 c)⟩ : Canon.WeakInverse (𝟙 c) (𝟙 c))).unit ≪≫
      whiskerRightIso (tensorId a c) _ ≪≫ λ_ _ ≪≫ tensorId a c).hom = 𝟙 _ := by
  have h := congrArg Iso.hom (tensorComp_id a c)
  simp only [Iso.trans_hom, whiskerRightIso_hom] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, Iso.trans_inv]
  rw [← reassoc_of% h, Iso.inv_hom_id_assoc, ← Category.assoc (tensorIso _ _).inv]
  change (tensorId a c).inv ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 c)).inv ≫
    (tensorHom₂ (λ_ (𝟙 a)).inv (𝟙 _) ≫ tensorHom₂ (λ_ (𝟙 a)).hom (λ_ (𝟙 c)).hom) ≫ _ = _
  simp only [← Canon.HomFunctor.tensorHom₂_comp, Iso.inv_hom_id, Category.id_comp]
  rw [← Category.assoc (tensorHom₂ _ _), ← Canon.HomFunctor.tensorHom₂_comp,
    Category.comp_id, Iso.inv_hom_id, Canon.HomFunctor.tensorHom₂_id, Category.id_comp,
    Iso.inv_hom_id]

omit [Canon.SymmetricMonoidalBicategoryData M] in
/-- A bracketing read behind identities is the bracketing. -/
theorem comp₃_unit_reading {a b : M} {f : a ⟶ b} {f' : b ⟶ a} (i : Canon.WeakInverse f f')
    {X X' : b ⟶ b} (j : Canon.WeakInverse X X') (t : X ≅ 𝟙 b) (t' : X' ≅ 𝟙 b)
    (ht : (j.unit ≪≫ whiskerRightIso t _ ≪≫ λ_ _ ≪≫ t').hom = 𝟙 _) :
    ((i.comp₃ j (⟨(λ_ (𝟙 b)).symm, λ_ (𝟙 b)⟩ : Canon.WeakInverse (𝟙 b) (𝟙 b))).unit ≪≫
      whiskerRightIso (whiskerLeftIso f (ρ_ X ≪≫ t) ≪≫ ρ_ f) _ ≪≫
        whiskerLeftIso f (λ_ _ ≪≫ whiskerRightIso t' f' ≪≫ λ_ f')).hom = i.unit.hom := by
  simp only [Iso.trans_hom, whiskerRightIso_hom] at ht
  calc _ = i.unit.hom ⊗≫ f ◁ (j.unit.hom ≫ t.hom ▷ X' ≫ (λ_ X').hom ≫ t'.hom) ▷ f' ⊗≫ 𝟙 _ := by
        dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = _ := by rw [ht]; bicategory

end

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The inverse of the reading of two circles is the inverse bracketing. -/
def pairReadingInvIso (L : List PUnit.{u + 1}) :
    Word.readingInv (letterValue D) (.tensor circle circle) L ≅
      (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj (nest (letterValue D) L)).inv :=
  λ_ _ ≪≫ whiskerRightIso (tensorId _ _) _ ≪≫ λ_ _

/-- The unit of the reading of two circles is that of the bracketing. -/
theorem readingInverse_pair_unit (L : List PUnit.{u + 1}) :
    ((Word.readingInverse (letterValue D) (.tensor circle circle) L).unit ≪≫
      whiskerRightIso (associatorReadingIso D.obj D.obj (nest (letterValue D) L)) _ ≪≫
        whiskerLeftIso _ (pairReadingInvIso D L)).hom =
      (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
        (nest (letterValue D) L)).unit.hom :=
  comp₃_unit_reading _ _ (tensorId _ _) (tensorId _ _)
    (tensorLeft_id_unit D.obj (tensorObj D.obj (nest (letterValue D) L)))

/-- The square of a 1-cell from two circles, read by the bracketing. -/
theorem isCompatible_headSquare_pair (y : Word PUnit.{u + 1})
    (f : (Word.tensor circle circle).eval (letterValue D) ⟶ y.eval (letterValue D))
    (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible (headSquare D (.tensor circle circle) y f L)
      (BicatSquare.changeSides (Iso.refl _)
        (whiskerRightIso (pairReadingInvIso D L).symm _ ≪≫ (ρ_ _).symm)
        (BicatSquare.equivalenceSquare
          (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj (nest (letterValue D) L))
          (tensorHom f (𝟙 (nest (letterValue D) L))) (y.reading (letterValue D) L)))
      (associatorReadingIso D.obj D.obj (nest (letterValue D) L)) (Iso.refl _) := by
  have h := readingInverse_pair_unit D L
  dsimp only [letterValue, nest] at h
  simp only [BicatSquare.IsCompatible, headSquare, BicatSquare.equivalenceSquare]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  dsimp [whiskerLeftIso, whiskerRightIso]
  dsimp only [letterValue, nest]
  calc _ = 𝟙 _ ⊗≫ ((Word.readingInverse (letterValue D) (.tensor circle circle) L).unit.hom ≫
          (associatorReadingIso D.obj D.obj (nest (letterValue D) L)).hom ▷
            Word.readingInv (letterValue D) (.tensor circle circle) L ≫
          (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
            (nest (letterValue D) L)).hom ◁
            ((pairReadingInvIso D L).hom)) ▷
        (tensorHom f (𝟙 (nest (letterValue D) L)) ≫ y.reading (letterValue D) L) ⊗≫
        (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
            (nest (letterValue D) L)).hom ◁ (pairReadingInvIso D L).inv ▷
          (tensorHom f (𝟙 (nest (letterValue D) L)) ≫ y.reading (letterValue D) L) ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ ((Word.readingInverse (letterValue D) (.tensor circle circle) L).unit.hom ≫
          (associatorReadingIso D.obj D.obj (nest (letterValue D) L)).hom ▷
            Word.readingInv (letterValue D) (.tensor circle circle) L ≫
          (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
            (nest (letterValue D) L)).hom ◁
            ((pairReadingInvIso D L).hom ≫ (pairReadingInvIso D L).inv)) ▷
        (tensorHom f (𝟙 (nest (letterValue D) L)) ≫ y.reading (letterValue D) L) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end BordismPresentation.Push

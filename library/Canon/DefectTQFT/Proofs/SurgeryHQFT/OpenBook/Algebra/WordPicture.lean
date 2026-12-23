/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PagePicture

/-!
# The picture of a word of crossings

The pictures of the letters of a word follow each other from the last stage to the first, the
first letter on top.  The layered braids of the two end pages carry their composite to the
morphism of the word on the pages.

## Main definitions

* `DefectTQFT.BookPage.letterPictureMap`, `wordPicture`: the pictures.

## Main results

* `DefectTQFT.BookPage.wordPicture_wordMap`: the picture is the morphism of the word.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) (r : Rim G)

/-- The objects of a page in the order of the picture. -/
abbrev pictureObj (R : Row G ι) (h : IsRow d r R) : (S.grading.component 1).FullSubcategory :=
  listObj (labelObj S) (blockList S (pageLabels S c d obj hobj r R h))

omit [PivotalCategoryB C] in
/-- Equal rows have equal objects in the order of the picture. -/
theorem pictureObj_congr {R R' : Row G ι} (e : R = R') (h : IsRow d r R) (h' : IsRow d r R') :
    pictureObj S c d obj hobj r R h = pictureObj S c d obj hobj r R' h' := by
  subst e; rfl

/-- **The picture of a letter**, from the stage after it to the stage before it. -/
def letterPictureMap : ∀ (a : ℕ × Bool) (R R' : Row G ι) (h : IsRow d r R) (h' : IsRow d r R'),
    IsCrossing d r a R R' →
      (pictureObj S c d obj hobj r R' h' ⟶ pictureObj S c d obj hobj r R h)
  | (i, false), R, _, h, h', e =>
    eqToHom (pictureObj_congr S c d obj hobj r e h' (h.cross i)) ≫
      crossPicture S c d obj hobj r i R h
  | (i, true), _, R', h, h', e =>
    crossPictureBack S c d obj hobj r i R' h' ≫
      eqToHom (pictureObj_congr S c d obj hobj r e h (h'.cross i)).symm

/-- Equal rows have the same layered braid. -/
theorem pageBraid_congr {R R' : Row G ι} (e : R = R') (h : IsRow d r R) (h' : IsRow d r R') :
    (eqToHom (pictureObj_congr S c d obj hobj r e h h')).hom ≫ pageBraid S c d obj hobj r R' h' =
      pageBraid S c d obj hobj r R h ≫ eqToHom (pageObj_congr d r S c obj hobj e h h') := by
  subst e; simp

/-- The picture of a letter is its morphism on the pages. -/
theorem letterPictureMap_letterMap : ∀ (a : ℕ × Bool) (R R' : Row G ι) (h : IsRow d r R)
    (h' : IsRow d r R') (e : IsCrossing d r a R R'),
    (letterPictureMap S c d obj hobj r a R R' h h' e).hom ≫ pageBraid S c d obj hobj r R h =
      pageBraid S c d obj hobj r R' h' ≫ letterMap d r S c obj hobj a R R' h h' e
  | (i, false), R, R', h, h', e => by
    simp only [letterPictureMap, letterMap]
    rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, crossPicture_crossPage,
      reassoc_of% pageBraid_congr S c d obj hobj r e h' (h.cross i)]
  | (i, true), R, R', h, h', e => by
    simp only [letterPictureMap, letterMap]
    rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
      pageBraid_congr S c d obj hobj r e.symm (h'.cross i) h,
      reassoc_of% crossPictureBack_crossPageBack S c d obj hobj r i R' h']

/-- **The picture of a word**, from the last stage to the first. -/
def wordPicture : ∀ (w : List (ℕ × Bool)) (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j)),
    (∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1))) →
      (pictureObj S c d obj hobj r (R w.length) (h _) ⟶ pictureObj S c d obj hobj r (R 0) (h 0))
  | [], _, _, _ => 𝟙 _
  | a :: w, R, h, hc =>
    wordPicture w (fun j => R (j + 1)) (fun _ => h _)
        (fun j hj => hc (j + 1) (Nat.succ_lt_succ hj)) ≫
      letterPictureMap S c d obj hobj r a (R 0) (R 1) (h 0) (h 1) (hc 0 w.length.succ_pos)

/-- **The picture of a word conjugated by the layered braids is its morphism on the pages.** -/
theorem wordPicture_wordMap : ∀ (w : List (ℕ × Bool)) (R : ℕ → Row G ι)
    (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1))),
    (wordPicture S c d obj hobj r w R h hc).hom ≫ pageBraid S c d obj hobj r (R 0) (h 0) =
      pageBraid S c d obj hobj r (R w.length) (h _) ≫ wordMap d r S c obj hobj w R h hc
  | [], R, h, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | a :: w, R, h, hc => by
    simp only [wordPicture, wordMap]
    rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, letterPictureMap_letterMap,
      ← Category.assoc, wordPicture_wordMap w (fun j => R (j + 1)), Category.assoc]
    rfl

end DefectTQFT.BookPage

end

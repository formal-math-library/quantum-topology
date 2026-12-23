/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticMaps

/-!
# The morphism of an open book on the objects of its pages

A word of crossings comes with a row for each of its stages, two in turn differing by the
crossing between them.  Read upwards, so from the last stage to the first, it gives a morphism of
the objects of the pages, in the order of the sweep; the excursions at rest are on top.

## Main definitions

* `DefectTQFT.BookPage.letterMap`, `wordMap`, `bookMap`: the morphisms.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} (d : ι → G) (r : Rim G)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- Equal rows have the same objects. -/
theorem pageObj_congr {R R' : Row G ι} (e : R = R') (h : IsRow d r R) (h' : IsRow d r R') :
    pageObj d r S c obj hobj R h = pageObj d r S c obj hobj R' h' := by
  subst e; rfl

/-- The crossing at `i`, `i + 1` of a page, from the objects after it to those before it. -/
def crossPage (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    pageObj d r S c obj hobj (Row.cross d r i R) (h.cross i) ⟶ pageObj d r S c obj hobj R h :=
  _ ◁ crossMap S c d obj hobj r (𝟙_ C) i r.bw r.wt R.last R.blocks h.2

/-- The crossing at `i`, `i + 1` of a page run backwards. -/
def crossPageBack (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    pageObj d r S c obj hobj R h ⟶ pageObj d r S c obj hobj (Row.cross d r i R) (h.cross i) :=
  _ ◁ crossMapBack S c d obj hobj r (𝟙_ C) i r.bw r.wt R.last R.blocks h.2

/-- **The morphism of a letter**, from the stage after it to the stage before it. -/
def letterMap : ∀ (a : ℕ × Bool) (R R' : Row G ι) (h : IsRow d r R) (h' : IsRow d r R'),
    IsCrossing d r a R R' → (pageObj d r S c obj hobj R' h' ⟶ pageObj d r S c obj hobj R h)
  | (i, false), R, _, h, h', e =>
    eqToHom (pageObj_congr d r S c obj hobj e h' (h.cross i)) ≫
      crossPage d r S c obj hobj i R h
  | (i, true), _, R', h, h', e =>
    crossPageBack d r S c obj hobj i R' h' ≫
      eqToHom (pageObj_congr d r S c obj hobj e h (h'.cross i)).symm

/-- **The morphism of a word**, from the last stage to the first; the first letter is on top. -/
def wordMap : ∀ (w : List (ℕ × Bool)) (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j)),
    (∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1))) →
      (pageObj d r S c obj hobj (R w.length) (h _) ⟶ pageObj d r S c obj hobj (R 0) (h 0))
  | [], _, _, _ => 𝟙 _
  | a :: w, R, h, hc =>
    wordMap w (fun j => R (j + 1)) (fun _ => h _) (fun j hj => hc (j + 1) (Nat.succ_lt_succ hj)) ≫
      letterMap d r S c obj hobj a (R 0) (R 1) (h 0) (h 1) (hc 0 w.length.succ_pos)

/-- **The morphism of an open book**: that of the word under the excursions at rest. -/
def bookMap (w : List (ℕ × Bool)) (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1))) :
    pageObj d r S c obj hobj (R w.length) (h _) ⟶ pageObj d r S c obj hobj (R 0) (h 0) :=
  wordMap d r S c obj hobj w R h hc ≫ staticMap d r S c obj hobj (R 0) (h 0)

end DefectTQFT.BookPage

end

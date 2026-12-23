/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageCrossing

/-!
# A word of crossings in the contraction of a page

Contracted, the morphism of a word on the objects of the pages is the contraction of the last
stage followed by the morphism of the word on what the slots leave behind, up to the loops of all
flips.

## Main definitions

* `DefectTQFT.BookPage.letterDims`, `DefectTQFT.BookPage.wordDims`: the loops.

## Main results

* `DefectTQFT.BookPage.legs_wordRow`: the legs of the stages follow the rows of the word.
* `DefectTQFT.BookPage.wordMap_pageMap`: the contracted morphism of a word.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G) (r : Rim G)

/-- A letter as a place and a sign. -/
abbrev letterCode {m : ℕ} (a : Fin m × Bool) : ℕ × Bool := (a.1.val, a.2)

/-- The legs of neighbouring stages differ by the crossing of their letter. -/
theorem legs_crossRow : ∀ {a : ℕ × Bool} {R R' : Row G ι}, IsCrossing d r a R R' →
    crossRow d a.1 a.2 (legs R'.blocks) = legs R.blocks
  | (i, false), R, R', e => by
    rw [show R' = Row.cross d r i R from e]
    show crossRow d i false (legs (crossBlocks d i R.blocks R.last r.bg).1) = _
    rw [legs_crossBlocks]
    exact crossRow_crossRow_not d i true _
  | (i, true), R, R', e => by
    rw [show R = Row.cross d r i R' from e]
    exact (legs_crossBlocks _ _ i _).symm

/-- **The legs of the stages follow the rows of the word.** -/
theorem legs_wordRow {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (R : ℕ → Row G ι),
    (∀ j (hj : j < (w.map letterCode).length),
      IsCrossing d r (w.map letterCode)[j] (R j) (R (j + 1))) →
      wordRow d w (legs (R (w.map letterCode).length).blocks) = legs (R 0).blocks
  | [], _, _ => rfl
  | a :: w, R, hc => by
    show crossRow d a.1.val a.2 (wordRow d w (legs (R ((w.map letterCode).length + 1)).blocks)) = _
    rw [legs_wordRow w (fun j => R (j + 1)) fun j hj => hc (j + 1) (Nat.succ_lt_succ hj)]
    exact legs_crossRow d r (hc 0 (Nat.succ_pos _))

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- The loops of a letter between two stages. -/
def letterDims : ℕ × Bool → Row G ι → Row G ι → k
  | (i, false), R, _ => rowDims S c d r i r.bw r.wt R.last R.blocks
  | (i, true), _, R' => rowDimsBack S c d r i r.bw r.wt R'.last R'.blocks

/-- The loops of a word between its stages. -/
def wordDims : List (ℕ × Bool) → (ℕ → Row G ι) → k
  | [], _ => 1
  | a :: w, R => wordDims w (fun j => R (j + 1)) * letterDims d r S c a (R 0) (R 1)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a))
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hnd : IsNonDegenerate C)
  (hV : ∀ a, S.grading.component (d a) (leftObj S c d obj a))

include hunit hnd

/-- **A letter, contracted.** -/
theorem letterMap_pageMap : ∀ (a : ℕ × Bool) (R R' : Row G ι) (h : IsRow d r R) (h' : IsRow d r R')
    (e : IsCrossing d r a R R'),
    nearSide S c r ◁ letterMap d r S c obj hobj a R R' h h' e ≫
        pageMap S c d r obj hobj R h (𝟙_ C) =
      letterDims d r S c a R R' •
        (pageMap S c d r obj hobj R' h' (𝟙_ C) ≫
          (crossHom S d (leftObj S c d obj) hV a.1 a.2 (legs R'.blocks) ≫
            eqToHom (congrArg (rowObj S (leftObj S c d obj)) (legs_crossRow d r e))) ▷
              farSide S c r ▷ 𝟙_ C)
  | (i, true), R, R', h, h', e => by
    obtain rfl : R = Row.cross d r i R' := e
    refine Eq.trans ?_ (crossPageBack_pageMap S c d r obj hobj hunit hnd hV i R' h')
    simp [letterMap]
  | (i, false), R, R', h, h', e => by
    obtain rfl : R' = Row.cross d r i R := e
    have key := (crossPage_pageMap S c d r obj hobj hunit hnd hV i R h) =≫
      (crossHom S d (leftObj S c d obj) hV i false
          (legs (crossBlocks d i R.blocks R.last r.bg).1) ≫
        eqToHom (congrArg (rowObj S (leftObj S c d obj))
          (legs_crossRow d r (a := (i, false)) (R := R) (R' := Row.cross d r i R) rfl))) ▷
            farSide S c r ▷ 𝟙_ C
    simp only [Category.assoc, ← comp_whiskerRight] at key
    refine (Eq.trans ?_ key).trans (Linear.smul_comp _ _ _ _ _ _)
    have cancel : crossLegs S c d obj hV i R.last r.bg R.blocks ≫
        crossHom S d (leftObj S c d obj) hV i false
            (legs (crossBlocks d i R.blocks R.last r.bg).1) ≫
          eqToHom (congrArg (rowObj S (leftObj S c d obj))
            (legs_crossRow d r (a := (i, false)) (R := R) (R' := Row.cross d r i R) rfl)) = 𝟙 _ :=
      crossLegs_cancel S c d obj hV i _ _ R.blocks
        (legs_crossRow d r (a := (i, false)) (R := R) (R' := Row.cross d r i R) rfl)
    rw [cancel]
    simp [letterMap]

/-- **A word, contracted.** -/
theorem wordMap_pageMap {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (R : ℕ → Row G ι)
    (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < (w.map letterCode).length),
      IsCrossing d r (w.map letterCode)[j] (R j) (R (j + 1))),
    nearSide S c r ◁ wordMap d r S c obj hobj (w.map letterCode) R h hc ≫
        pageMap S c d r obj hobj (R 0) (h 0) (𝟙_ C) =
      wordDims d r S c (w.map letterCode) R •
        (pageMap S c d r obj hobj (R (w.map letterCode).length) (h _) (𝟙_ C) ≫
          (wordHom S d (leftObj S c d obj) hV w (legs (R (w.map letterCode).length).blocks) ≫
            eqToHom (congrArg (rowObj S (leftObj S c d obj)) (legs_wordRow d r w R hc))) ▷
              farSide S c r ▷ 𝟙_ C)
  | [], R, h, _ =>
    (whiskerLeft_id_stepBack _).trans
      (congrArg (fun x => (1 : k) • (pageMap S c d r obj hobj (R 0) (h 0) (𝟙_ C) ≫
          x ▷ farSide S c r ▷ 𝟙_ C))
        (Category.comp_id (𝟙 (rowObj S (leftObj S c d obj) (legs (R 0).blocks)))).symm)
  | a :: w, R, h, hc => by
    have ih := wordMap_pageMap w (fun j => R (j + 1)) (fun _ => h _)
      (fun j hj => hc (j + 1) (Nat.succ_lt_succ hj))
    refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans ?_
    rw [Category.assoc, letterMap_pageMap d r S c obj hobj hunit hnd hV _ _ _ _ _ _,
      Linear.comp_smul, reassoc_of% ih]
    simp only [Linear.smul_comp, smul_smul, Category.assoc, ← comp_whiskerRight]
    refine congrArg₂ (· • ·) (mul_comm _ _) (congrArg (_ ≫ ·) ?_)
    refine congrArg (fun x => x ▷ farSide S c r ▷ 𝟙_ C) ?_
    have key : ∀ {r₁ r₂ : List (G × ι)} (e : r₁ = r₂),
        eqToHom (congrArg (rowObj S (leftObj S c d obj)) e) ≫
            crossHom S d (leftObj S c d obj) hV a.1.val a.2 r₂ =
          crossHom S d (leftObj S c d obj) hV a.1.val a.2 r₁ ≫
            eqToHom (congrArg (fun r => rowObj S (leftObj S c d obj) (crossRow d a.1.val a.2 r))
              e) := by
      rintro _ _ rfl
      simp
    rw [reassoc_of% key (legs_wordRow d r w (fun j => R (j + 1))
      fun j hj => hc (j + 1) (Nat.succ_lt_succ hj)), eqToHom_trans]
    exact (Category.assoc _ _ _).symm

end DefectTQFT.BookPage

end

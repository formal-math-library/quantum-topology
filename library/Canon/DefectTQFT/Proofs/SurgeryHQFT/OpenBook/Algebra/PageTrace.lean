/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageBendEpi
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.WordPage
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralTrace

/-!
# The trace of the morphism of a book

A morphism of the objects of a page that factors through the bent contraction has, after one that
the contraction carries to a morphism of what the slots leave behind, the trace of the latter
times the loops and the six sides of the rim.

## Main definitions

* `DefectTQFT.BookPage.rimDims`: the dimensions of the sides of the rim.

## Main results

* `DefectTQFT.BookPage.wordMap_append`: the morphism of a composite word.
* `DefectTQFT.BookPage.scalarTrace_bookMap`: the trace of the morphism of a book.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (scalarDim scalarTrace)
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (r : Rim G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The dimensions of the six sides of the rim. -/
def rimDims : k :=
  let f := fun g => scalarDim k (col S c g)
  f r.bv * f r.vw * f r.wt * (f r.bg * f r.gf * f r.ft)

variable [MonoidalLinear k C] [IsSpherical C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- The trace beside the two sides of the rim. -/
theorem scalarTrace_sides {X : C} (φ : X ⟶ X) :
    scalarTrace k (nearDual S c r ◁ (φ ▷ farSide S c r ▷ 𝟙_ C)) =
      rimDims S c r * scalarTrace k φ := by
  have hone : ∀ Y : C, scalarTrace k (𝟙 Y) = scalarDim k Y := fun _ => rfl
  rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, GModular.scalarTrace_tensorHom hunit,
    GModular.scalarTrace_tensorHom hunit, GModular.scalarTrace_tensorHom hunit, hone, hone, hone,
    PivotalCategoryB.scalarDim_unit k hunit]
  simp only [rimDims, Autonomous.listObj, PivotalCategoryB.scalarDim_tensor k hunit,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit,
    PivotalCategoryB.scalarDim_unit k hunit]
  ring

/-- **The trace through the bent contraction.** -/
theorem scalarTrace_comp_pageBend (hdim : ∀ g, scalarDim k (col S c g) ≠ 0) {R : Row G ι}
    (h : IsRow d r R)
    {W A : pageObj d r S c obj hobj R h ⟶ pageObj d r S c obj hobj R h}
    {E : _ ⟶ pageObj d r S c obj hobj R h} {a b : k}
    {φ : rowObj S (leftObj S c d obj) (legs R.blocks) ⟶
      rowObj S (leftObj S c d obj) (legs R.blocks)}
    (hA : A = pageBend S c d r obj hobj R h ≫ E)
    (hAM : nearSide S c r ◁ A ≫ pageMap S c d r obj hobj R h (𝟙_ C) =
      a • pageMap S c d r obj hobj R h (𝟙_ C))
    (hW : nearSide S c r ◁ W ≫ pageMap S c d r obj hobj R h (𝟙_ C) =
      b • (pageMap S c d r obj hobj R h (𝟙_ C) ≫ φ ▷ farSide S c r ▷ 𝟙_ C)) :
    scalarTrace k (W ≫ A) = a * b * (rimDims S c r * scalarTrace k φ) := by
  have := isSplitEpi_pageBend S c d r obj hobj hunit hdim R h
  set K := pageBend S c d r obj hobj R h with hK
  have hAK : A ≫ K = a • K := by
    rw [hK, pageBend, ← bend_whiskerLeft, hAM, bend_smul]
  have hWK : W ≫ K = b • (K ≫ nearDual S c r ◁ (φ ▷ farSide S c r ▷ 𝟙_ C)) := by
    rw [hK, pageBend, ← bend_whiskerLeft, hW, bend_smul, bend_comp]
  have hEK : E ≫ K = a • 𝟙 _ := by
    rw [← cancel_epi K, ← Category.assoc, ← hA, hAK, Linear.comp_smul, Category.comp_id]
  rw [hA, ← Category.assoc, PivotalCategoryB.scalarTrace_comp_comm k, hWK, Linear.comp_smul,
    reassoc_of% hEK, Linear.smul_comp, Category.id_comp, smul_smul,
    PivotalCategoryB.scalarTrace_smul k hunit, scalarTrace_sides S c r hunit]
  ring

omit hunit [MonoidalLinear k C] [IsSpherical C] in
/-- **The morphism of a composite word.** -/
theorem wordMap_append : ∀ (l w : List (ℕ × Bool)) (R R₂ : ℕ → Row G ι)
    (h : ∀ j, IsRow d r (R j)) (h₂ : ∀ j, IsRow d r (R₂ j))
    (_hR : ∀ j, R₂ j = R (l.length + j))
    (hc : ∀ j (hj : j < (l ++ w).length), IsCrossing d r (l ++ w)[j] (R j) (R (j + 1)))
    (hl : ∀ j (hj : j < l.length), IsCrossing d r l[j] (R j) (R (j + 1)))
    (hw : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R₂ j) (R₂ (j + 1)))
    (e : R (l ++ w).length = R₂ w.length) (e' : R₂ 0 = R l.length),
    wordMap d r S c obj hobj (l ++ w) R h hc =
      eqToHom (pageObj_congr d r S c obj hobj e (h _) (h₂ _)) ≫
        wordMap d r S c obj hobj w R₂ h₂ hw ≫
          eqToHom (pageObj_congr d r S c obj hobj e' (h₂ _) (h _)) ≫
            wordMap d r S c obj hobj l R h hl
  | [], w, R, R₂, h, h₂, hR, hc, hl, hw, e, e' => by
    obtain rfl : R₂ = R := funext fun j => (hR j).trans (congrArg R (Nat.zero_add j))
    simp [wordMap]
  | a :: l, w, R, R₂, h, h₂, hR, hc, hl, hw, e, e' => by
    change wordMap d r S c obj hobj (l ++ w) (fun j => R (j + 1)) (fun _ => h _) _ ≫ _ =
      _ ≫ _ ≫ _ ≫ wordMap d r S c obj hobj l (fun j => R (j + 1)) (fun _ => h _) _ ≫ _
    rw [wordMap_append l w (fun j => R (j + 1)) R₂ (fun _ => h _) h₂
      (fun j => (hR j).trans (congrArg R (Nat.succ_add l.length j)))
      (fun j hj => hc (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj => hl (j + 1) (Nat.succ_lt_succ hj)) hw e e']
    simp only [Category.assoc]

omit hunit [MonoidalLinear k C] [IsSpherical C] in
/-- Renaming the row in the contraction. -/
theorem whiskerLeft_eqToHom_pageMap {R R' : Row G ι} (e : R = R') (h : IsRow d r R)
    (h' : IsRow d r R') :
    nearSide S c r ◁ eqToHom (pageObj_congr d r S c obj hobj e h h') ≫
        pageMap S c d r obj hobj R' h' (𝟙_ C) =
      pageMap S c d r obj hobj R h (𝟙_ C) ≫
        eqToHom (congrArg (fun Q => rowObj S (leftObj S c d obj) (legs Q.blocks)) e) ▷
          farSide S c r ▷ 𝟙_ C := by
  subst e
  simp

omit hunit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The loops of a composite word. -/
theorem wordDims_append : ∀ (l w : List (ℕ × Bool)) (R : ℕ → Row G ι),
    wordDims d r S c (l ++ w) R =
      wordDims d r S c w (fun j => R (l.length + j)) * wordDims d r S c l R
  | [], w, R => by simp [wordDims]
  | a :: l, w, R => by
    have e : (fun j => R (l.length + j + 1)) = fun j => R ((a :: l).length + j) :=
      funext fun j => congrArg R (Nat.succ_add l.length j).symm
    rw [List.cons_append, wordDims, wordDims_append l w, e, wordDims]
    ring

omit hunit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [MonoidalLinear k C] [IsSpherical C] in
/-- Renaming the row at the bottom of a word. -/
theorem wordHom_eqToHom (V : ι → C) (hV : ∀ a, S.grading.component (d a) (V a)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) {r₁ r₂ r₃ : List (G × ι)} (e : r₁ = r₂)
    (p : wordRow d w r₂ = r₃) (q : wordRow d w r₁ = r₃) :
    eqToHom (congrArg (rowObj S V) e) ≫ wordHom S d V hV w r₂ ≫
        eqToHom (congrArg (rowObj S V) p) =
      wordHom S d V hV w r₁ ≫ eqToHom (congrArg (rowObj S V) q) := by
  subst e
  simp

open SurgeryHQFT.OpenBook.Stages (excursion) in
/-- **The trace of the morphism of a book**, when the excursions before the word return to the
first row and factor through the bent contraction. -/
theorem scalarTrace_bookMap (hnd : IsNonDegenerate C) (hdim : ∀ g, scalarDim k (col S c g) ≠ 0)
    (hV : ∀ a, S.grading.component (d a) (leftObj S c d obj a)) {n : ℕ}
    (l w : List (Fin (n - 1) × Bool)) (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < ((excursion l).map letterCode ++ w.map letterCode).length),
      IsCrossing d r ((excursion l).map letterCode ++ w.map letterCode)[j] (R j) (R (j + 1)))
    (hl : ∀ j (hj : j < ((excursion l).map letterCode).length),
      IsCrossing d r ((excursion l).map letterCode)[j] (R j) (R (j + 1)))
    (hmid : R ((excursion l).map letterCode).length = R 0)
    (hend : R ((excursion l).map letterCode ++ w.map letterCode).length = R 0)
    (hrow : wordRow d w (legs (R 0).blocks) = legs (R 0).blocks)
    {E : _ ⟶ pageObj d r S c obj hobj (R 0) (h 0)}
    (hX : eqToHom (pageObj_congr d r S c obj hobj hmid.symm (h 0) (h _)) ≫
        wordMap d r S c obj hobj ((excursion l).map letterCode) R h hl ≫
          staticMap d r S c obj hobj (R 0) (h 0) =
      pageBend S c d r obj hobj (R 0) (h 0) ≫ E) :
    scalarTrace k (eqToHom (pageObj_congr d r S c obj hobj hend.symm (h 0) (h _)) ≫
        bookMap d r S c obj hobj ((excursion l).map letterCode ++ w.map letterCode) R h hc) =
      staticDims S c d r (R 0) *
          wordDims d r S c ((excursion l).map letterCode ++ w.map letterCode) R *
        (rimDims S c r * scalarTrace k
          (wordHom S d (leftObj S c d obj) hV w (legs (R 0).blocks) ≫
            eqToHom (congrArg (rowObj S (leftObj S c d obj)) hrow))) := by
  let x := (excursion l).map letterCode
  let y := w.map letterCode
  let R₂ : ℕ → Row G ι := fun j => R (x.length + j)
  have hw : ∀ j (hj : j < y.length), IsCrossing d r y[j] (R₂ j) (R₂ (j + 1)) := fun j hj => by
    have := hc (x.length + j) (by rw [List.length_append]; exact Nat.add_lt_add_left hj _)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
    simp only [Nat.add_sub_cancel_left] at this
    exact this
  have e : R (x ++ y).length = R₂ y.length := congrArg R List.length_append
  have hexc : ∀ (L : List (Fin (n - 1) × Bool)), L = excursion l ++ [] →
      ∀ r₁ r₂ (p : wordRow d L r₁ = r₂) (q : r₁ = r₂),
        wordHom S d (leftObj S c d obj) hV L r₁ ≫
            eqToHom (congrArg (rowObj S (leftObj S c d obj)) p) =
          eqToHom (congrArg (rowObj S (leftObj S c d obj)) q) := by
    rintro _ rfl r₁ _ p rfl
    refine (wordHom_excursion d S (leftObj S c d obj) hV l [] r₁).trans ?_
    exact (eqToHom_refl _ _).symm
  have key := scalarTrace_comp_pageBend S c d r obj hobj hunit hdim (h 0)
    (W := eqToHom (pageObj_congr d r S c obj hobj (hend.symm.trans e) (h 0) (h _)) ≫
      wordMap d r S c obj hobj y R₂ (fun _ => h _) hw ≫
        eqToHom (pageObj_congr d r S c obj hobj (show R₂ 0 = R 0 from hmid) (h _) (h 0)))
    (a := staticDims S c d r (R 0) * wordDims d r S c x R) (b := wordDims d r S c y R₂)
    (φ := wordHom S d (leftObj S c d obj) hV w (legs (R 0).blocks) ≫
      eqToHom (congrArg (rowObj S (leftObj S c d obj)) hrow))
    hX ?_ ?_
  · refine Eq.trans ?_ (key.trans ?_)
    · rw [bookMap, wordMap_append S c d r obj hobj x y R R₂ h (fun _ => h _) (fun _ => rfl) hc hl
        hw e rfl]
      simp
      rfl
    · rw [wordDims_append S c d r x y R]
      ring
  · rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, staticMap_pageMap S c d r obj hobj hunit _ (h 0), Linear.comp_smul,
      Linear.comp_smul, wordMap_pageMap d r S c obj hobj hunit hnd hV (excursion l) R h hl,
      Linear.comp_smul, smul_smul, ← Category.assoc,
      whiskerLeft_eqToHom_pageMap S c d r obj hobj hmid.symm (h 0) (h _)]
    simp only [Category.assoc, ← comp_whiskerRight]
    rw [hexc (excursion l) (List.append_nil _).symm _ _ (legs_wordRow d r (excursion l) R hl) (congrArg (fun Q => legs Q.blocks) hmid)]
    simp
    rfl
  · rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc,
      whiskerLeft_eqToHom_pageMap S c d r obj hobj (show R₂ 0 = R 0 from hmid) (h _) (h 0),
      reassoc_of% wordMap_pageMap d r S c obj hobj hunit hnd hV w R₂ (fun _ => h _) hw]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← comp_whiskerRight]
    rw [reassoc_of% whiskerLeft_eqToHom_pageMap S c d r obj hobj (hend.symm.trans e) (h 0) (h _)]
    simp only [← comp_whiskerRight, eqToHom_trans]
    exact congrArg (fun z => wordDims d r S c y R₂ • (pageMap S c d r obj hobj (R 0) (h 0) (𝟙_ C) ≫
      z ▷ farSide S c r ▷ 𝟙_ C))
      (wordHom_eqToHom S d (leftObj S c d obj) hV w
        (congrArg (fun Q => legs Q.blocks) (hend.symm.trans e))
        ((legs_wordRow d r w R₂ hw).trans (congrArg (fun Q => legs Q.blocks) hmid)) hrow)

end DefectTQFT.BookPage

end

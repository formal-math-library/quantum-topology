/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutInduction
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageBendFactors
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticCuts
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticCutsOne

/-!
# The excursions factor through the bent contraction

The excursions at rest and then those of all letters turn the page with all cuts into the page.
So the morphism of these excursions is the bent contraction of the page followed by some
morphism.

## Main results

* `DefectTQFT.BookPage.exists_excursions_eq_pageBend_comp`: the factorisation.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (scalarDim)
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Absorbs)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (allLetters excursion)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (r : Rim G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hnd : IsNonDegenerate C)
  (hdim : ∀ g, scalarDim k (col S c g) ≠ 0)

include hunit hnd

/-- The excursions at rest and of all letters turn the page with all cuts into the page. -/
theorem excursions_absorb {n : ℕ} (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j))
    (hlen : (R 0).blocks.length = n)
    (hl : ∀ j (hj : j < ((excursion (allLetters n)).map letterCode).length),
      IsCrossing d r ((excursion (allLetters n)).map letterCode)[j] (R j) (R (j + 1))) :
    Absorbs (𝟙_ C) (cutPage S c (coevCut S c) d r obj hobj allCuts (R 0) (h 0))
      (pageRun d r S c obj hobj (R 0) (h 0))
      (eqToHom (pageObj_congr d r S c obj hobj
          (excursion_row_length (allLetters n) R h hl).symm (h 0) (h _)) ≫
        wordMap d r S c obj hobj ((excursion (allLetters n)).map letterCode) R h hl ≫
          staticMap d r S c obj hobj (R 0) (h 0)) := by
  have hloop : ∀ g, ∃ a : k, η_ (col S c g) ((col S c g)ᘁ : C) ≫ leftEv (col S c g) =
      a • 𝟙 (𝟙_ C) := fun g => ⟨_, loop_eq_scalarDim hunit _⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have key : ∀ (L : List (ℕ × Bool)), L = [] → ∀
        (hc : ∀ j (hj : j < L.length), IsCrossing d r L[j] (R j) (R (j + 1)))
        (e : R L.length = R 0),
        eqToHom (pageObj_congr d r S c obj hobj e.symm (h 0) (h _)) ≫
            wordMap d r S c obj hobj L R h hc ≫ staticMap d r S c obj hobj (R 0) (h 0) =
          staticMap d r S c obj hobj (R 0) (h 0) := by
      rintro _ rfl hc e
      simp [wordMap]
    rw [key _ (by rw [excursion_allLetters, show n - 1 = 0 by omega]; rfl) hl
      (excursion_row_length _ R h hl)]
    have A : Absorbs (𝟙_ C) (cutPage S c (coevCut S c) d r obj hobj allCuts (R 0) (h 0))
        (cutPage S c (coevCut S c) d r obj hobj noCuts (R 0) (h 0))
        (staticMap d r S c obj hobj (R 0) (h 0)) := by
      generalize h 0 = h₀
      generalize R 0 = R₀ at hlen h₀ ⊢
      obtain ⟨_ | ⟨s, _ | ⟨t, l⟩⟩, last⟩ := R₀
      · exact staticMap_absorbs_zero S c hloop (coevCut S c) d r obj hobj allCuts h₀
      · exact staticMap_absorbs_one S c hloop (coevCut S c) obj hobj h₀ allCuts
      · simp only [List.length_cons] at hlen; omega
    exact A.trans_id (cutPage_absorbs_pageRun S c (coevCut S c) d r obj hobj (R 0) (h 0))
  · have A := staticMap_absorbs_of_two S c hloop (coevCut S c) d r obj hobj allCuts (R 0) (h 0)
      (hlen ▸ hn)
    have e : cutPage S c (coevCut S c) d r obj hobj
        (Cuts.clearLast (R 0).blocks.length { allCuts with corner := false }) (R 0) (h 0) =
          cutPage S c (coevCut S c) d r obj hobj (wordCuts n 0) (R 0) (h 0) := by
      refine cutPage_congr S c (coevCut S c) d r obj hobj (R 0) (h 0) rfl rfl ?_ fun j hj => ?_
      · simp [Cuts.clearLast, allCuts, wordCuts, hlen]; omega
      · rw [hlen] at hj ⊢
        simp [Cuts.clearLast, allCuts, wordCuts, hj]
        rw [← decide_not, decide_eq_decide]
        omega
    rw [e] at A
    exact (A.trans (excursion_wordMap_absorbs S c (coevCut S c) d r obj hobj hnd hloop hn R h hlen
      hl)).congr rfl rfl (by simp)

include hdim in
/-- **The excursions factor through the bent contraction.** -/
theorem exists_excursions_eq_pageBend_comp {n : ℕ} (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j))
    (hlen : (R 0).blocks.length = n)
    (hl : ∀ j (hj : j < ((excursion (allLetters n)).map letterCode).length),
      IsCrossing d r ((excursion (allLetters n)).map letterCode)[j] (R j) (R (j + 1))) :
    ∃ E, eqToHom (pageObj_congr d r S c obj hobj
          (excursion_row_length (allLetters n) R h hl).symm (h 0) (h _)) ≫
        wordMap d r S c obj hobj ((excursion (allLetters n)).map letterCode) R h hl ≫
          staticMap d r S c obj hobj (R 0) (h 0) =
      pageBend S c d r obj hobj (R 0) (h 0) ≫ E :=
  exists_eq_pageBend_comp S c d r obj hobj hunit hdim (R 0) (h 0)
    (excursions_absorb S c d r obj hobj hunit hnd R h hlen hl)

end DefectTQFT.BookPage

end

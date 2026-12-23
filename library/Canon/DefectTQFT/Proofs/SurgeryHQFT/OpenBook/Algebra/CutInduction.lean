/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.BookMap
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowCrossInjective
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Cover

/-!
# The excursions of all letters absorb the cuts of a page

With the first row as the bottom stage, the excursions of the letters at `0`, `1` and so on each
absorb the cuts of the edges that their crossings remove.  All of them together turn the page with
the cuts that the excursions at rest leave into the page.

## Main results

* `DefectTQFT.BookPage.excursion_wordMap_absorbs`: the excursions of all letters.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Absorbs)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (allLetters excursion)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

section Rows

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G) (r : Rim G)

/-- A crossing keeps the number of slots. -/
theorem length_crossBlocks (last bg : G) : ∀ (i : ℕ) (l : List (Block G ι)),
    (crossBlocks d i l last bg).1.length = l.length
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, [_, _] => rfl
  | 0, _ :: _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: l => congrArg (· + 1) (length_crossBlocks last bg i l)

/-- The excursions of the letters from `i` on, `m` of them. -/
def letterRuns : ℕ → ℕ → List (ℕ × Bool)
  | _, 0 => []
  | i, m + 1 => (i, true) :: (i, false) :: (i, false) :: (i, true) :: letterRuns (i + 1) m

/-- The excursions of all letters are those of the letters from the first on. -/
theorem excursion_allLetters (n : ℕ) :
    (excursion (allLetters n)).map letterCode = letterRuns 0 (n - 1) := by
  let four : ℕ → List (ℕ × Bool) := fun i => [(i, true), (i, false), (i, false), (i, true)]
  have key : ∀ i m, letterRuns i m = (List.range' i m).flatMap four := by
    intro i m
    induction m generalizing i with
    | zero => rfl
    | succ m ih => simp [letterRuns, List.range'_succ, four, ih]
  rw [key, ← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp [excursion, allLetters, List.map_flatMap, List.flatMap_assoc, four, letterCode]

end Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (κ : ∀ g, EdgeCut S (col S c g)) (d : ι → G) (r : Rim G) (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a)) (hnd : IsNonDegenerate C)
  (hdim : ∀ g, ∃ a : k, η_ (col S c g) ((col S c g)ᘁ : C) ≫ leftEv (col S c g) = a • 𝟙 (𝟙_ C))

omit [MonoidalLinear k C] [IsSpherical C] in
/-- A factorisation on a page moved along an equation of rows. -/
theorem absorbs_row {F F' : Cuts} {R R' : Row G ι} (e : R = R') (h : IsRow d r R)
    (h' : IsRow d r R') {g : pageObj d r S c obj hobj R h ⟶ pageObj d r S c obj hobj R h}
    (A : Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F R h) (cutPage S c κ d r obj hobj F' R h) g) :
    Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F R' h') (cutPage S c κ d r obj hobj F' R' h')
      (eqToHom (pageObj_congr d r S c obj hobj e.symm h' h) ≫ g ≫
        eqToHom (pageObj_congr d r S c obj hobj e h h')) := by
  subst e
  exact A.congr rfl rfl (by simp)

include hnd hdim

/-- A crossing undone and made again absorbs cuts of a page. -/
theorem inverseLetters_absorbs {i : ℕ} (F : Cuts) {R₀ R₁ R₂ : Row G ι} (h₀ : IsRow d r R₀)
    (h₁ : IsRow d r R₁) (h₂ : IsRow d r R₂) (hlen : i + 1 < R₀.blocks.length)
    (e₀ : IsCrossing d r (i, true) R₀ R₁) (e₁ : IsCrossing d r (i, false) R₁ R₂) :
    ∃ e : R₂ = R₀, Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F R₀ h₀)
      (cutPage S c κ d r obj hobj (F.clearInverse i) R₀ h₀)
      (eqToHom (pageObj_congr d r S c obj hobj e.symm h₀ h₂) ≫
        letterMap d r S c obj hobj (i, false) R₁ R₂ h₁ h₂ e₁ ≫
          letterMap d r S c obj hobj (i, true) R₀ R₁ h₀ h₁ e₀) := by
  obtain rfl : R₀ = Row.cross d r i R₁ := e₀
  obtain rfl : R₂ = Row.cross d r i R₁ := e₁
  refine ⟨rfl, ?_⟩
  have hl : i + 1 < R₁.blocks.length := by
    rwa [Row.cross, length_crossBlocks] at hlen
  exact ((inverseRow_absorbs S c κ d r obj hobj hnd hdim (𝟙_ C) i r.bw r.wt R₁.last R₁.blocks
    h₁.2 hl F).cons _).congr rfl rfl (by
      simp only [letterMap, crossPage, crossPageBack, MonoidalCategory.whiskerLeft_comp,
        eqToHom_refl]
      erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
      exact (Category.id_comp _).symm)

/-- A crossing made and undone absorbs cuts of a page. -/
theorem directLetters_absorbs {i : ℕ} (F : Cuts) {R₂ R₃ R₄ : Row G ι} (h₂ : IsRow d r R₂)
    (h₃ : IsRow d r R₃) (h₄ : IsRow d r R₄) (hlen : i + 1 < R₂.blocks.length)
    (e₂ : IsCrossing d r (i, false) R₂ R₃) (e₃ : IsCrossing d r (i, true) R₃ R₄) :
    ∃ e : R₄ = R₂, Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj (F.clearInverse i) R₂ h₂)
      (cutPage S c κ d r obj hobj ((F.clearInverse i).clearDirect i) R₂ h₂)
      (eqToHom (pageObj_congr d r S c obj hobj e.symm h₂ h₄) ≫
        letterMap d r S c obj hobj (i, true) R₃ R₄ h₃ h₄ e₃ ≫
          letterMap d r S c obj hobj (i, false) R₂ R₃ h₂ h₃ e₂) := by
  obtain rfl : R₃ = Row.cross d r i R₂ := e₂
  obtain rfl : R₄ = R₂ := (h₂.cross_injective h₄ e₃).symm
  refine ⟨rfl, ?_⟩
  exact ((directRow_absorbs S c κ d r obj hobj hnd hdim (𝟙_ C) i r.bw r.wt R₄.last R₄.blocks
    h₂.2 hlen F).cons _).congr rfl rfl (by
      simp only [letterMap, crossPage, crossPageBack, MonoidalCategory.whiskerLeft_comp,
        eqToHom_refl]
      erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
      exact (Category.id_comp _).symm)

/-- The excursions of the letters from `i` on absorb their cuts. -/
theorem letterRuns_absorbs {n : ℕ} : ∀ (m i : ℕ) (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < (letterRuns i m).length),
      IsCrossing d r (letterRuns i m)[j] (R j) (R (j + 1))),
    (R 0).blocks.length = n → i + m < n →
    ∃ e : R (letterRuns i m).length = R 0,
      Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj (wordCuts n i) (R 0) (h 0))
        (cutPage S c κ d r obj hobj (wordCuts n (i + m)) (R 0) (h 0))
        (eqToHom (pageObj_congr d r S c obj hobj e.symm (h 0) (h _)) ≫
          wordMap d r S c obj hobj (letterRuns i m) R h hc)
  | 0, i, R, h, _, _, _ => by
    refine ⟨rfl, ?_⟩
    refine (Run.Absorbs.refl _
      (obj_cutPage S c κ d r obj hobj (wordCuts n i) (R 0) (h 0) _).symm).congr rfl rfl ?_
    simp [letterRuns, wordMap]
    rfl
  | m + 1, i, R, h, hc, hn, him => by
    have hlen : i + 1 < (R 0).blocks.length := by omega
    obtain ⟨e₂, A₁⟩ := inverseLetters_absorbs S c κ d r obj hobj hnd hdim (wordCuts n i) (h 0)
      (h 1) (h 2) hlen (hc 0 (by simp [letterRuns])) (hc 1 (by simp [letterRuns]))
    obtain ⟨e₄, A₂⟩ := directLetters_absorbs S c κ d r obj hobj hnd hdim (wordCuts n i) (h 2)
      (h 3) (h 4) (e₂ ▸ hlen) (hc 2 (by simp [letterRuns])) (hc 3 (by simp [letterRuns]))
    rw [wordCuts_step] at A₂
    obtain ⟨e, A₃⟩ := letterRuns_absorbs (n := n) m (i + 1) (fun j => R (j + 4)) (fun _ => h _)
      (fun j hj => hc (j + 4) (by simpa [letterRuns] using hj))
      ((congrArg (fun Q => Q.blocks.length) (e₄.trans e₂)).trans hn) (by omega)
    refine ⟨e.trans (e₄.trans e₂), ?_⟩
    have A₂' := absorbs_row S c κ d r obj hobj e₂ (h 2) (h 0) A₂
    have A₃' := absorbs_row S c κ d r obj hobj (e₄.trans e₂) (h 4) (h 0) A₃
    rw [show i + 1 + m = i + (m + 1) by omega] at A₃'
    refine (A₁.trans (A₂'.trans A₃')).congr rfl rfl ?_
    simp [letterRuns, wordMap, Category.assoc]

/-- **The excursions of all letters absorb the cuts that the excursions at rest leave.** -/
theorem excursion_wordMap_absorbs {n : ℕ} (hn : 2 ≤ n) (R : ℕ → Row G ι)
    (h : ∀ j, IsRow d r (R j)) (hlen : (R 0).blocks.length = n)
    (hc : ∀ j (hj : j < ((excursion (allLetters n)).map letterCode).length),
      IsCrossing d r ((excursion (allLetters n)).map letterCode)[j] (R j) (R (j + 1))) :
    Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj (wordCuts n 0) (R 0) (h 0))
      (pageRun d r S c obj hobj (R 0) (h 0))
      (eqToHom (pageObj_congr d r S c obj hobj
          (excursion_row_length (allLetters n) R h hc).symm (h 0) (h _)) ≫
        wordMap d r S c obj hobj ((excursion (allLetters n)).map letterCode) R h hc) := by
  have key : ∀ (L : List (ℕ × Bool)) (hL : L = letterRuns 0 (n - 1))
      (hc : ∀ j (hj : j < L.length), IsCrossing d r L[j] (R j) (R (j + 1)))
      (e : R L.length = R 0),
      Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj (wordCuts n 0) (R 0) (h 0))
        (cutPage S c κ d r obj hobj (wordCuts n (0 + (n - 1))) (R 0) (h 0))
        (eqToHom (pageObj_congr d r S c obj hobj e.symm (h 0) (h _)) ≫
          wordMap d r S c obj hobj L R h hc) := by
    rintro _ rfl hc e
    obtain ⟨_, A⟩ := letterRuns_absorbs S c κ d r obj hobj hnd hdim (n - 1) 0 R h hc hlen
      (by omega)
    exact A
  have A := key _ (excursion_allLetters n) hc (excursion_row_length _ R h hc)
  rw [Nat.zero_add, wordCuts_last hn] at A
  exact A.trans_id (cutPage_absorbs_pageRun S c κ d r obj hobj (R 0) (h 0))

end DefectTQFT.BookPage

end

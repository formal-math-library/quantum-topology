/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookFactor
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookLetterDims
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookStaticDims
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageTrace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowCrossInjective
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue

/-!
# The trace of the morphism of an open book

With the first row labelled by a presentation the trace of the morphism of its book on the objects
of the page is the factor of the flips and the rim times the coloured trace of the word.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.rimDims_rowEdge`: the sides of the rim.
* `Presentation.scalarTrace_book`: the trace.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage Stages
open PivotalCategoryB (scalarDim scalarTrace)
open ReshetikhinTuraev (Component)

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h)
  {k : Type w''} [Field k] {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [RightRigidCategory C'] [PivotalCategoryB C']
  (S : BraidedGCrossed k G C') (c : ∀ g, (S.grading.component g).FullSubcategory)
  {ρ : PathDegree M G} (hρ : P.IsRowLabelled ρ t d)

/-- The first and the last row are the first row of the book. -/
theorem stageRow_ends :
    P.stageRow hh ρ 0 = rowOf (Component.mk w) (P.rowEdge hh ρ) ∧
      P.stageRow hh ρ (bookWord w).length = P.stageRow hh ρ 0 := by
  have h₀ : P.stageRow hh ρ 0 = rowOf (Component.mk w) (P.rowEdge hh ρ) := by
    rw [stageRow, Nat.zero_min, P.stageEdge_zero, (stageLab_ends w).1]
  refine ⟨h₀, ?_⟩
  rw [h₀, stageRow, min_self, P.stageEdge_length, (stageLab_ends w).2]

include hρ

omit [MonoidalPreadditive C'] in
/-- **The sides of the rim.** -/
theorem rimDims_rowEdge :
    rimDims S c (rimOf (P.rowEdge hh ρ)) = ∏ j, colourDim (k := k) c (P.bindingDegree ρ (.inl j)) :=
  by
  rw [P.rimOf_rowEdge hh hρ, Fin.prod_univ_six]
  simp only [rimDims, colourDim]
  rw [hρ.rim 0 (by decide), hρ.rim 1 (by decide), hρ.rim 2 (by decide), hρ.rim 3 (by decide),
    hρ.rim 4 (by decide)]
  ring

omit [MonoidalPreadditive C'] in
/-- **The factor of the book** is the loops of the excursions at rest and of the word times the
sides of the rim. -/
theorem bookFactor_eq :
    P.bookFactor hh ρ (colourDim (k := k) c) =
      staticDims S c d (rimOf (P.rowEdge hh ρ)) (P.stageRow hh ρ 0) *
          wordDims d (rimOf (P.rowEdge hh ρ)) S c ((bookWord w).map letterCode)
            (P.stageRow hh ρ) *
        rimDims S c (rimOf (P.rowEdge hh ρ)) := by
  have hstatic : ∏ m : Fin (staticFlips n).length, P.lowerDim hh S c ρ m.val =
      staticDims S c d (rimOf (P.rowEdge hh ρ)) (P.stageRow hh ρ 0) := by
    rw [(P.stageRow_ends hh).1, ← P.prod_staticDims hh S c hρ]
    exact Finset.prod_congr rfl fun m _ => dif_pos (m.isLt.trans_le length_staticFlips_le)
  rw [bookFactor, ← hstatic, ← P.prod_lowerDim hh S c hρ, ← P.rimDims_rowEdge hh S c hρ]
  refine congrArg (· * _) ?_
  refine (((bookLayering w).withHeights hh).prod_lowerDiagDegree P.isBookMap_bookMap ρ
    (P.isGlued_system hh rfl) (colourDim (k := k) c)).symm.trans ?_
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [lowerDim, dif_pos (show m.val < (bookFlips w).length from m.isLt)]
  rfl

omit [MonoidalPreadditive C'] in
/-- The word carries the legs of the first row to themselves. -/
theorem wordRow_legs (ht : wordRow d w (slotRow w t) = slotRow w t) :
    wordRow d w (legs (P.stageRow hh ρ 0).blocks) = legs (P.stageRow hh ρ 0).blocks := by
  rw [(P.stageRow_ends hh).1, P.legs_bookRow hh hρ, ht]

theorem isCrossing_excursion_append (j : ℕ)
    (hj : j < ((excursion (allLetters n)).map letterCode ++ w.map letterCode).length) :
    IsCrossing d (rimOf (P.rowEdge hh ρ))
      ((excursion (allLetters n)).map letterCode ++ w.map letterCode)[j]
      (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1)) := by
  simp only [← List.map_append] at hj ⊢
  exact P.isCrossing_stageRow hh hρ j hj

theorem isCrossing_excursion (j : ℕ)
    (hj : j < ((excursion (allLetters n)).map letterCode).length) :
    IsCrossing d (rimOf (P.rowEdge hh ρ)) ((excursion (allLetters n)).map letterCode)[j]
      (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1)) := by
  have := P.isCrossing_excursion_append hh hρ j
    (by rw [List.length_append]; exact Nat.lt_add_right _ hj)
  rwa [List.getElem_append_left hj] at this

/-- The rows after the excursions and after the whole word are the first one. -/
theorem stageRow_returns :
    P.stageRow hh ρ ((excursion (allLetters n)).map letterCode).length = P.stageRow hh ρ 0 ∧
      P.stageRow hh ρ ((excursion (allLetters n)).map letterCode ++ w.map letterCode).length =
        P.stageRow hh ρ 0 := by
  refine ⟨excursion_row_length (allLetters n) _ (P.isRow_stageRow hh hρ)
    (P.isCrossing_excursion hh hρ), ?_⟩
  rw [← List.map_append, List.length_map]
  exact (P.stageRow_ends hh).2

variable [MonoidalLinear k C'] [IsSpherical C']

/-- **The trace of the morphism of the book.** -/
theorem scalarTrace_book (hunit : Function.Bijective (algebraMap k (End (𝟙_ C'))))
    (hnd : IsNonDegenerate C') (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (obj : Component w → C') (hobj : ∀ a, S.grading.component 1 (obj a))
    (ht : wordRow d w (slotRow w t) = slotRow w t)
    {E' : _ ⟶ pageObj d (rimOf (P.rowEdge hh ρ)) S c obj hobj (P.stageRow hh ρ 0)
      (P.isRow_stageRow hh hρ 0)}
    (hX : eqToHom (pageObj_congr d _ S c obj hobj (P.stageRow_returns hh hρ).1.symm
          (P.isRow_stageRow hh hρ 0)
          (P.isRow_stageRow hh hρ _)) ≫
        wordMap d _ S c obj hobj ((excursion (allLetters n)).map letterCode) (P.stageRow hh ρ)
            (P.isRow_stageRow hh hρ) (P.isCrossing_excursion hh hρ) ≫
          staticMap d _ S c obj hobj (P.stageRow hh ρ 0) (P.isRow_stageRow hh hρ 0) =
      pageBend S c d _ obj hobj (P.stageRow hh ρ 0) (P.isRow_stageRow hh hρ 0) ≫ E') :
    scalarTrace k (eqToHom (pageObj_congr d _ S c obj hobj (P.stageRow_returns hh hρ).2.symm
          (P.isRow_stageRow hh hρ 0)
          (P.isRow_stageRow hh hρ _)) ≫
        BookPage.bookMap d (rimOf (P.rowEdge hh ρ)) S c obj hobj
          ((excursion (allLetters n)).map letterCode ++ w.map letterCode) (P.stageRow hh ρ)
          (P.isRow_stageRow hh hρ) (P.isCrossing_excursion_append hh hρ)) =
      P.bookFactor hh ρ (colourDim (k := k) c) *
        colouredBraidTrace S w t d (leftObj S c d obj) (leftObj_mem S c d obj hobj) ht := by
  rw [scalarTrace_bookMap S c d _ obj hobj hunit hnd hdim (leftObj_mem S c d obj hobj)
      (allLetters n) w (P.stageRow hh ρ) (P.isRow_stageRow hh hρ)
      (P.isCrossing_excursion_append hh hρ) (P.isCrossing_excursion hh hρ)
      (P.stageRow_returns hh hρ).1 (P.stageRow_returns hh hρ).2 (P.wordRow_legs hh hρ ht) hX,
    P.bookFactor_eq hh S c hρ, show (bookWord w).map letterCode =
      (excursion (allLetters n)).map letterCode ++ w.map letterCode from List.map_append]
  have key : ∀ {r₁ r₂ : List (G × Component w)} (_ : r₁ = r₂) (p : wordRow d w r₁ = r₁)
      (q : wordRow d w r₂ = r₂),
      scalarTrace k (wordHom S d (leftObj S c d obj) (leftObj_mem S c d obj hobj) w r₁ ≫
          eqToHom (congrArg (rowObj S (leftObj S c d obj)) p)) =
        scalarTrace k (wordHom S d (leftObj S c d obj) (leftObj_mem S c d obj hobj) w r₂ ≫
          eqToHom (congrArg (rowObj S (leftObj S c d obj)) q)) := by
    rintro _ _ rfl p q; rfl
  rw [key (by rw [(P.stageRow_ends hh).1, P.legs_bookRow hh hρ]) (P.wordRow_legs hh hρ ht) ht]
  simp only [colouredBraidTrace]
  ring

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end

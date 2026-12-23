/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookStrands

/-!
# The words of the stages of a book

A stage of a book is described twice: by a row of strands of triangles and slits, and by the
objects of the page of its row of degrees.  The strands in the order of the picture have the
objects of the page in that order.  During a letter the row of strands has, where its window has
the row before or after the crossing, the objects of the page before or after it, so the rows at
the two ends of a letter of a book are the pages of the stages before and after it.

## Main definitions

* `DefectTQFT.BookPage.pageStrands`: the strands of a page in the order of the sweep.

## Main results

* `DefectTQFT.BookPage.IsEdgeDegree.pageLabels_rowOf`, `blockList_pageLabels_rowOf`: the page of
  a row of triangles.
* `DefectTQFT.BookPage.map_signedObj_pageRow_start`, `map_signedObj_pageRow_end`: the rows of a
  window with the row before and after its crossing.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.map_signedObj_strandFactor_ends`: the rows at the
  two ends of a letter.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open DefectTQFT.BookPicture (Strand startRow letterRow windowStart windowEnd)
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open scoped Manifold ContDiff

noncomputable section

universe w'' w' v' v u

namespace DefectTQFT.BookPage

variable {k : Type w''} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {c : ∀ g, (S.grading.component g).FullSubcategory}
  {d : ι → G} {obj : ι → C} {hobj : ∀ a, S.grading.component 1 (obj a)} {r : Rim G}
  {n : ℕ}

omit [PivotalCategoryB C] in
/-- The row of a window before and after its crossing is the rest of the page. -/
theorem restLabels_windowAtRest : ∀ (i : ℕ) (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l) (hi : i + 1 < l.length),
    let win := windowAtRest c obj hobj i pre u ut last l h hi
    pre ++ restLabels S c obj hobj u ut l h =
        win.pre ++ (windowStart.map (win.label c obj hobj) ++ win.post) ∧
      pre ++ restLabels S c obj hobj u ut (crossBlocks d i l last r.bg).1 h.crossBlocks =
        win.pre ++ (windowEnd.map (win.label c obj hobj) ++ win.post)
  | 0, _, _, _, _, [_, _], _, _ => ⟨rfl, rfl⟩
  | 0, _, _, _, _, _ :: _ :: _ :: _, _, _ => ⟨rfl, rfl⟩
  | i + 1, pre, _, _, _, _ :: l, h, hi =>
    ⟨(List.append_assoc pre (frontLabels S c obj hobj h) _).symm.trans
        (restLabels_windowAtRest i _ _ _ _ l h.2.2.2 (Nat.lt_of_succ_lt_succ hi)).1,
      (List.append_assoc pre (frontLabels S c obj hobj h) _).symm.trans
        (restLabels_windowAtRest i _ _ _ _ l h.2.2.2 (Nat.lt_of_succ_lt_succ hi)).2⟩
  | 0, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | 0, _, _, _, _, [_], _, hi => absurd hi (Nat.lt_irrefl _)
  | _ + 1, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)

/-! ### The rows of a letter -/

section Letter

variable [RightRigidCategory (S.grading.component 1).FullSubcategory]
  (a : Fin (n - 1) × Bool) (s : Fin 10) {R R' : Row G ι} (h : IsRow d r R) (h' : IsRow d r R')
  (hi : a.1.val + 1 < R.blocks.length)
  {E : Strand → List ((S.grading.component 1).FullSubcategory × Bool)}
  (hE : ∀ y, (E y).map signedObj =
    ((windowAt c obj hobj a.1.val R h hi).labels c obj hobj y).map (labelObj S))
  {f : PageStrand n → (S.grading.component 1).FullSubcategory × Bool}
  (hf : ∀ y ∈ pictureRow (windowStep a.2 s), (expandStrand a s y).map f = E y)

include hE hf

omit [PivotalCategoryB C] in
/-- The factors of a row of a window are the objects of the labels of its entries. -/
theorem map_signedObj_pageRow {W : List Strand}
    (hW : ∀ y ∈ W, y ∈ pictureRow (windowStep a.2 s)) :
    ((pageRow a s W).map f).map signedObj =
      (flatMap' ((windowAt c obj hobj a.1.val R h hi).labels c obj hobj) W).map (labelObj S) := by
  simp only [flatMap', List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun y hy => ?_)
  rw [hf y (hW y hy), hE y]

omit [PivotalCategoryB C] in
/-- **Where the window has the row before its crossing** the factors of the strands are the
objects of the page in the order of the picture. -/
theorem map_signedObj_pageRow_start (hs : windowStep a.2 s = 0) :
    ((pageRow a s (pictureRow (windowStep a.2 s))).map f).map signedObj =
      (blockList S (pageLabels S c d obj hobj r R h)).map (labelObj S) := by
  rw [map_signedObj_pageRow a s h hi hE hf fun y hy => hy, hs,
    show pictureRow 0 = startRow from rfl]
  refine congrArg _ ((flatMap_startRow S c obj hobj _ _ _).trans (congrArg (blockList S) ?_))
  exact (restLabels_windowAtRest a.1.val [(0, riseColour S c h.1)] _ _ _ _ h.2 hi).1.symm

omit [PivotalCategoryB C] in
/-- **Where it has the row after its crossing** they are those of the crossed page. -/
theorem map_signedObj_pageRow_end (hs : windowStep a.2 s = 9)
    (e : R' = Row.cross d r a.1.val R) :
    ((pageRow a s (pictureRow (windowStep a.2 s))).map f).map signedObj =
      (blockList S (pageLabels S c d obj hobj r R' h')).map (labelObj S) := by
  subst e
  rw [map_signedObj_pageRow a s h hi hE hf fun y hy => hy, hs,
    show pictureRow 9 = letterRow 8 from rfl]
  refine congrArg _ ((flatMap_letterRow S c obj hobj _ _ _).trans (congrArg (blockList S) ?_))
  exact (restLabels_windowAtRest a.1.val [(0, riseColour S c h.1)] _ _ _ _ h.2 hi).2.symm

end Letter

/-! ### The page of a row of triangles -/

/-- The strands of a page in the order of the sweep. -/
def pageStrands (n : ℕ) : List (PageStrand n) :=
  .inl (number n (.inr (.inr false))) :: .inl (number n (.inr (.inl (0, false)))) ::
    .inl (number n (.inr (.inl (0, true)))) :: ((List.finRange n).flatMap backStrands ++
      [.inl (number n (.inr (.inr true)))])

section Row

variable {lab : Fin n → ι} {D : Index n → Fin 3 → Fin 3 → G} {R : Row G ι}

attribute [local instance] TensorCat.Grading.componentRigid

/-- **The page of a row of triangles** has the labels of its strands in the order of the sweep. -/
theorem IsEdgeDegree.pageLabels_rowOf (hD : IsEdgeDegree d lab D) (hr : r = rimOf D)
    (hR : R = rowOf lab D) (h : IsRow d r R) :
    pageLabels S c d obj hobj r R h = (pageStrands n).map (rowLabel S c hobj hD) := by
  subst hr hR
  obtain ⟨hg, hm, hmt⟩ := hD.next_drop (q := 0) (Nat.zero_le n)
  refine (congrArg₂ (fun g l => (0, riseColour S c h.1) :: (g ++ l))
    (hD.gapLabels_eq (hobj := hobj) 0 h.2.gap_eq h.2.top_eq hm hg hD.gap_zero.symm rfl hmt)
    (hD.tailLabels_eq _ 0 (Nat.zero_le n) List.drop_zero.symm _ _ h.2)).trans ?_
  simp only [pageStrands, List.drop_zero, List.map_cons, List.map_append, List.map_nil,
    List.cons_append, List.nil_append, rowLabel, pageBlock, rowObject, Equiv.symm_apply_apply,
    isUpperIndex, cond_false]
  rw [riseColour_eq_signedObj h.1 (hD.trans (.inr (.inr false)))
    (b := rowClockwise (.inr (.inr false))) rfl rfl rfl rfl]

/-- **The page in the order of the picture**: the bottom fan, the slits and the top fan. -/
theorem IsEdgeDegree.blockList_pageLabels_rowOf (hD : IsEdgeDegree d lab D) (hr : r = rimOf D)
    (hR : R = rowOf lab D) (h : IsRow d r R) :
    blockList S (pageLabels S c d obj hobj r R h) =
      (((Sum.inr (.inr false) : Index n) :: .inr (.inl (0, false)) ::
          (List.finRange n).flatMap fun m => [.inl (m, false), .inr (.inl (m.succ, false))]).map
            (Sum.inl ∘ number n) ++
        ((List.finRange n).map Sum.inr ++
          (((Sum.inr (.inl (0, true)) : Index n) ::
            (List.finRange n).flatMap fun m => [.inl (m, true), .inr (.inl (m.succ, true))]) ++
              [(Sum.inr (.inr true) : Index n)]).map (Sum.inl ∘ number n))).map
        (rowLabel S c hobj hD) := by
  rw [hD.pageLabels_rowOf hr hR h]
  simp [blockList, pageStrands, backStrands, rowLabel, pageBlock, isUpperIndex, labelDepth,
    List.filter_flatMap, List.map_flatMap, Function.comp_def,
    ← List.map_eq_flatMap]

end Row

end DefectTQFT.BookPage

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage TetraSystem
open ReshetikhinTuraev (Component)

attribute [local instance] TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  {j : ℕ} (hj : j < (bookWord w).length)
  (sl : Fin n → (S.grading.component 1).FullSubcategory × Bool)
  (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
    e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
      ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)
  (hρ : P.IsRowLabelled ρ t d) {obj : Component w → C}
  {hobj : ∀ a, S.grading.component 1 (obj a)}
  (hsl : ∀ i, signedObj (sl i) = ⟨obj (stageLab w j i), hobj _⟩)

include hfix hsl

/-- **The rows at the two ends of a letter** have the objects of the pages of the stages before
and after it, in the order of the picture. -/
theorem map_signedObj_strandFactor_ends :
    ((pageRow (bookWord w)[j] 0 (pictureRow (windowStep (bookWord w)[j].2 0))).map
          (P.strandFactor hh ρ hB he S c hj sl 0)).map signedObj =
        (blockList S (pageLabels S c d obj hobj (rimOf (P.rowEdge hh ρ)) (P.stageRow hh ρ j)
          (P.isRow_stageRow hh hρ j))).map (BookPage.labelObj S) ∧
      ((pageRow (bookWord w)[j] 9 (pictureRow (windowStep (bookWord w)[j].2 9))).map
          (P.strandFactor hh ρ hB he S c hj sl 9)).map signedObj =
        (blockList S (pageLabels S c d obj hobj (rimOf (P.rowEdge hh ρ)) (P.stageRow hh ρ (j + 1))
          (P.isRow_stageRow hh hρ (j + 1)))).map (BookPage.labelObj S) := by
  have hlen : ∀ i, (P.stageRow hh ρ i).blocks.length = n := fun i => List.length_ofFn
  have hcr := P.isCrossing_stageRow hh hρ j (by simpa using hj)
  rw [List.getElem_map] at hcr
  have hf : ∀ m, ∀ y ∈ pictureRow (windowStep (bookWord w)[j].2 m),
      (expandStrand (bookWord w)[j] m y).map (P.strandFactor hh ρ hB he S c hj sl m) =
        P.windowFactors hh ρ hB he S c hj sl y :=
    fun m y hy => P.map_strandFactor hh hB he S c hj sl hfix hρ m hy
  cases hb : (bookWord w)[j].2 with
  | false =>
    rw [hb] at hcr
    have hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ j).blocks.length := by
      rw [hlen]; omega
    have hE := P.signedObj_windowFactors hh hB he S c hj sl hfix hρ hsl hb hi
    refine ⟨?_, ?_⟩
    · rw [← hb]
      exact map_signedObj_pageRow_start _ _ _ hi hE (hf 0) (by rw [hb]; rfl)
    · rw [← hb]
      exact map_signedObj_pageRow_end _ _ _ _ hi hE (hf 9) (by rw [hb]; rfl) hcr
  | true =>
    rw [hb] at hcr
    have hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ (j + 1)).blocks.length := by
      rw [hlen]; omega
    have hE := P.signedObj_windowFactors_back hh hB he S c hj sl hfix hρ hsl hb hi
    refine ⟨?_, ?_⟩
    · rw [← hb]
      exact map_signedObj_pageRow_end _ _ _ _ hi hE (hf 0) (by rw [hb]; rfl) hcr
    · rw [← hb]
      exact map_signedObj_pageRow_start _ _ _ hi hE (hf 9) (by rw [hb]; rfl)

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookRow
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookSlits
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.FlipDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowWindow
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Prefix
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The rows of the stages of an open book

Before every letter of the word of an open book the degrees of the sides of the triangles are
those of a row, the slots renamed by the letters before it.  Neighbouring rows differ by the
crossing of the letter, the tetrahedra of its nine flips have the degrees of that crossing, and
the rows before the first letter and after the last are the first row.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.flipDegree`: the degrees at a flip.
* `Presentation.stageEdge`, `stageLab`, `stageRow`: the rows.

## Main results

* `Presentation.isCrossing_stageRow`: neighbouring rows.
* `Presentation.flipDegree_crossing`, `flipDegree_crossingBack`: the tetrahedra of the letters.
* `Presentation.stageEdge_zero`, `stageEdge_length`: the two ends.
-/

open Set
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open BookPage Stages
open Model (Vertex rename)
open ReshetikhinTuraev (Component)
open Braid.BraidGroup (adjSwap)

namespace Stages

variable {n : ℕ}

/-- The renumbering by two words in turn. -/
theorem wordIndex_append : ∀ p q : List (Fin (n - 1) × Bool),
    wordIndex (p ++ q) = wordIndex q * wordIndex p
  | [], q => (mul_one _).symm
  | a :: p, q => by rw [List.cons_append, wordIndex, wordIndex, wordIndex_append p q, mul_assoc]

/-- The renumbering of a letter undone in its window. -/
theorem closeIndex_symm_place (a : Fin (n - 1) × Bool) (i : Fin 10) :
    (closeIndex a).symm (place a.1 i) = place a.1 (turnPlace (!a.2) i) := by
  rw [Equiv.symm_apply_eq, closeIndex, Equiv.Perm.viaFintypeEmbedding_apply_image]
  obtain ⟨_, b⟩ := a
  cases b <;> exact congrArg _ ((Equiv.apply_symm_apply (turnPlace _) i).symm)

/-- Outside its window a letter keeps the numbers. -/
theorem closeIndex_symm_of_notMem (a : Fin (n - 1) × Bool) {x : Fin (4 * (n + 1))}
    (hx : ∀ j, place a.1 j ≠ x) : (closeIndex a).symm x = x := by
  rw [Equiv.symm_apply_eq, closeIndex]
  exact (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨j, hj⟩ => hx j hj).symm

end Stages

namespace Presentation

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) (ρ : PathDegree M G)

/-- The degree of an edge of the tetrahedron of a flip of the book. -/
def flipDegree (k : Fin (bookFlips w).length) (a b : Fin 4) : G :=
  ρ.deg ((((bookLayering w).withHeights hh).system P.isBookMap_bookMap).edge k a b)

/-- **The degrees before and after each flip** are those of its tetrahedron. -/
theorem isFlipDegree_bookDegree (k : Fin (bookFlips w).length) :
    IsFlipDegree (bookFlips w)[k.val] (P.bookDegree hh ρ k) (P.bookDegree hh ρ (k.val + 1))
      (P.flipDegree hh ρ k) where
  lower b p l :=
    ((bookLayering w).withHeights hh).stageDegree_lowerFace P.isBookMap_bookMap ρ k b p l
  upper b p l :=
    ((bookLayering w).withHeights hh).stageDegree_upperFace P.isBookMap_bookMap ρ k b p l
  keep _ hi := funext₂ fun p l =>
    ((bookLayering w).withHeights hh).stageDegree_succ P.isBookMap_bookMap ρ k hi p l
  trans _ _ _ := ρ.deg_edge_trans _ _ _ _ _

/-- **The excursions at rest give back the first degrees.** -/
theorem bookDegree_staticFlips :
    P.bookDegree hh ρ (staticFlips n).length = P.bookDegree hh ρ 0 := by
  have := walks_back (D := fun k => P.bookDegree hh ρ k) (staticWalks n) 0 fun m f hm => ?_
  · rwa [Nat.zero_add] at this
  · obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hm
    have hk : m < (bookFlips w).length := by
      rw [bookFlips, List.length_append]
      exact Nat.lt_add_right _ hm'
    refine ⟨P.flipDegree hh ρ ⟨m, hk⟩, ?_⟩
    have := P.isFlipDegree_bookDegree hh ρ ⟨m, hk⟩
    rw [show (bookFlips w)[(⟨m, hk⟩ : Fin _).val] = (staticFlips n)[m] from
      List.getElem_append_left hm'] at this
    rw [Nat.zero_add]
    exact this

/-! ### The stages before the letters -/

/-- The degrees of the row before a letter, its triangles by their names in the row. -/
def stageEdge (j : ℕ) (x : Index n) (a b : Fin 3) : G :=
  P.bookDegree hh ρ (letterStart n j) ((wordIndex ((bookWord w).take j)).symm (number n x)) a b

/-- The components through the slots before a letter. -/
def stageLab (w : List (Fin (n - 1) × Bool)) (j : ℕ) (m : Fin n) : Component w :=
  Component.mk w ((Braid.strandPerm ((bookWord w).take j))⁻¹ m)

/-- **The row before a letter.** -/
def stageRow (j : ℕ) : Row G (Component w) :=
  rowOf (stageLab w (min j (bookWord w).length))
    (P.stageEdge hh ρ (min j (bookWord w).length))

/-- Before the first letter the degrees are those of the first row. -/
theorem stageEdge_zero : P.stageEdge hh ρ 0 = P.rowEdge hh ρ := by
  funext x a b
  simp only [stageEdge, rowEdge, List.take_zero, letterStart, Nat.mul_zero, Nat.add_zero,
    P.bookDegree_staticFlips hh ρ]
  rfl

/-- After the last letter the closing carries the degrees to those of the first row. -/
theorem stageEdge_length : P.stageEdge hh ρ (bookWord w).length = P.rowEdge hh ρ := by
  funext x a b
  rw [stageEdge, List.take_length, letterStart_length, rowEdge]
  refine (((bookLayering w).withHeights hh).stageDegree_closing P.isBookMap_bookMap ρ _ a b).trans
    ?_
  exact congrArg (fun i => P.bookDegree hh ρ 0 i a b) (Equiv.apply_symm_apply (wordIndex _) _)

omit [Group G] in
/-- Before the first letter and after the last the slots have their own components. -/
theorem stageLab_ends (w : List (Fin (n - 1) × Bool)) :
    stageLab w 0 = Component.mk w ∧ stageLab w (bookWord w).length = Component.mk w := by
  refine ⟨funext fun m => by simp [stageLab], funext fun m => ?_⟩
  rw [stageLab, List.take_length, strandPerm_bookWord]
  conv_rhs => rw [← (Braid.strandPerm w).apply_symm_apply m, Component.mk_strandPerm]
  rfl

variable {ρ} (hρ : P.IsRowLabelled ρ t d)

include hρ in
/-- **The degrees before a letter are those of a row.** -/
theorem isEdgeDegree_stageEdge {j : ℕ} (hj : j ≤ (bookWord w).length) :
    IsEdgeDegree d (stageLab w j) (P.stageEdge hh ρ j) := by
  set π := Braid.strandPerm ((bookWord w).take j)
  have htab : ∀ y : Index n, (after (rowTable n) ((bookFlips w).take (letterStart n j))
      ((wordIndex ((bookWord w).take j)).symm (number n y))).1 = rename π⁻¹ ∘ corner y := fun y => by
    rw [after_letterStart hj]
    rfl
  have hside : ∀ (y : Index n) (m : Fin n),
      Model.side (fun l => anticlockwise (after (rowTable n)
        ((bookFlips w).take (letterStart n j)) l))
        ((wordIndex ((bookWord w).take j)).symm (number n y)) (π⁻¹ m) =
      decide (∃ l : Fin 3, row y (l + 1) = .leftEnd m ∧ row y (l + 2) = .rightEnd m) := by
    intro y m
    rw [Model.side, decide_eq_decide]
    refine exists_congr fun l => ?_
    rw [after_letterStart hj, anticlockwise_renameTri, anticlockwise_rowTable,
      show Vertex.leftEnd (π⁻¹ m) = rename π⁻¹ (.leftEnd m) from rfl,
      show Vertex.rightEnd (π⁻¹ m) = rename π⁻¹ (.rightEnd m) from rfl]
    simp only [π, Function.comp_apply, (Model.rename_injective _).eq_iff, rowStage,
      Equiv.symm_apply_apply]
  refine ⟨fun y => ?_, fun y y' a b a' b' ha hb hne => ?_, fun m => ?_, fun m => ?_⟩
  · exact Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
      (letterStart_le hj) _ 0 1 2
  · refine P.bookDegree_congr hh ρ (letterStart_le hj) ?_ ?_ fun m e => hne (π m) ?_
    · rw [htab, htab, Function.comp_apply, Function.comp_apply, ha]
    · rw [htab, htab, Function.comp_apply, Function.comp_apply, hb]
    · rw [htab] at e
      refine Sym2.map.injective (Model.rename_injective π⁻¹) (e.trans ?_)
      simp [rename]
  · refine (P.bookDegree_slit hh hρ (letterStart_le hj) _ 1 2 (π⁻¹ m) ?_ ?_).trans ?_
    · rw [htab]; simp [corner_slot, rename]
    · rw [htab]; simp [corner_slot, rename]
    · rw [hside, if_neg]
      rw [decide_eq_true_iff]
      rintro ⟨l, h₁, h₂⟩
      fin_cases l <;> simp [row] at h₁ h₂
  · refine (P.bookDegree_slit hh hρ (letterStart_le hj) _ 0 1 (π⁻¹ m) ?_ ?_).trans ?_
    · rw [htab]; simp [corner_slot, rename]
    · rw [htab]; simp [corner_slot, rename]
    · rw [hside, if_pos]
      · rfl
      · exact decide_eq_true ⟨2, by simp [row], by simp [row]⟩

/-! ### A letter -/

section Letter

variable (ρ) {j : ℕ} (hj : j < (bookWord w).length)

/-- The degrees in the window of a letter after some of its flips. -/
def letterWindow (m : Fin 10) (i : Fin 10) (a b : Fin 3) : G :=
  P.bookDegree hh ρ (letterStart n j + m)
    ((wordIndex ((bookWord w).take j)).symm (place (bookWord w)[j].1 i)) a b

include hj in
theorem letterFlip_lt (m : Fin 9) : letterStart n j + m < (bookFlips w).length := by
  have := letterStart_le (n := n) (w := w) (Nat.succ_le_of_lt hj)
  simp only [letterStart] at this ⊢
  omega

/-- The degrees of a letter at each flip of its window. -/
theorem isFlipDegree_letterWindow (m : Fin 9) :
    IsFlipDegree ((windowFlips (bookWord w)[j].2)[m.val]'(by rw [length_windowFlips]; exact m.isLt))
      (P.letterWindow hh ρ hj m.castSucc) (P.letterWindow hh ρ hj m.succ)
      (P.flipDegree hh ρ ⟨letterStart n j + m, letterFlip_lt hj m⟩) := by
  have h := P.isFlipDegree_bookDegree hh ρ ⟨letterStart n j + m, letterFlip_lt hj m⟩
  simp only [getElem_bookFlips hj m.isLt, letterFlips, List.getElem_map] at h
  exact (h.comap (Equiv.injective _)).comap (place _).injective

omit [T2Space M] in
/-- Before a letter its window is that of the row. -/
theorem letterWindow_zero (i : Fin 10) :
    P.letterWindow hh ρ hj 0 i = P.stageEdge hh ρ j (windowIndex (bookWord w)[j].1 i) :=
  rfl

omit [T2Space M] in
/-- After a letter its window is that of the next row in the new places. -/
theorem stageEdge_succ_window (i : Fin 10) :
    P.stageEdge hh ρ (j + 1) (windowIndex (bookWord w)[j].1 i) =
      P.letterWindow hh ρ hj 9 (turnPlace (!(bookWord w)[j].2) i) := by
  funext a b
  rw [stageEdge, letterWindow, ← place_apply, List.take_succ_eq_append_getElem hj,
    wordIndex_append, wordIndex, wordIndex, one_mul, ← closeIndex_symm_place]
  rfl

/-- Outside its window a letter keeps the degrees. -/
theorem stageEdge_succ_of_notMem {y : Index n}
    (hy : ∀ i, windowIndex (bookWord w)[j].1 i ≠ y) :
    P.stageEdge hh ρ (j + 1) y = P.stageEdge hh ρ j y := by
  have hy' : ∀ i, place (bookWord w)[j].1 i ≠ number n y := fun i e =>
    hy i ((number n).injective e)
  have key : ∀ m (hm : m ≤ 9), P.bookDegree hh ρ (letterStart n j + m)
      ((wordIndex ((bookWord w).take j)).symm (number n y)) = P.stageEdge hh ρ j y := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih (Nat.le_of_succ_le hm)]
      refine (P.isFlipDegree_bookDegree hh ρ ⟨_, letterFlip_lt hj ⟨m, hm⟩⟩).keep _ fun b e => ?_
      simp only [getElem_bookFlips hj hm, letterFlips, List.getElem_map, Flip.map,
        EmbeddingLike.apply_eq_iff_eq] at e
      exact hy' _ e
  rw [← key 9 le_rfl]
  funext a b
  rw [stageEdge, List.take_succ_eq_append_getElem hj, wordIndex_append, wordIndex, wordIndex,
    one_mul]
  show P.bookDegree hh ρ _ ((wordIndex _).symm ((closeIndex _).symm _)) a b = _
  rw [closeIndex_symm_of_notMem _ hy']
  rfl

omit [Group G] in
/-- The components after a letter are those before it exchanged. -/
theorem stageLab_succ (hj : j < (bookWord w).length) :
    stageLab w (j + 1) = stageLab w j ∘ adjSwap n (bookWord w)[j].1 := by
  funext m
  simp only [stageLab, Function.comp_apply, List.take_succ_eq_append_getElem hj,
    Braid.strandPerm_append, Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul, mul_inv_rev,
    Equiv.Perm.mul_apply]
  rw [adjSwap, Equiv.swap_inv]

variable {ρ}

/-- With the left slot below, the window follows the flips of the crossing. -/
theorem isLetterDegree_low (hb : (bookWord w)[j].2 = false) :
    IsLetterDegree (P.letterWindow hh ρ hj)
      fun m => P.flipDegree hh ρ ⟨letterStart n j + m, letterFlip_lt hj m⟩ :=
  IsLetterDegree.of_flips fun m => by
    have h := P.isFlipDegree_letterWindow hh ρ hj m
    simp only [hb, windowFlips, List.getElem_ofFn] at h
    exact h

/-- With it above, the window follows them backwards in the exchanged places. -/
theorem isLetterDegree_high (hb : (bookWord w)[j].2 = true) :
    IsLetterDegree (fun m i => P.letterWindow hh ρ hj m.rev (turnPlace false i))
      fun m => P.flipDegree hh ρ ⟨letterStart n j + m.rev, letterFlip_lt hj m.rev⟩ :=
  IsLetterDegree.of_flips fun m => by
    have h := P.isFlipDegree_letterWindow hh ρ hj m.rev
    simp only [hb, windowFlips, List.getElem_ofFn, Fin.eta, Fin.rev_rev] at h
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact ((h.comap (turnPlace false).injective).of_back :)

include hρ

/-- **The tetrahedra of a letter with the left slot below.** -/
theorem flipDegree_crossing (hb : (bookWord w)[j].2 = false) (m : Fin 9) {p l : Fin 4}
    (hpl : p < l) :
    P.flipDegree hh ρ ⟨letterStart n j + m, letterFlip_lt hj m⟩ p l =
      (crossingTetra d (stageLab w j) (P.stageEdge hh ρ j) (bookWord w)[j].1 m).deg p l :=
  (P.isLetterDegree_low hh hj hb).tetra_eq
    ((P.isEdgeDegree_stageEdge hh hρ hj.le).isWindow _)
    (fun i p l hpl => (P.isEdgeDegree_stageEdge hh hρ hj.le).windowIndex_eq _ i p l hpl) m p l hpl

/-- **The tetrahedra of a letter with the left slot above.** -/
theorem flipDegree_crossingBack (hb : (bookWord w)[j].2 = true) (m : Fin 9) {p l : Fin 4}
    (hpl : p < l) :
    P.flipDegree hh ρ ⟨letterStart n j + m.rev, letterFlip_lt hj m.rev⟩ p l =
      (crossingTetra d (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1)) (bookWord w)[j].1 m).deg
        p l := by
  have h := P.isEdgeDegree_stageEdge hh hρ (Nat.succ_le_of_lt hj)
  refine (P.isLetterDegree_high hh hj hb).tetra_eq (h.isWindow _) (fun i p l hpl => ?_) m p l
    hpl
  rw [← h.windowIndex_eq _ i p l hpl, P.stageEdge_succ_window hh ρ hj, hb]
  rfl

/-- **Neighbouring rows differ by the crossing of the letter**, and their rims are equal. -/
theorem cross_stageEdge :
    rimOf (P.stageEdge hh ρ (j + 1)) = rimOf (P.stageEdge hh ρ j) ∧
      IsCrossing d (rimOf (P.stageEdge hh ρ j))
        ((bookWord w)[j].1.val, (bookWord w)[j].2)
        (rowOf (stageLab w j) (P.stageEdge hh ρ j))
        (rowOf (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1))) := by
  have h₀ := P.isEdgeDegree_stageEdge hh hρ hj.le
  have h₁ := P.isEdgeDegree_stageEdge hh hρ (Nat.succ_le_of_lt hj)
  cases hb : (bookWord w)[j].2 with
  | false =>
    refine h₀.rowOf_cross _ (stageLab_succ hj)
      (fun y hy => P.stageEdge_succ_of_notMem hh ρ hj hy) fun i p l hpl => ?_
    rw [P.stageEdge_succ_window hh ρ hj, hb]
    refine ((P.isLetterDegree_low hh hj hb).windowDegree_last (h₀.isWindow _)
      (fun i p l hpl => h₀.windowIndex_eq _ i p l hpl) _ p l hpl).trans ?_
    rw [show turnPlace false (turnPlace (!false) i) = i from
      Equiv.apply_symm_apply (turnPlace false) i]
  | true =>
    have hlab : stageLab w j = stageLab w (j + 1) ∘ adjSwap n (bookWord w)[j].1 := by
      rw [stageLab_succ hj]
      funext m
      simp [adjSwap]
    obtain ⟨hr, hR⟩ := h₁.rowOf_cross _ hlab
      (fun y hy => (P.stageEdge_succ_of_notMem hh ρ hj hy).symm) (fun i p l hpl => by
        obtain ⟨i, rfl⟩ := (turnPlace false).surjective i
        refine (P.isLetterDegree_high hh hj hb).windowDegree_last (h₁.isWindow _)
          (fun i p l hpl => ?_) i p l hpl
        rw [← h₁.windowIndex_eq _ i p l hpl, P.stageEdge_succ_window hh ρ hj, hb]
        rfl)
    exact ⟨hr.symm, by rw [hr]; exact hR⟩

end Letter

include hρ in
/-- All rims are that of the first row. -/
theorem rimOf_stageEdge : ∀ {j : ℕ}, j ≤ (bookWord w).length →
    rimOf (P.stageEdge hh ρ j) = rimOf (P.rowEdge hh ρ)
  | 0, _ => by rw [P.stageEdge_zero hh ρ]
  | j + 1, hj => by rw [(P.cross_stageEdge hh hρ hj).1, rimOf_stageEdge (Nat.le_of_succ_le hj)]

include hρ in
/-- The stages are rows of one page. -/
theorem isRow_stageRow (j : ℕ) : IsRow d (rimOf (P.rowEdge hh ρ)) (P.stageRow hh ρ j) := by
  rw [← P.rimOf_stageEdge hh hρ (min_le_right j (bookWord w).length)]
  exact isRow_rowOf (P.isEdgeDegree_stageEdge hh hρ (min_le_right _ _))

include hρ in
/-- **The rows follow the letters of the book.** -/
theorem isCrossing_stageRow (j : ℕ)
    (hj : j < ((bookWord w).map fun a => (a.1.val, a.2)).length) :
    IsCrossing d (rimOf (P.rowEdge hh ρ)) ((bookWord w).map fun a => (a.1.val, a.2))[j]
      (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1)) := by
  rw [List.length_map] at hj
  rw [List.getElem_map, stageRow, stageRow, min_eq_left hj.le,
    min_eq_left (Nat.succ_le_of_lt hj), ← P.rimOf_stageEdge hh hρ hj.le]
  exact (P.cross_stageEdge hh hρ hj).2

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end

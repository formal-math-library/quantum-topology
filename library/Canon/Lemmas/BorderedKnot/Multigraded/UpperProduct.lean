/-
The two type D structures of the part of a diagram above a line, row by row.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Words
import Canon.Lemmas.BorderedKnot.Multigraded.Minimum
import Canon.Lemmas.BorderedKnot.Multigraded.Names
import Canon.Lemmas.BorderedKnot.Multigraded.Rows

/-!
# The type D structures above a line, row by row

The part of a diagram above a line has two type D structures, one built with the minima of the
source and one with their models on partial Kauffman states.  Row by row they stay joined by a chain
of equivalences that keep the gradings on all strands.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `ComparisonTheorems.Strands.areUpperProducts`: both exist on every line, and are equivalent.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot BorderedKnot.StateSum Diagram Sliced SliceAlgebra DAOperations FurtherTheory
  IteratedProduct FurtherNotions

attribute [local instance] Classical.propDecidable

variable {m k m' k' i j : ℕ} {S S' : Finset ℕ} {D : MarkedSlicedDiagram}

/-- `Y` and `X` are the two type D structures of the part of the diagram above the line `j`, with
their gradings, joined by equivalences that keep these.  The strands pair the points of the line by
`f`, and no state of `X` has an outer interval occupied. -/
structure AreUpperProducts (D : MarkedSlicedDiagram) (i j : ℕ) (f : ℕ → ℕ)
    (Y X : GradedOperations (Strand D i) m k S 0 0 ∅) : Prop where
  reduced : IsUpperProduct D i true j Y.1 fun x t => Y.2 x (strandAt D i i t)
  product : IsUpperProduct D i false j X.1 fun x t => X.2 x (strandAt D i i t)
  isGraded : Y.IsGraded (strandAt D i j) (strandAt D i 0) ∧
    X.IsGraded (strandAt D i j) (strandAt D i 0)
  chain : IsKeptChain (Sum.map f id) (strandAt D i j) (strandAt D i 0) Y X
  isDABimodule : X.1.IsDABimodule
  isGradedBy : X.1.IsGradedBy (Sum.map f id)
  avoidsOuter : ∀ g, 0 ∉ (X.1.left g).1 ∧ m ∉ (X.1.left g).1

variable {f g : ℕ → ℕ} {Y X : GradedOperations (Strand D i) m k S 0 0 ∅}

/-- A row with the same bimodule on both sides keeps them. -/
theorem AreUpperProducts.row (h : AreUpperProducts D i j f Y X)
    {P : GradedOperations (Strand D i) m' k' S' m k S} (hP : P.1.IsDABimodule)
    (hg : P.IsGraded (strandAt D i (j + 1)) (strandAt D i j))
    (hbox : ∀ T : DAOperations m k S 0 0 ∅, T.IsDABimodule → T.IsGradedBy (Sum.map f id) →
      (P.1.box T).IsDABimodule ∧ (P.1.box T).IsGradedBy (Sum.map g id))
    (hY : IsUpperProduct D i true (j + 1) (P.box Y).1 fun x t => (P.box Y).2 x (strandAt D i i t))
    (hX : IsUpperProduct D i false (j + 1) (P.box X).1 fun x t => (P.box X).2 x (strandAt D i i t))
    (hout : ∀ x, 0 ∉ (P.1.right x).1 ∧ m ∉ (P.1.right x).1 →
      0 ∉ (P.1.left x).1 ∧ m' ∉ (P.1.left x).1) :
    AreUpperProducts D i (j + 1) g (P.box Y) (P.box X) where
  reduced := hY
  product := hX
  isGraded := ⟨hg.box h.isGraded.1, hg.box h.isGraded.2⟩
  chain := h.chain.box_inner hg hP hbox
  isDABimodule := (hbox _ h.isDABimodule h.isGradedBy).1
  isGradedBy := (hbox _ h.isDABimodule h.isGradedBy).2
  avoidsOuter x := hout _ (x.2 ▸ h.avoidsOuter x.1.2)

/-- The minimum of a row with its grading. -/
theorem exists_minimumGrading {c : ℕ} {ι : Type} {e e' : ℕ → ι} (hS : S ⊆ Finset.Icc 1 m)
    (hc : 1 ≤ c) (hm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S) (hce : e' c = e' (c + 1))
    (he : ∀ t ∈ Finset.Icc 1 (m - 2), e t = e' (shiftUp c t)) :
    ∃ p, IsMinimumGrading e' p ∧ GradedOperations.IsGraded e e' ⟨BorderedKnot.minimum m k c S, p⟩ ∧
      IsKeptChain (minimumArcs c) e e' ⟨reducedMinimum m k c S, 0⟩
        ⟨BorderedKnot.minimum m k c S, p⟩ :=
  have h := (isKeptChain_minimum (k := k) hc hm hS hone hce).congr_names he
  ⟨_, ⟨isMinimumDefined hm, rfl⟩,
    h.isGraded_iff.1 (isGraded_reducedMinimum hS hc hm hone hce he), h⟩

/-- One more row keeps the two type D structures side by side. -/
theorem AreUpperProducts.step {A : PartialProduct} {b : A.module.Gen → Strand D i → ℚ}
    {X : GradedOperations (Strand D i) A.points A.occupied A.upward 0 0 ∅}
    (hA : WordAssembled (D.dir.getD j []) A f) (h : AreUpperProducts D i j f ⟨A.module, b⟩ X)
    (hji : j < i) (hj : j + 1 < D.word.length)
    (hne : pieceKind (layer D.word j) = .min →
      f (pieceIndex (layer D.word j)) ≠ pieceIndex (layer D.word j) + 1) :
    let s := layer D.word j
    let t := D.dir.getD (j + 1) []
    ∃ b' X', AreUpperProducts D i (j + 1) ((pieceOfRow s t).pairingBelow f)
      ⟨(A.addRow s t).module, b'⟩ X' := by
  intro s t
  have hjw : j < D.word.length := by omega
  have ho := IsOrientation.orientedRow_layer D.oriented hjw
  have hs : s.countP (· ≠ .id) = 1 := D.closed.2 _ (by
    rw [show s = _ from List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega))
  have hx := nextLine_of_orientedRow hs ho
  obtain ⟨m, k, S, Y, cY, d, hcY, hY⟩ := A
  obtain ⟨-, hn, hS, hk2, hYD, hYA⟩ := hA
  dsimp only at hn hS hk2 hYD hYA b X h
  generalize hl : D.dir.getD j [] = l at hn hS hk2 ho hx
  subst hn hS
  obtain ⟨hid, hc, hcl, hlen, -, -⟩ := Piece.nextLine_spec hx
  dsimp only [pieceOfRow] at hid hc hcl hlen hx ⊢
  generalize hB : PartialProduct.addRow _ s t = B
  cases hk : pieceKind s <;> simp only [hk, Elementary.ends, ne_eq, not_true] at hid hcl hlen <;>
    simp only [PartialProduct.addRow, hk] at hB <;> subst hB
  case crossPos =>
    have hbox := fun (T : DAOperations l.length k (upwardPoints l) 0 0 ∅) (hT : T.IsDABimodule)
      (hTA : T.IsGradedBy (Sum.map f id)) =>
        positiveCrossing_box hc (by omega) positiveCrossing_isDABimodule hT hTA
    exact ⟨_, _, h.row (P := ⟨positiveCrossing _ _ _ _, fun g => cornerGrading _ _ _ g.corner⟩)
      positiveCrossing_isDABimodule
      (isGraded_positiveCrossing fun t ht => strandAt_crossing hji hjw (.inl hk) (hl ▸ ht))
      (fun T hT hTA => (hbox T hT hTA).2)
      (.positive h.reduced ⟨hj, hk, rfl⟩ (hbox _ hYD hYA).1)
      (.positive h.product ⟨hj, hk, rfl⟩ (hbox _ h.isDABimodule h.isGradedBy).1)
      fun x hx => avoidsOuter_lowerState hc (by omega) hx _⟩
  case crossNeg =>
    have hbox := fun (T : DAOperations l.length k (upwardPoints l) 0 0 ∅) (hT : T.IsDABimodule)
      (hTA : T.IsGradedBy (Sum.map f id)) =>
        negativeCrossing_box hc (by omega) negativeCrossing_isDABimodule hT hTA
    exact ⟨_, _, h.row (P := ⟨negativeCrossing _ _ _ _, fun g => -cornerGrading _ _ _ g.corner⟩)
      negativeCrossing_isDABimodule
      (isGraded_negativeCrossing fun t ht => strandAt_crossing hji hjw (.inr hk) (hl ▸ ht))
      (fun T hT hTA => (hbox T hT hTA).2)
      (.negative h.reduced ⟨hj, hk, rfl⟩ (hbox _ hYD hYA).1)
      (.negative h.product ⟨hj, hk, rfl⟩ (hbox _ h.isDABimodule h.isGradedBy).1)
      fun x hx => avoidsOuter_lowerState hc (by omega) hx _⟩
  case max =>
    have hbox := fun (T : DAOperations l.length k (upwardPoints l) 0 0 ∅) (hT : T.IsDABimodule)
      (hTA : T.IsGradedBy (Sum.map f id)) =>
        maximum_box (upwardPoints_subset l) hc (by omega) (t.getD (pieceIndex s - 1) false) hT hTA
    have hends := strandAt_maximum hji hjw hk
    refine ⟨_, _, h.row (P := ⟨BorderedKnot.maximum _ _ _ _ _, 0⟩)
      (maximum_isDABimodule (upwardPoints_subset l) hc (by omega))
      (isGraded_maximum (upwardPoints_subset l) hc (by omega) hends.1 (hl ▸ hends.2))
      (fun T hT hTA => (hbox T hT hTA).2) ?_ ?_
      fun x hx => avoidsOuter_below_maximum x.2 hx⟩
    · simpa only [GradedOperations.box, Pi.zero_apply, zero_add] using
        IsUpperProduct.maximum h.reduced ⟨hj, hk, rfl⟩ rfl (hbox _ hYD hYA).1
    · simpa only [GradedOperations.box, Pi.zero_apply, zero_add] using
        IsUpperProduct.maximum h.product ⟨hj, hk, rfl⟩ rfl (hbox _ h.isDABimodule h.isGradedBy).1
  case min =>
    rw [hk] at hx
    obtain ⟨-, hone⟩ := minimumPoints_of_nextLine hx
    have hS := upwardPoints_subset l
    have hcm : pieceIndex s + 1 ≤ l.length := by omega
    have hends := strandAt_minimum hji hjw hk
    rw [show (D.dir.getD (j + 1) []).length = l.length - 2 by omega] at hends
    obtain ⟨p, hp, hpg, hpc⟩ := exists_minimumGrading (k := k) hS hc hcm hone hends.1 hends.2
    obtain ⟨l1, l2, -⟩ := minimum_laws_of_product (k := k) hc hcm hS hone
    obtain ⟨h1, h2, h3⟩ := box_minimumArcs hc hcm l1 l2.1 h.isDABimodule h.isGradedBy (hne hk)
    have hbox := fun (T : DAOperations l.length k (upwardPoints l) 0 0 ∅) (hT : T.IsDABimodule)
      (hTA : T.IsGradedBy (Sum.map f id)) => minimum_box
        (fun _ _ _ _ => positiveCrossing_isDABimodule) hS hc hcm hone hT hTA (hne hk)
    have hred := isGraded_reducedMinimum (k := k) hS hc hcm hone hends.1 hends.2
    have hY' : IsUpperProduct D i true (j + 1) _ fun x t =>
        (GradedOperations.box ⟨reducedMinimum _ _ (pieceIndex s) _, 0⟩ ⟨Y, b⟩).2 x
          (strandAt D i i t) := by
      simpa only [GradedOperations.box, Pi.zero_apply, zero_add] using
        IsUpperProduct.reducedMinimum h.reduced ⟨hj, hk, rfl⟩ (hbox _ hYD hYA).1
    exact ⟨_, GradedOperations.box ⟨BorderedKnot.minimum _ _ _ _, p⟩ X, hY',
      .minimum h.product ⟨hj, hk, rfl⟩ hp h1, ⟨hred.box h.isGraded.1, hpg.box h.isGraded.2⟩,
      .trans _ _ _ (h.chain.box_inner hred (minimum_isDABimodule
        (fun _ _ _ _ => positiveCrossing_isDABimodule) hc hcm hS hone)
        fun T hT hTA => (hbox T hT hTA).2)
        (hpc.box_outer h.isGraded.2 fun _ hT hTA =>
          (box_minimumArcs hc hcm hT hTA h.isDABimodule h.isGradedBy (hne hk)).2),
      h2, h3, fun x => minimumOver_avoids _ _ x.1.1 (x.2 ▸ h.avoidsOuter x.1.2)⟩

/-- The pieces of a diagram, by the numbers of their rows. -/
theorem pieces_getElem? (D : MarkedSlicedDiagram) {j : ℕ} (hj : j + 1 < D.word.length) :
    D.pieces[j]? = some (pieceOfRow (layer D.word j) (D.dir.getD (j + 1) [])) := by
  have hlen := length_eq_of_isOrientation D.oriented
  rw [MarkedSlicedDiagram.pieces, List.getElem?_map, (List.getElem?_zip_eq_some
    (z := (layer D.word j, D.dir.getD (j + 1) []))).2 ⟨?_, ?_⟩]
  · rfl
  · rw [List.getElem?_dropLast, if_pos (by omega)]
    simp [layer, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < D.word.length by omega)]
  · rw [List.getElem?_tail]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j + 1 < D.dir.length by omega)]

/-- **On every line there are both type D structures of the part above it**, the one on partial
Kauffman states a stage of the product of the diagram. -/
theorem areUpperProducts (D : MarkedSlicedDiagram) {i j : ℕ} (hji : j ≤ i)
    (hj : j < D.word.length) :
    let A := (D.pieces.take j).foldl PartialProduct.addPiece PartialProduct.start
    let f := pairingBelow (D.pieces.take j) id
    WordAssembled (D.dir.getD j []) A f ∧
      ∃ b X, AreUpperProducts D i j f ⟨A.module, b⟩ X := by
  induction j with
  | zero =>
    have h0 : D.dir.getD 0 [] = [] := by
      rw [← D.dir_boundary.1]
      cases D.dir <;> rfl
    have hA := wordAssembled_start (id : ℕ → ℕ)
    rw [h0]
    have hg : GradedOperations.IsGraded (strandAt D i 0) (strandAt D i 0)
        ⟨DAOperations.empty, 0⟩ := fun x as y c _ s => by
      simp [strandWeight]
    have hout : ∀ x : IdemState 0 0, 0 ∉ x.1 ∧ 0 ∉ x.1 := fun x => by
      simp [Finset.card_eq_zero.1 x.card]
    exact ⟨hA, 0, ⟨DAOperations.empty, 0⟩, .top, .top, ⟨hg, hg⟩, .refl _, hA.bimodule, hA.adapted,
      fun g => hout _⟩
  | succ j ih =>
    obtain ⟨hA, b, X, h⟩ := ih (by omega) (by omega)
    have hc := (D.isCircleFree_take hj).1
    rw [List.take_add_one, pieces_getElem? D hj, Option.toList_some] at hc ⊢
    rw [isCircleFree_append] at hc
    have hs : (layer D.word j).countP (· ≠ .id) = 1 := D.closed.2 _ (by
      rw [layer, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega))
    have hx := nextLine_of_orientedRow hs
      (IsOrientation.orientedRow_layer D.oriented (show j < D.word.length by omega))
    have hA' := hA.addPiece hx hc.2.1
    rw [MarkedSlicedDiagram.addPiece_pieceOfRow] at hA'
    dsimp only
    rw [List.foldl_append, pairingBelow_append, List.foldl_cons, List.foldl_nil,
      MarkedSlicedDiagram.addPiece_pieceOfRow]
    exact ⟨hA', h.step hA (by omega) hj hc.2.1⟩

end ComparisonTheorems.Strands

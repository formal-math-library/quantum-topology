/-
The signed gradings of the generators of the partial products of a marked sliced diagram.
-/
import Canon.BorderedKnot.Complex
import Canon.Lemmas.BorderedKnot.Euler.Rows
import Canon.Lemmas.BorderedKnot.Euler.Weights

/-!
# The generators of the partial products

The sums of the signed monomials of the generators of the partial products, by their states, are
the weights of the lines of the transfer at `u = t ^ (1 / 2)`.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.isPartialOf`: the lines and weights of all partial products.
-/

namespace BorderedKnot

open Finset Diagram StateSum

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The choice of the upper strands at the crossings. -/
def upperChoice (j : ℕ) : Bool :=
  decide (turnPiece (Sliced.layer D.word j) = Elementary.crossPos)

/-- The product over the first `j` rows. -/
noncomputable def productUpTo (j : ℕ) : PartialProduct :=
  ((D.word.zip D.dir.tail).take j).foldl (fun A r => A.addRow r.1 r.2) PartialProduct.start

/-- The product of the rows above the last one. -/
theorem partialProduct_eq_productUpTo : D.partialProduct = D.productUpTo (D.word.length - 1) := by
  rw [partialProduct, productUpTo, List.dropLast_eq_take]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_take]
    omega
  · intro n h₁ h₂
    simp

/-- One more row. -/
theorem productUpTo_succ {j : ℕ} (hj : j < D.word.length) :
    D.productUpTo (j + 1) =
      (D.productUpTo j).addRow (Sliced.layer D.word j) (D.dir.getD (j + 1) []) := by
  have hlen := length_eq_of_isOrientation D.oriented
  have hz : j < (D.word.zip D.dir.tail).length := by simp; omega
  rw [productUpTo, productUpTo, List.take_add_one, List.getElem?_eq_getElem hz,
    Option.toList_some, List.foldl_concat]
  congr 1
  · simp [Sliced.layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j + 1 < D.dir.length by omega)]

/-- The lines and the weights of a partial product agree with those of the line `j`. -/
structure IsPartialOf (j : ℕ) (A : PartialProduct) : Prop where
  points : A.points = simpleEnds (Sliced.layer D.word j) true
  occupied : 2 * A.occupied = A.points
  upward : A.upward = upwardPoints (D.dir.getD j [])
  weight : ∀ x ⊆ range (A.points + 1),
    stateWeight A.module x = weights halfUnit D.word D.dir ∅ D.upperChoice j x

variable {D}

/-- The weights below a piece from those of the partial product above it. -/
theorem IsPartialOf.sum_eq {j : ℕ} {A : PartialProduct} (hA : D.IsPartialOf j A)
    (hj : j < D.word.length) {m' k' : ℕ} {S' : Finset ℕ}
    (P : DAOperations m' k' S' A.points A.occupied A.upward) {x : Finset ℕ}
    (hP : ∀ y ∈ (range (A.points + 1)).powersetCard A.occupied,
      pairWeight P y x = rowStep halfUnit D.word D.dir D.upperChoice j y x)
    (hx : x ⊆ range (simpleEnds (Sliced.layer D.word (j + 1)) true + 1)) :
    stateWeight (P.box A.module) x = weights halfUnit D.word D.dir ∅ D.upperChoice (j + 1) x := by
  obtain ⟨q, h⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented hj
  rw [stateWeight_box]
  have hsum : weights halfUnit D.word D.dir ∅ D.upperChoice (j + 1) x =
      ∑ y ∈ (range (A.points + 1)).powerset,
        rowStep halfUnit D.word D.dir D.upperChoice j y x *
          weights halfUnit D.word D.dir ∅ D.upperChoice j y := by
    rw [hA.points, h.top]
    rw [h.bottom] at hx
    rw [weights]
    set p := turnAt (Sliced.layer D.word j) with hp
    have hne := h.ne_id
    cases he : turnPiece (Sliced.layer D.word j) <;>
      simp [he, rowStep, pieceOp, Elementary.ends, ← hp] at hne hx ⊢
    · exact crossingOp_eq_sum (by omega) (by omega) _ _ _ _ _
        (hx.trans (range_mono (by omega)))
    · exact crossingOp_eq_sum (by omega) (by omega) _ _ _ _ _
        (hx.trans (range_mono (by omega)))
    · exact maxOp_eq_sum (by omega) _ (hx.trans (range_mono (by omega)))
    · rw [show p + 2 + q = p + q + 2 by omega]
      exact minOp_eq_sum (by omega) _ (hx.trans (range_mono (by omega)))
  rw [hsum]
  refine sum_congr rfl fun y hy => ?_
  by_cases hc : y.card = A.occupied
  · rw [hP y (mem_powersetCard.2 ⟨mem_powerset.1 hy, hc⟩), hA.weight y (mem_powerset.1 hy)]
  · rw [← hA.weight y (mem_powerset.1 hy), stateWeight_eq_zero _ hc, mul_zero, mul_zero]

/-- One more row keeps the lines and the weights. -/
theorem IsPartialOf.addRow {j : ℕ} {A : PartialProduct} (hA : D.IsPartialOf j A)
    (hj : j < D.word.length) :
    D.IsPartialOf (j + 1) (A.addRow (Sliced.layer D.word j) (D.dir.getD (j + 1) [])) := by
  obtain ⟨q, h⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented hj
  have hsum := fun {m' k' : ℕ} {S' : Finset ℕ}
    (P : DAOperations m' k' S' A.points A.occupied A.upward) {x : Finset ℕ} hP hx =>
      hA.sum_eq hj P (x := x) hP hx
  set s := Sliced.layer D.word j with hs
  set p := turnAt s with hp
  have hkind : pieceKind s = turnPiece s := pieceKind_eq_turnPiece s
  have hc : pieceIndex s = p + 1 := pieceIndex_eq_turnAt s
  have htop := h.top
  have hbot := h.bottom
  have hne := h.ne_id
  have hocc := hA.occupied
  have hpts := hA.points
  have hu : ∀ t, decide (t + 1 ∈ A.upward) = StateSum.dir D.dir j t := fun t => by
    refine Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_iff, hA.upward, mem_upwardPoints_getD, Nat.add_sub_cancel]
    simp
  cases he : turnPiece s <;> rw [he] at hkind htop hbot hne <;>
    simp only [Elementary.ends, ne_eq, not_true] at htop hbot hne
  case crossPos =>
    have hupw : A.upward.image (Equiv.swap (p + 1) (p + 1 + 1)) =
        upwardPoints (D.dir.getD (j + 1) []) :=
      hA.upward ▸ image_swap_upwardPoints h (by rw [he]; rfl)
    rw [PartialProduct.addRow, hc, hkind]
    refine ⟨by dsimp only; omega, by dsimp only; omega, hupw, fun x hx => hsum _ (fun y hy => ?_)
      (hx.trans (range_mono (by dsimp only; omega)))⟩
    rw [pairWeight_positiveCrossing A.upward (by omega) (by omega) hy, rowStep, ← hs, he]
    simp only [upperChoice, ← hs, he, ← hp, hu, decide_true]
  case crossNeg =>
    have hupw : A.upward.image (Equiv.swap (p + 1) (p + 1 + 1)) =
        upwardPoints (D.dir.getD (j + 1) []) :=
      hA.upward ▸ image_swap_upwardPoints h (by rw [he]; rfl)
    rw [PartialProduct.addRow, hc, hkind]
    refine ⟨by dsimp only; omega, by dsimp only; omega, hupw, fun x hx => hsum _ (fun y hy => ?_)
      (hx.trans (range_mono (by dsimp only; omega)))⟩
    rw [pairWeight_negativeCrossing A.upward (by omega) (by omega) hy, rowStep, ← hs, he]
    simp only [upperChoice, ← hs, he, ← hp, hu, reduceCtorEq, decide_false]
  case max =>
    have hupw : maximumPoints (p + 1) ((D.dir.getD (j + 1) []).getD p false) A.upward =
        upwardPoints (D.dir.getD (j + 1) []) :=
      hA.upward ▸ maximumPoints_upwardPoints h he
    rw [PartialProduct.addRow, hc, hkind]
    refine ⟨by dsimp only; omega, by dsimp only; omega, hupw, fun x hx => hsum _ (fun y hy => ?_)
      (hx.trans (range_mono (by dsimp only; omega)))⟩
    rw [pairWeight_maximum A.upward _ (by omega) hy hx, rowStep, ← hs, he]
  case min =>
    have hupw : minimumPoints (p + 1) A.upward = upwardPoints (D.dir.getD (j + 1) []) :=
      hA.upward ▸ minimumPoints_upwardPoints h he
    rw [PartialProduct.addRow, hc, hkind]
    refine ⟨by dsimp only; omega, by dsimp only; omega, hupw, fun x hx => hsum _ (fun y hy => ?_)
      (hx.trans (range_mono (by dsimp only; omega)))⟩
    rw [pairWeight_minimum _ A.upward (by omega) hy, rowStep, ← hs, he]

variable (D)

/-- The product over no rows is the line above all rows. -/
theorem isPartialOf_start : D.IsPartialOf 0 PartialProduct.start := by
  have h0 := Sliced.simpleEnds_layer_zero D.closed.1
  refine ⟨h0.symm, rfl, ?_, fun x hx => ?_⟩
  · have hne := D.isRowDiagram.ne_nil
    obtain ⟨q, h⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented
      (show 0 < D.word.length from List.length_pos_iff.2 hne)
    change (∅ : Finset ℕ) = _
    refine (eq_empty_of_forall_notMem fun t ht => ?_).symm
    obtain ⟨ht₁, ht₂⟩ := mem_upwardPoints.1 ht
    have hlen : (D.dir.getD 0 []) = [] := dir_zero_eq_nil D
    rw [hlen] at ht₂
    simp at ht₂
  · rw [weights]
    dsimp only
    change (∑ g : IdemState 0 0, if g.1 = x then signedMonomial 0 0 else 0) = _
    rcases eq_or_ne x ∅ with rfl | hx'
    · rw [if_pos rfl, sum_eq_single_of_mem (⟨∅, by simp⟩ : IdemState 0 0) (mem_univ _)
        (fun g _ hg => if_neg fun e => hg (Subtype.ext e)), if_pos rfl, signedMonomial_zero]
    · rw [if_neg hx']
      exact sum_eq_zero fun g _ => if_neg fun e : g.1 = x =>
        hx' (e ▸ card_eq_zero.1 g.card)

/-- **The partial products carry the weights of the lines.** -/
theorem isPartialOf (j : ℕ) (hj : j ≤ D.word.length) : D.IsPartialOf j (D.productUpTo j) := by
  induction j with
  | zero => exact D.isPartialOf_start
  | succ j ih =>
    rw [D.productUpTo_succ (by omega)]
    exact (ih (by omega)).addRow (by omega)

/-- One of the two points of the line above the last row is upward. -/
theorem upward_productUpTo_last :
    (D.productUpTo (D.word.length - 1)).upward = {1} ∨
      (D.productUpTo (D.word.length - 1)).upward = {2} := by
  have := List.length_pos_iff.2 D.isRowDiagram.ne_nil
  rw [(D.isPartialOf (D.word.length - 1) (by omega)).upward]
  obtain ⟨q, h⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented
    (show D.word.length - 1 < D.word.length by omega)
  have hl := IsOrientation.orientedRow_layer D.oriented
    (show D.word.length - 1 < D.word.length by omega)
  have hrow := h.row
  have hbot := h.bottom
  have hne := h.ne_id
  rw [show D.word.length - 1 + 1 = D.word.length by omega,
    show simpleEnds (Sliced.layer D.word D.word.length) true = 0 by
      simp [Sliced.layer, simpleEnds]] at hbot
  generalize turnPiece (Sliced.layer D.word (D.word.length - 1)) = e at hrow hbot hne
  generalize turnAt (Sliced.layer D.word (D.word.length - 1)) = p at hrow hbot
  rw [Sliced.layer, List.getD_eq_getElem?_getD, hrow, Option.getD_some] at hl
  generalize D.dir.getD (D.word.length - 1 + 1) [] = b at hl
  generalize D.dir.getD (D.word.length - 1) [] = t at hl ⊢
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
  cases e <;> simp [Elementary.ends] at hbot hne
  match t, b with
  | [], _ => simp [Sliced.orientedRow] at hl
  | [_], _ => simp [Sliced.orientedRow] at hl
  | [x, y], _ =>
    cases x <;> cases y <;> simp [Sliced.orientedRow] at hl <;>
      simp [upwardPoints, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl,
        Finset.filter_insert, Finset.filter_singleton]
  | _ :: _ :: _ :: _, _ => simp [Sliced.orientedRow] at hl

end MarkedSlicedDiagram

end BorderedKnot

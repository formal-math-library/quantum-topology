/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.TurnedCells
import Canon.Lemmas.StateSum.RowGap

/-!
# The weight of a level of coupons by segments

When every coupon has as many inputs as outputs, the coupons and the strands that pass stand at
the same slots above and below the level, and its coefficient between two turned rows is the
product over the segments of the entry of the coupon on the cells of its slots and of the equality
of the cells of the strands that pass.  The cells and the sides between them are read off the gaps.

## Main definitions

* `FieldTheoryResults.CouponRows.segStart`: the first slot of a segment.
* `FieldTheoryResults.CouponRows.segFactor`: the factor of a segment.

## Main results

* `FieldTheoryResults.CouponRows.segsKernel_eq_prod`, `FieldTheoryResults.CouponRows.levelKernel_segsKernel_eq_prod`:
  the product.
* `FieldTheoryResults.CouponRows.indexCells_getElem`, `FieldTheoryResults.CouponRows.endSide_take_indexCells`: the
  cells and the sides between them.
-/

open StateSum

universe u w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {J I₀ : Type*} {G : Type w} {ι : Type} {M : ℕ} (size : Fin M → ℕ)

/-- The first slot of a segment of a level. -/
def segStart (segs : List (Fin M ⊕ (G × ι))) (i : ℕ) : ℕ :=
  ((segs.take i).map (Sum.elim size fun _ => 1)).sum

theorem segStart_cons_succ (s : Fin M ⊕ (G × ι)) (segs : List (Fin M ⊕ (G × ι))) (i : ℕ) :
    segStart size (s :: segs) (i + 1) = Sum.elim size (fun _ => 1) s + segStart size segs i := by
  simp [segStart]

variable {k : Type u} [Field k] [DecidableEq J]
  (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k)

open scoped Classical in
/-- **The factor of a segment** that begins at the slot `p`. -/
def segFactor (v : J) (l l' : List (Cell J I₀)) (p : ℕ) : Fin M ⊕ (G × ι) → k
  | .inl c =>
    if endSide v (l'.take (p + size c)) = endSide v (l.take (p + size c)) then
      W c (endSide v (l.take p)) (endSide v (l.take (p + size c))) ((l.drop p).take (size c))
        ((l'.drop p).take (size c))
    else 0
  | .inr _ => if l[p]? = l'[p]? then 1 else 0

omit [DecidableEq J] in
theorem endSide_take_add (v : J) (l : List (Cell J I₀)) (a b : ℕ) :
    endSide v (l.take (a + b)) = endSide (endSide v (l.take a)) ((l.drop a).take b) := by
  rw [List.take_add, endSide_append]

/-- **A level of coupons is the product over its segments.** -/
theorem segsKernel_eq_prod (inputs outputs : Fin M → List (G × ι))
    (hin : ∀ c, (inputs c).length = size c) (hout : ∀ c, (outputs c).length = size c) :
    ∀ (segs : List (Fin M ⊕ (G × ι))) (v : J) (l l' : List (Cell J I₀)),
      l.length = segStart size segs segs.length → l'.length = segStart size segs segs.length →
      segsKernel inputs outputs W segs v l l' =
        ∏ i : Fin segs.length, segFactor size W v l l' (segStart size segs i) (segs.get i)
  | [], v, l, l', hl, hl' => by
    classical
    simp only [segStart, List.take_nil, List.map_nil, List.sum_nil] at hl hl'
    rw [List.length_eq_zero_iff] at hl hl'
    simp [segsKernel, hl, hl']
  | .inl c :: r, v, l, l', hl, hl' => by
    classical
    rw [List.length_cons, segStart_cons_succ, Sum.elim_inl] at hl hl'
    simp only [segsKernel, hin, hout, List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      segStart_cons_succ, Sum.elim_inl]
    have h0 : segStart size (.inl c :: r) 0 = 0 := rfl
    simp only [h0, segFactor, Nat.zero_add, List.drop_zero, List.take_zero, endSide]
    split_ifs with h
    · rw [segsKernel_eq_prod inputs outputs hin hout r _ _ _
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [List.get_eq_getElem]
      rcases r[(i : ℕ)] with c' | a
      · simp only [segFactor, Nat.add_assoc, endSide_take_add v l (size c),
          endSide_take_add v l' (size c), h, List.drop_drop]
      · simp only [segFactor]
        exact if_congr (by simp [List.getElem?_drop]) rfl rfl
    · simp
  | .inr a :: r, v, [], l', hl, hl' => by
    rw [List.length_cons, segStart_cons_succ, List.length_nil, Sum.elim_inr] at hl
    omega
  | .inr a :: r, v, _ :: _, [], hl, hl' => by
    rw [List.length_cons, segStart_cons_succ, List.length_nil, Sum.elim_inr] at hl'
    omega
  | .inr a :: r, v, y :: l, y' :: l', hl, hl' => by
    classical
    rw [List.length_cons, List.length_cons, segStart_cons_succ, Sum.elim_inr, Nat.add_comm 1]
      at hl hl'
    simp only [segsKernel, List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      segStart_cons_succ, Sum.elim_inr]
    have h0 : segStart size (.inr a :: r) 0 = 0 := rfl
    rw [h0]
    simp only [segFactor]
    rw [show (if (y :: l)[0]? = (y' :: l')[0]? then (1 : k) else 0) = if y = y' then 1 else 0 from
      if_congr (by simp) rfl rfl]
    split_ifs with h
    · subst h
      rw [segsKernel_eq_prod inputs outputs hin hout r _ _ _ (Nat.succ.inj hl) (Nat.succ.inj hl'),
        one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [List.get_eq_getElem]
      rcases r[(i : ℕ)] with c' | b
      · have e : segStart size r i + 1 + size c' = segStart size r i + size c' + 1 := by omega
        simp only [segFactor, Nat.add_comm 1 (segStart size r i), e, List.drop_succ_cons,
          List.take_succ_cons, endSide]
      · simp only [segFactor]
        exact if_congr (by simp [Nat.add_comm 1 (segStart size r i)]) rfl rfl
    · simp

open scoped Classical in
/-- **The coefficient of a level between two turned rows**: their outer triangles agree and the
segments give their factors. -/
theorem levelKernel_segsKernel_eq_prod (inputs outputs : Fin M → List (G × ι))
    (hin : ∀ c, (inputs c).length = size c) (hout : ∀ c, (outputs c).length = size c)
    (segs : List (Fin M ⊕ (G × ι))) {a b : ℕ} (ha : a = segStart size segs segs.length)
    (hb : b = segStart size segs segs.length) (q : RowIndex J I₀ a) (q' : RowIndex J I₀ b) :
    levelKernel (segsKernel inputs outputs W segs) q q' =
      if q'.1.1 = q.1.1 ∧ q'.2.1 0 = q.2.1 0 ∧ q'.2.1 2 = q.2.1 2 ∧ q'.2.1 3 = q.2.1 3 ∧
          (indexCells q').2 = (indexCells q).2 then
        ∏ i : Fin segs.length, segFactor size W q.1.1.2 (indexCells q).1 (indexCells q').1
          (segStart size segs i) (segs.get i)
      else 0 := by
  rw [levelKernel, segsKernel_eq_prod size W inputs outputs hin hout segs q.1.1.2 (indexCells q).1
    (indexCells q').1 ((length_cellsOf _ _).trans ha) ((length_cellsOf _ _).trans hb)]
  congr 1

omit [DecidableEq J] in
/-- The first slit after the triangle `f` and the cells of the others. -/
theorem cellsOf_getElem : ∀ {a : ℕ} (f : GapEnd J I₀) (x : Fin a → RowSlot J I₀) (l : Fin a),
    (cellsOf f x).1[(l : ℕ)]? = some
      (let g : GapEnd J I₀ := if _h : (l : ℕ) = 0 then f else
        ((x ⟨l - 1, by omega⟩).nextUp, (x ⟨l - 1, by omega⟩).nextLow,
          (x ⟨l - 1, by omega⟩).state 3)
      ⟨g.1, g.2.1, (x l).upRight, (x l).cut, (x l).across,
        ![g.2.2, (x l).state 0, (x l).state 1, (x l).state 2]⟩)
  | _ + 1, f, x, ⟨0, _⟩ => rfl
  | _ + 1, f, x, ⟨l + 1, h⟩ => by
    simp only [cellsOf, List.getElem?_cons_succ]
    rw [cellsOf_getElem _ (Fin.tail x) ⟨l, Nat.lt_of_succ_lt_succ h⟩]
    cases l <;> rfl

variable {n : ℕ} (x₀ : RowSlot J I₀)

omit [DecidableEq J] in
/-- A gap of an index of a row, after its slit. -/
theorem shift_succ_labels : ∀ (i : ℕ) (z : RowLabels J I₀),
    (z.shift (i + 1)).firstAcross = (z.slot i).across ∧
      (z.shift (i + 1)).firstUp = (z.slot i).nextUp ∧
      (z.shift (i + 1)).firstDown = (z.slot i).nextLow ∧
      (z.shift (i + 1)).state 1 = (z.slot i).state 3
  | 0, _ => ⟨rfl, rfl, rfl, rfl⟩
  | i + 1, z => shift_succ_labels i z.tail

omit [DecidableEq J] in
/-- **A cell of a turned row**: the triangle beside the left end is that of the gap before its
slit. -/
theorem indexCells_getElem (q : RowIndex J I₀ n) (l : Fin n) :
    (indexCells q).1[(l : ℕ)]? = some
      (let z := (q.labels x₀).shift l
      ⟨z.firstUp, z.firstDown, (q.2.2 l).upRight, (q.2.2 l).cut, (q.2.2 l).across,
        ![z.state 1, (q.2.2 l).state 0, (q.2.2 l).state 1, (q.2.2 l).state 2]⟩) := by
  rw [indexCells, cellsOf_getElem]
  obtain ⟨l, hl⟩ := l
  cases l with
  | zero => rfl
  | succ l =>
    obtain ⟨-, e₁, e₂, e₃⟩ := shift_succ_labels l (q.labels x₀)
    have es : (q.labels x₀).slot l = q.2.2 ⟨l, Nat.lt_of_succ_lt hl⟩ :=
      dif_pos (Nat.lt_of_succ_lt hl)
    simp [e₁, e₂, e₃, es]

omit [DecidableEq J] in
/-- **The side after some cells of a turned row** is that at the gap after their slits. -/
theorem endSide_take_indexCells (q : RowIndex J I₀ n) : ∀ p : ℕ, p ≤ n →
    endSide q.1.1.2 ((indexCells q).1.take p) = ((q.labels x₀).shift p).firstAcross
  | 0, _ => rfl
  | p + 1, h => by
    obtain ⟨e, -⟩ := shift_succ_labels p (q.labels x₀)
    rw [List.take_add_one, indexCells_getElem x₀ q ⟨p, h⟩, endSide_append, e]
    simp only [Option.toList_some, RowIndex.labels, slotsOfFin, endSide]
    rw [dif_pos (show p < n from h)]

omit [DecidableEq J] in
/-- **The last triangle of a turned row** is that of its last gap. -/
theorem indexCells_snd (q : RowIndex J I₀ n) :
    (indexCells q).2 = (((q.labels x₀).shift n).firstUp, ((q.labels x₀).shift n).firstDown,
      ((q.labels x₀).shift n).state 1) := by
  have key : ∀ {a : ℕ} (z : RowLabels J I₀) (x : Fin a → RowSlot J I₀),
      (∀ i : Fin a, z.slot i = x i) →
      (cellsOf (z.firstUp, z.firstDown, z.state 1) x).2 =
        ((z.shift a).firstUp, (z.shift a).firstDown, (z.shift a).state 1) := by
    intro a
    induction a with
    | zero => intro z x _; rfl
    | succ a ih =>
      intro z x hx
      have e := ih z.tail (Fin.tail x) fun i => hx i.succ
      have e₀ : z.slot 0 = x 0 := hx 0
      simp only [cellsOf, RowLabels.shift, ← e₀]
      exact e
  exact key (q.labels x₀) q.2.2 fun i => dif_pos i.isLt

end FieldTheoryResults.CouponRows

end

/-
The operations of a crossing on elements supported in a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Window
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWord

/-!
# A crossing on a window

On inputs given by data in a window around a crossing, the operations of both crossings put out
the elements that the rules of the window compute from the data; inputs without weight at the
crossing are not paired.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.crossingOf_op_nil`, `BorderedKnot.DDWindow.crossingOf_op_one`,
  `BorderedKnot.DDWindow.crossingOf_op_two`: no, one and two inputs.
-/

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra

variable {m k o w c : ℕ} {S : Finset ℕ}

/-- A pure element has the given data in a window. -/
structure HasData (o w : ℕ) (a : PureElement m k S) (T : List ℕ) (J : List Bool) : Prop where
  totalWeight : a.totalWeight = spreadWt o w T
  gens : a.gens = spreadGens o w J

theorem HasData.opposite {a : PureElement m k S} {T : List ℕ} {J : List Bool}
    (h : HasData o w a T J) : HasData o w a.opposite T J :=
  ⟨h.totalWeight, h.gens⟩

theorem HasData.mem_gens {a : PureElement m k S} {T : List ℕ} {J : List Bool}
    (h : HasData o w a T J) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ w) :
    o + t ∈ a.gens ↔ genAt J t = true := by
  rw [h.gens, mem_spreadGens, Nat.add_sub_cancel_left]
  exact ⟨(·.2.2), fun e => ⟨by omega, by omega, e⟩⟩

theorem HasData.monomial {a : PureElement m k S} {T : List ℕ} {J : List Bool}
    (h : HasData o w a T J) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ w) :
    a.weight (o + t) = monomial T J t := by
  have e := congrFun h.totalWeight (o + t)
  simp only [PureElement.totalWeight, spreadWt, show o < o + t ∧ o + t ≤ o + w by omega, and_self,
    if_true, Nat.add_sub_cancel_left, h.mem_gens h1 h2] at e
  simp only [DDWindow.monomial]
  omega

/-- The exchange at a crossing in the window. -/
theorem swap_add (c t : ℕ) : Equiv.swap (o + c) (o + c + 1) (o + t) = o + swapAt c t := by
  simp only [swapAt, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem mem_image_swap {i a : ℕ} {A : Finset ℕ} :
    a ∈ A.image (Equiv.swap i (i + 1)) ↔ Equiv.swap i (i + 1) a ∈ A := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ by simpa using hb, fun e => ⟨_, e, by simp⟩⟩

theorem upAt_image_swap (hc : 1 ≤ c) (hcw : c + 1 ≤ w) :
    upAt o w (S.image (Equiv.swap (o + c) (o + c + 1))) = upBelow w c (upAt o w S) := by
  refine List.map_congr_left fun s hs => ?_
  rw [List.mem_range] at hs
  have hb : 1 ≤ swapAt c (s + 1) ∧ swapAt c (s + 1) ≤ w := by
    simp only [swapAt]
    split_ifs <;> omega
  rw [genAt_upAt hb.1 hb.2, decide_eq_decide, mem_image_swap, ← swap_add, Nat.add_assoc o s 1]

theorem swapAt_bounds (hc : 1 ≤ c) (hcw : c + 1 ≤ w) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ w) :
    1 ≤ swapAt c t ∧ swapAt c t ≤ w := by
  simp only [swapAt]
  split_ifs <;> omega

/-- Whether a state of the slice above the crossing and one seen below it agree outside. -/
theorem sameOutside_lower (hc : 1 ≤ c) (hcw : c + 1 ≤ w) (X : CrossingState m k (o + c)) :
    SameOutside o w X.lower.1 X.upper.1 := by
  intro a ha
  obtain ⟨⟨q, y⟩, -, -⟩ := X
  have h0 : a ≠ o + c ∧ a ≠ o + c - 1 ∧ a ≠ o + c + 1 := by omega
  cases q <;> simp [CrossingState.lower, CrossingState.upper, Corner.lowerState, h0.1, h0.2.1,
    h0.2.2]

/-- The state below a crossing in the window. -/
theorem bitsAt_lower (hc : 1 ≤ c) (hcw : c + 1 ≤ w) (X : CrossingState m k (o + c)) :
    bitsAt o w X.lower.1 = lowerBits w c (bitsAt o w X.upper.1) X.corner := by
  obtain ⟨⟨q, y⟩, -, -⟩ := X
  cases q <;> simp only [CrossingState.lower, CrossingState.upper, CrossingState.corner,
    Corner.lowerState, lowerBits]
  all_goals
    refine List.map_congr_left fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [bit_bitsAt, show a ≤ w by omega, true_and, Finset.mem_insert, Finset.mem_erase,
      Nat.add_left_cancel_iff, show (o + a = o + c - 1 ↔ a = c - 1) by omega, ne_eq,
      show (o + a = o + c + 1 ↔ a = c + 1) by omega]
    split_ifs <;> simp [*] <;> omega

/-- Fitting is seen in the window. -/
theorem fits_iff (hc : 1 ≤ c) (hcw : c + 1 ≤ w) (u : Finset ℕ) (q : Corner) :
    fits c (bitsAt o w u) q = true ↔ q.Fits (o + c) u := by
  have h1 : o + c - 1 = o + (c - 1) := by omega
  cases q <;> simp [fits, Corner.Fits, bit_bitsAt, h1, show c ≤ w by omega,
    show c - 1 ≤ w by omega, show c + 1 ≤ w by omega, Nat.add_assoc]

variable (hc : 1 ≤ c) (hcw : c + 1 ≤ w) (hw : o + w ≤ m)
include hc hcw hw

/-- The sum of the surviving outputs. -/
noncomputable def outValue (x y : IdemState m k) (S₂ : Finset ℕ)
    (l : List (List ℕ × List Bool)) : SliceAlgebra m k S₂ :=
  ((l.filter fun r => isPure w (upAt o w S₂) (bitsAt o w x.1) (bitsAt o w y.1) r.1 r.2).map
    fun r => place o w x y r.1 r.2).sum

omit hc hcw hw in
theorem outValue_append (x y : IdemState m k) (S₂ : Finset ℕ)
    (l l' : List (List ℕ × List Bool)) :
    outValue (o := o) (w := w) x y S₂ (l ++ l') =
      outValue (o := o) (w := w) x y S₂ l + outValue (o := o) (w := w) x y S₂ l' := by
  simp [outValue, List.filter_append, List.map_append, List.sum_append]

omit hc hcw hw in
theorem outValue_nil (x y : IdemState m k) (S₂ : Finset ℕ) :
    outValue (o := o) (w := w) x y S₂ [] = 0 := rfl

/-- The output of an operation is the one of the window. -/
theorem crossingOutput_eq (X Y : CrossingState m k (o + c))
    (hXY : SameOutside o w X.upper.1 Y.upper.1) {T : List ℕ} {J : List Bool} {Tf : ℕ → ℕ}
    {Jf D : Finset ℕ} {d : ℕ} (hT : Tf = spreadWt o w T) (hJ : Jf = spreadGens o w J)
    (hD : ∀ t, 1 ≤ t → t ≤ w → (o + t ∈ D ↔ t = d)) :
    crossingOutput (S := S) (o + c) X Y Tf Jf D =
      outValue (o := o) (w := w) X.lower Y.lower _ (output w c X.corner Y.corner T J d).toList := by
  set J' := (List.range w).map fun s =>
    decide (swapAt c (s + 1) ≠ d) && genAt J (swapAt c (s + 1)) with hJ'
  set T' := (List.range w).map fun s =>
    (wtAt T (swapAt c (s + 1)) : ℤ) + shiftAt c (s + 1) X.corner Y.corner with hT'
  have hgens : (Jf \ D).image (Equiv.swap (o + c) (o + c + 1)) = spreadGens o w J' := by
    ext a
    rw [mem_image_swap, Finset.mem_sdiff, hJ]
    by_cases ha : o < a ∧ a ≤ o + w
    · obtain ⟨t, rfl⟩ : ∃ t, a = o + t := ⟨a - o, by omega⟩
      have hb := swapAt_bounds hc hcw (t := t) (by omega) (by omega)
      rw [swap_add, mem_spreadGens, mem_spreadGens, Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left, hJ', genAt_map_range _ (by omega) (by omega),
        Nat.sub_add_cancel (by omega), hD _ hb.1 hb.2]
      simp only [ha.1, ha.2, show o < o + swapAt c t by omega,
        show o + swapAt c t ≤ o + w by omega, true_and, Bool.and_eq_true, decide_eq_true_eq,
        and_comm]
    · have he : Equiv.swap (o + c) (o + c + 1) a = a :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rw [he, mem_spreadGens, mem_spreadGens]
      exact ⟨fun e => absurd ⟨e.1.1, e.1.2.1⟩ ha, fun e => absurd ⟨e.1, e.2.1⟩ ha⟩
  set F : ℕ → ℤ := fun t => (Tf (Equiv.swap (o + c) (o + c + 1) t) : ℤ) +
    if t = o + c then (X.corner.grading.1 - Y.corner.grading.1) / 2
    else if t = o + c + 1 then (X.corner.grading.2 - Y.corner.grading.2) / 2 else 0 with hF
  have hin : ∀ s < w, F (o + (s + 1)) = T'.getD s 0 := fun s hs => by
    have hb := swapAt_bounds hc hcw (t := s + 1) (by omega) (by omega)
    simp only [hF, hT', hT, swap_add, spreadWt, shiftAt, List.getD_eq_getElem?_getD,
      show o < o + swapAt c (s + 1) ∧ o + swapAt c (s + 1) ≤ o + w by omega, and_self, if_true,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hs, Option.map_some,
      Option.getD_some]
    simp only [Nat.add_assoc o c 1, Nat.add_left_cancel_iff]
  have hout : ∀ t, ¬ (o < t ∧ t ≤ o + w) → F t = 0 := fun t ht => by
    simp [hF, hT, spreadWt, Equiv.swap_apply_of_ne_of_ne (show t ≠ o + c by omega)
      (show t ≠ o + c + 1 by omega), ht, show t ≠ o + c by omega, show t ≠ o + c + 1 by omega]
  have hso : SameOutside o w X.lower.1 Y.lower.1 := fun a ha =>
    ((sameOutside_lower hc hcw X a ha).trans (hXY a ha)).trans (sameOutside_lower hc hcw Y a ha).symm
  change pureOf X.lower Y.lower F ((Jf \ D).image _) = _
  rw [hgens]
  simp only [output, ← hT', ← hJ']
  by_cases hpos : ∀ t, (if t ∈ spreadGens o w J' then (2 : ℤ) else 0) ≤ F t
  · have hnn : (T'.all fun v => decide (0 ≤ v)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq, hT', List.mem_map, List.mem_range]
      rintro v ⟨s, hs, rfl⟩
      have := hpos (o + (s + 1))
      rw [hin s hs] at this
      simp only [hT', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs,
        Option.map_some, Option.getD_some] at this
      split_ifs at this <;> omega
    rw [if_pos hnn]
    simp only [Option.toList_some]
    have hFT : ∀ t, F t = spreadWt o w (T'.map Int.toNat) t := fun t => by
      by_cases ht : o < t ∧ t ≤ o + w
      · obtain ⟨s, rfl⟩ : ∃ s, t = o + (s + 1) := ⟨t - o - 1, by omega⟩
        have := hpos (o + (s + 1))
        rw [hin s (by omega)] at this ⊢
        simp only [spreadWt, ht, and_self, if_true, Nat.add_sub_cancel_left, hT', List.map_map]
        rw [wtAt_map_range _ (by omega) (by omega)]
        simp only [hT', List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (show s < w by omega), Option.map_some, Option.getD_some,
          Function.comp_apply, Nat.add_sub_cancel] at this ⊢
        split_ifs at this <;> omega
      · simp [hout t ht, spreadWt, ht]
    have hJT : ∀ t, (if t ∈ spreadGens o w J' then 2 else 0) ≤
        spreadWt o w (T'.map Int.toNat) t := fun t => by
      have := hpos t
      rw [hFT t] at this
      split_ifs at * <;> omega
    have he : pureOf X.lower Y.lower F (spreadGens o w J') =
        (place o w X.lower Y.lower (T'.map Int.toNat) J' :
          SliceAlgebra m k (S.image (Equiv.swap (o + c) (o + c + 1)))) := by
      rw [place, elemOf]
      refine pureOf_eq _ _ _ _ _ fun t => ?_
      have := hJT t
      rw [hFT t]
      split_ifs at * <;> omega
    rw [he, outValue]
    by_cases hp : isPure w (upAt o w (S.image (Equiv.swap (o + c) (o + c + 1))))
        (bitsAt o w X.lower.1) (bitsAt o w Y.lower.1) (T'.map Int.toNat) J' = true
    · simp [hp]
    · rw [place_eq_zero_of_not_isPure hso hw hJT (Bool.eq_false_iff.2 hp)]
      simp [hp]
  · rw [pureOf, if_neg hpos]
    obtain ⟨t, ht⟩ := not_forall.1 hpos
    split_ifs with hnn
    swap
    · rfl
    have htw : o < t ∧ t ≤ o + w := by
      by_contra h
      refine ht ?_
      rw [hout t h, if_neg fun e => h ⟨(mem_spreadGens.1 e).1, (mem_spreadGens.1 e).2.1⟩]
    obtain ⟨s, rfl⟩ : ∃ s, t = o + (s + 1) := ⟨t - o - 1, by omega⟩
    rw [hin s (by omega)] at ht
    simp only [Option.toList_some, outValue]
    rw [List.filter_cons_of_neg, List.filter_nil]
    · rfl
    · intro hp
      have := ((List.all_eq_true.1 ((isPure_iff _ _ _ _ _).1 hp).2.2.1) s (List.mem_range.2 (by omega)))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have h0 := List.all_eq_true.1 hnn _ (List.mem_map.2 ⟨s, List.mem_range.2 (by omega), rfl⟩)
      refine ht ?_
      simp only [mem_spreadGens, Nat.add_sub_cancel_left, show o < o + (s + 1) by omega,
        show o + (s + 1) ≤ o + w by omega, true_and, hT', List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range (show s < w by omega), Option.map_some,
        Option.getD_some]
      have h1 := this.1.1
      simp only [hT', List.map_map, wtAt_map_range _ (show 1 ≤ s + 1 by omega)
        (show s + 1 ≤ w by omega), Function.comp_apply, Nat.add_sub_cancel] at h1
      simp only [decide_eq_true_eq] at h0
      split_ifs at h1 ⊢ <;> omega

variable (S)

/-- A positive crossing on one input. -/
theorem crossingOne_eq (X Y : CrossingState m k (o + c))
    (hXY : SameOutside o w X.upper.1 Y.upper.1) {a : PureElement m k S} {T : List ℕ}
    {J : List Bool} (ha : HasData o w a T J) :
    crossingOne (o + c) X a Y =
      outValue (o := o) (w := w) X.lower Y.lower _ (oneInput w c X.corner Y.corner T J) := by
  have hp := ha.monomial hc (show c ≤ w by omega)
  have hq := ha.monomial (show 1 ≤ c + 1 by omega) hcw
  have hgi := ha.mem_gens hc (show c ≤ w by omega)
  have hgj := ha.mem_gens (show 1 ≤ c + 1 by omega) hcw
  rw [← Nat.add_assoc] at hq hgj
  have h0 := crossingOutput_eq (S := S) hc hcw hw X Y hXY (D := ∅) (d := 0) ha.totalWeight ha.gens
    fun t h1 _ => by simp [show t ≠ 0 by omega]
  have hi := crossingOutput_eq (S := S) hc hcw hw X Y hXY (D := {o + c}) (d := c) ha.totalWeight
    ha.gens fun t _ _ => by simp
  have hj := crossingOutput_eq (S := S) hc hcw hw X Y hXY (D := {o + c + 1}) (d := c + 1)
    ha.totalWeight ha.gens fun t _ _ => by simp [Nat.add_assoc]
  simp only [crossingOne, oneInput, h0, hi, hj, hp, hq, hgi, hgj]
  cases hX : X.corner <;> cases hY : Y.corner <;>
    simp [crossingMoves, moves, outValue_append, outValue_nil,
      apply_ite (outValue (o := o) (w := w) X.lower Y.lower
        (S.image (Equiv.swap (o + c) (o + c + 1))))]
  all_goals simp only [← hp, ← hq]; congr

/-- A positive crossing on two inputs. -/
theorem crossingTwo_eq (X Y : CrossingState m k (o + c))
    (hXY : SameOutside o w X.upper.1 Y.upper.1) {a b : PureElement m k S} {T T' : List ℕ}
    {J J' : List Bool} (ha : HasData o w a T J) (hb : HasData o w b T' J') :
    crossingTwo (o + c) X a b Y =
      outValue (o := o) (w := w) X.lower Y.lower _
        (twoInputs w c X.corner Y.corner T J T' J') := by
  have hp := ha.monomial hc (show c ≤ w by omega)
  have hq := ha.monomial (show 1 ≤ c + 1 by omega) hcw
  have hp' := hb.monomial hc (show c ≤ w by omega)
  have hq' := hb.monomial (show 1 ≤ c + 1 by omega) hcw
  rw [← Nat.add_assoc] at hq hq'
  have h0 := crossingOutput_eq (S := S) hc hcw hw X Y hXY (D := ∅) (d := 0)
    (Tf := fun t => a.totalWeight t + b.totalWeight t) (Jf := a.gens ∪ b.gens)
    (T := addWt w T T') (J := unionGens w J J')
    (funext fun t => by rw [spreadWt_addWt, ha.totalWeight, hb.totalWeight])
    (by rw [spreadGens_unionGens, ha.gens, hb.gens]) fun t h1 _ => by simp [show t ≠ 0 by omega]
  have hd : Disjoint a.gens b.gens ↔ disjointGens w J J' = true := by
    rw [ha.gens, hb.gens, disjointGens_iff]
  simp only [crossingTwo, twoInputs, h0, hp, hq, hp', hq', hd]
  split_ifs <;> simp_all [outValue_nil]

omit hc hcw hw in
/-- Purity in a window does not see the order of the states. -/
theorem isPure_comm (up x y : List Bool) (T : List ℕ) (J : List Bool) :
    isPure w up x y T J = isPure w up y x T J := by
  have h1 : isClose w x y = isClose w y x := by
    simp only [isClose, Bool.and_comm]
  have h2 : hasRun w x y T J = hasRun w y x T J := by
    simp only [hasRun, Bool.and_comm (bit x _) (bit y _), eq_comm (a := count w x _)]
  simp only [isPure, h1, h2, eq_comm (a := count w x 0), ← Int.natAbs_neg ((count w x _ : ℤ) - _),
    neg_sub]

omit hc hcw hw in
theorem opposite_outValue (x y : IdemState m k) (S₂ : Finset ℕ) (l : List (List ℕ × List Bool)) :
    opposite (outValue (o := o) (w := w) x y S₂ l) = outValue (o := o) (w := w) y x S₂ l := by
  simp only [outValue, map_list_sum, List.map_map, isPure_comm (x := bitsAt o w x.1)]
  exact congrArg List.sum (List.map_congr_left fun r _ => opposite_place _ _)

/-- A crossing without input. -/
theorem crossingOf_op_nil (p : Bool) (X Y : CrossingState m k (o + c))
    (hXY : X.upper = Y.upper) :
    (crossingOf p m k S (o + c)).op (by cases p <;> exact X) [] (by cases p <;> exact Y) =
      outValue (o := o) (w := w) X.lower Y.lower _
        ((crossNone w (p, c) X.corner Y.corner).map fun d => (d.wt, d.gens)) := by
  have key : ∀ X Y : CrossingState m k (o + c), X.upper = Y.upper →
      (positiveCrossing m k S (o + c)).op X [] Y = outValue (o := o) (w := w) X.lower Y.lower _
        ((crossNone w (true, c) X.corner Y.corner).map fun d => (d.wt, d.gens)) := by
    intro X Y h
    have hout := crossingOutput_eq (S := S) hc hcw hw X Y (h ▸ fun _ _ => Iff.rfl)
      (T := List.replicate w 0) (J := noGens w) (Tf := fun _ => 0) (Jf := ∅) (D := ∅) (d := 0)
      (funext fun t => by
        simp [spreadWt, wtAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> simp)
      (Finset.eq_empty_of_forall_notMem fun t ht => by
        have := (mem_spreadGens.1 ht).2.2
        simp [noGens, genAt, List.getD_eq_getElem?_getD, List.getElem?_replicate] at this
        split_ifs at this <;> simp at this).symm
      fun t h1 _ => by simp [show t ≠ 0 by omega]
    simp only [positiveCrossing]
    rw [if_pos (show DAOperations.Composable X.upper [] Y.upper from h)]
    simp only [crossNone, if_true, hout]
    split_ifs <;> simp [outValue_nil, Function.comp_def]
  cases p
  · refine (congrArg opposite (key Y X hXY.symm)).trans ((opposite_outValue _ _ _ _).trans ?_)
    simp [crossNone]
  · exact key X Y hXY

/-- A crossing on one input. -/
theorem crossingOf_op_one (p : Bool) (X Y : CrossingState m k (o + c))
    (hXY : SameOutside o w X.upper.1 Y.upper.1) {a : PureElement m k S} (hl : a.left = X.upper)
    (hr : a.right = Y.upper) {T : List ℕ} {J : List Bool} (ha : HasData o w a T J) :
    (crossingOf p m k S (o + c)).op (by cases p <;> exact X) [a] (by cases p <;> exact Y) =
      outValue (o := o) (w := w) X.lower Y.lower _
        (if p then oneInput w c X.corner Y.corner T J else oneInput w c Y.corner X.corner T J) := by
  cases p
  · refine ((congrArg opposite ?_).trans (opposite_outValue _ _ _ _))
    exact (if_pos ⟨hr, hl⟩).trans
      (crossingOne_eq S hc hcw hw Y X (fun t ht => (hXY t ht).symm) ha.opposite)
  · exact (if_pos ⟨hl, hr⟩).trans (crossingOne_eq S hc hcw hw X Y hXY ha)

/-- A crossing on two inputs. -/
theorem crossingOf_op_two (p : Bool) (X Y : CrossingState m k (o + c))
    (hXY : SameOutside o w X.upper.1 Y.upper.1) {a b : PureElement m k S} (hl : a.left = X.upper)
    (hab : a.right = b.left) (hr : b.right = Y.upper) {T T' : List ℕ} {J J' : List Bool}
    (ha : HasData o w a T J) (hb : HasData o w b T' J') :
    (crossingOf p m k S (o + c)).op (by cases p <;> exact X) [a, b] (by cases p <;> exact Y) =
      outValue (o := o) (w := w) X.lower Y.lower _
        (if p then twoInputs w c X.corner Y.corner T J T' J'
          else twoInputs w c Y.corner X.corner T' J' T J) := by
  cases p
  · refine ((congrArg opposite ?_).trans (opposite_outValue _ _ _ _))
    exact (if_pos ⟨hr, hab, hl⟩).trans (crossingTwo_eq S hc hcw hw Y X
      (fun t ht => (hXY t ht).symm) hb.opposite ha.opposite)
  · exact (if_pos ⟨hl, hab.symm, hr⟩).trans (crossingTwo_eq S hc hcw hw X Y hXY ha hb)

end BorderedKnot.DDWindow

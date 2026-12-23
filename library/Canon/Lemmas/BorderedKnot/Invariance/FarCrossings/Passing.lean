/-
A crossing passed by data without weight at it.
-/
import Canon.Lemmas.BorderedKnot.CrossingNegative
import Canon.Lemmas.BorderedKnot.CrossingRule
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# A crossing passed by weights elsewhere

A crossing of either kind sends data without weight at it from one corner to the same corner
only, with unchanged data between the states below, and the order of two far crossings can be
exchanged on states.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.CrossingLocal.kindOp`: the operations of a crossing of either kind.
* `BorderedKnot.CrossingLocal.IsSquare`: the generators of two far crossings in both orders.

## Main results

* `BorderedKnot.CrossingLocal.extend_kindOp_pass`: data without weight at a crossing.
* `BorderedKnot.CrossingLocal.exists_isSquare`: exchanging the order.
-/

namespace BorderedKnot.CrossingLocal

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m k i j : ℕ} {S T T' : Finset ℕ} {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}

/-- The operations of a crossing of either kind, positive for `true`, on its states. -/
noncomputable def kindOp (p : Bool) (S : Finset ℕ) (X : CrossingState m k i)
    (as : List (PureElement m k S)) (Y : CrossingState m k i) :
    SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  if p then (positiveCrossing m k S i).op X as Y
  else opposite ((positiveCrossing m k S i).op Y (as.reverse.map PureElement.opposite) X)

/-- The positive kind. -/
theorem kindOp_true (X Y : CrossingState m k i) (as : List (PureElement m k S)) :
    kindOp true S X as Y = (positiveCrossing m k S i).op X as Y :=
  rfl

/-- The element with given data, or zero. -/
noncomputable abbrev dataElem (T : Finset ℕ) (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ) :
    SliceAlgebra m k T :=
  ofOption (PureElement.ofData x y W J)

/-- An algebra under another name of its upward points. -/
noncomputable abbrev renamePoints (h : T = T') :
    SliceAlgebra m k T ≃ₗ[ZMod 2] SliceAlgebra m k T' :=
  LinearEquiv.cast h

/-- Data under another name of the upward points. -/
theorem renamePoints_dataElem (h : T = T') :
    renamePoints h (dataElem T x y W J) = dataElem T' x y W J := by
  subst h
  rfl

/-- Turning round under another name of the upward points. -/
theorem renamePoints_opposite (h : T = T') (a : SliceAlgebra m k T) :
    renamePoints h (opposite a) = opposite (renamePoints h a) := by
  subst h
  rfl

/-- Data turned round. -/
theorem opposite_dataElem : opposite (dataElem T x y W J) = dataElem T y x W J := by
  rw [dataElem, opposite_ofOption, ← PureElement.ofData_opposite]

/-- The other kind of crossing has the operations turned round. -/
theorem kindOp_not (p : Bool) (X Y : CrossingState m k i) (as : List (PureElement m k S)) :
    kindOp (!p) S Y (as.reverse.map PureElement.opposite) X = opposite (kindOp p S X as Y) := by
  cases p <;>
    simp [kindOp, SliceAlgebra.opposite_opposite, List.map_reverse, List.map_map,
      Function.comp_def, PureElement.opposite_opposite]

/-- One input of the other kind of crossing. -/
theorem extend_kindOp_not (p : Bool) (X Y : CrossingState m k i) (a : SliceAlgebra m k S) :
    extend (fun u => kindOp (!p) S Y [u] X) (opposite a) =
      opposite (extend (fun u => kindOp p S X [u] Y) a) := by
  refine LinearMap.congr_fun
    (f := (extend fun u => kindOp (!p) S Y [u] X).comp opposite)
    (g := opposite.comp (extend fun u => kindOp p S X [u] Y)) (ext_basisElem fun u => ?_) a
  simpa [SliceAlgebra.opposite] using kindOp_not p X Y [u]

/-- Data have no weight and no exterior generator at a crossing. -/
structure IsClear (j : ℕ) (W : ℕ → ℕ) (J : Finset ℕ) : Prop where
  left_weight : W j = 0
  right_weight : W (j + 1) = 0
  left_gens : j ∉ J
  right_gens : j + 1 ∉ J

/-- States joined by a weight without values at a crossing count alike there. -/
theorem countFrom_of_clear {x y : Finset ℕ} (hP : Possible m x y W) (h : IsClear j W J) :
    countFrom x j = countFrom y j ∧ countFrom x (j + 1) = countFrom y (j + 1) := by
  have h1 := hP.min_le j
  have h2 := hP.min_le (j + 1)
  rw [h.left_weight] at h1
  rw [h.right_weight] at h2
  simp only [Nat.cast_zero, abs_nonpos_iff] at h1 h2
  omega

/-- The counts below two generators with the same corner differ as those above. -/
theorem countFrom_lower_sub (A A' : CrossingState m k j) (hc : A.corner = A'.corner) (t : ℕ) :
    countFrom A.lower.1 t - countFrom A'.lower.1 t =
      countFrom A.upper.1 t - countFrom A'.upper.1 t := by
  have e := countFrom_lowerState A.2.1.1 A.2.2 t
  have e' := countFrom_lowerState A'.2.1.1 A'.2.2 t
  rw [show A'.1.1 = A.1.1 from hc.symm] at e'
  change countFrom (A.1.1.lowerState j A.1.2.1) t - countFrom (A'.1.1.lowerState j A'.1.2.1) t =
    countFrom A.1.2.1 t - countFrom A'.1.2.1 t
  rw [show A'.1.1 = A.1.1 from hc.symm, e, e']
  ring

/-- A weight possible above a crossing is possible below generators with the same corner. -/
theorem possible_lower {A A' : CrossingState m k j} (hc : A.corner = A'.corner)
    (hP : Possible m A.upper.1 A'.upper.1 W) : Possible m A.lower.1 A'.lower.1 W where
  min_le t := by rw [countFrom_lower_sub A A' hc]; exact hP.min_le t
  parity t := by rw [countFrom_lower_sub A A' hc]; exact hP.parity t
  support := hP.support

/-- Without weight at a crossing the rule with one input keeps the corner. -/
theorem oneInput_zero_iff {X Y : Corner} {v w : Window} (hv : FitsWindow X v)
    (hw : FitsWindow Y w) (hI : gapI v w = 0) (hJ : gapJ v w = 0) :
    OneInput X Y v w 0 0 ↔ X = Y := by
  cases X <;> cases Y <;> simp [OneInput, Initial, hI, hJ, hw]

/-- A positive crossing passed by data without weight at it. -/
theorem extend_positive_pass (A A' : CrossingState m k j)
    (hP : Possible m A.upper.1 A'.upper.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m) (h : IsClear j W J) :
    extend (fun u => (positiveCrossing m k S j).op A [u] A') (dataElem S A.upper A'.upper W J) =
      if A.corner = A'.corner then dataElem _ A.lower A'.lower W J else 0 := by
  rw [extend_op_single hP hJ, if_pos ⟨rfl, rfl⟩, oneTerms,
    Finset.sum_eq_zero fun b _ => if_neg fun e => ?_, add_zero]
  swap
  · cases b
    exacts [h.right_gens e.1, h.left_gens e.1]
  obtain ⟨e1, e2⟩ := countFrom_of_clear hP h
  have hiff : HasOne A A' W ↔ A.corner = A'.corner := by
    rw [HasOne, h.left_weight, h.right_weight]
    exact_mod_cast oneInput_zero_iff (fitsWindow_upper A) (fitsWindow_upper A')
      (by simp only [gapI, atMid_windowAt, e1, sub_self])
      (by simp only [gapJ, windowAt, e2, sub_self])
  refine ite_congr (propext hiff) (fun hc => ?_) fun _ => rfl
  rw [termOut]
  have hW : outWeight j A A' W = W := funext fun t => by
    simp only [outWeight, outI, outJ, hc, h.left_weight, h.right_weight]
    split_ifs with e e'
    · subst e; simp [h.left_weight]
    · subst e'; simp [h.right_weight]
    · rfl
  have hJ' : J.image (Equiv.swap j (j + 1)) = J := by
    refine (Finset.image_congr fun t ht => ?_).trans Finset.image_id
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h.left_gens (e ▸ ht))
      fun e => h.right_gens (e ▸ ht)
  rw [hW, hJ']

/-- A crossing passed by data without weight at it. -/
theorem extend_kindOp_pass (p : Bool) (A A' : CrossingState m k j)
    (hP : Possible m A.upper.1 A'.upper.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m) (h : IsClear j W J) :
    extend (fun u => kindOp p S A [u] A') (dataElem S A.upper A'.upper W J) =
      if A.corner = A'.corner then dataElem _ A.lower A'.lower W J else 0 := by
  cases p
  · have hP' : Possible m A'.upper.1 A.upper.1 W :=
      ⟨fun t => by rw [abs_sub_comm]; exact hP.min_le t, fun t => by
        have e := hP.parity t
        rw [Int.even_iff] at e ⊢
        omega, hP.support⟩
    have e := extend_kindOp_not true A' A (dataElem S A'.upper A.upper W J)
    rw [opposite_dataElem] at e
    refine e.trans ?_
    simp only [kindOp, if_true, extend_positive_pass A' A hP' hJ h]
    by_cases hc : A.corner = A'.corner
    · rw [if_pos hc, if_pos hc.symm, opposite_dataElem]
    · rw [if_neg hc, if_neg (Ne.symm hc), map_zero]
  · simpa [kindOp] using extend_positive_pass A A' hP hJ h

/-- A crossing passed by an element without weight at it. -/
theorem kindOp_pass (p : Bool) (A A' : CrossingState m k j) (a : PureElement m k S)
    (hl : a.left = A.upper) (hr : a.right = A'.upper) (h : IsClear j a.weight a.gens) :
    kindOp p S A [a] A' =
      if A.corner = A'.corner then dataElem _ A.lower A'.lower a.weight a.gens else 0 := by
  have hP := possible_weight a
  rw [hl, hr] at hP
  have e := extend_kindOp_pass p A A' hP a.gens_subset h
  rwa [dataElem, ← hl, ← hr, PureElement.ofData_self, ofOption, extend_basisElem] at e

/-- Two crossings with no point in common. -/
def IsFar (i j : ℕ) : Prop :=
  i + 2 ≤ j ∨ j + 2 ≤ i

/-- Being far is symmetric. -/
theorem IsFar.symm (h : IsFar i j) : IsFar j i :=
  Or.symm h

/-- The generators of two far crossings in the two orders: `A` above `B`, and `B₀` above `A₁`. -/
structure IsSquare (A : CrossingState m k j) (B B₀ : CrossingState m k i)
    (A₁ : CrossingState m k j) : Prop where
  top : B₀.upper = A.upper
  middle : B.upper = A.lower
  middle' : A₁.upper = B₀.lower
  corner : B₀.corner = B.corner
  corner' : A₁.corner = A.corner

/-- The fitting and the states below two far corners do not depend on their order. -/
theorem fits_lowerState_comm (hi : 1 ≤ i) (hj : 1 ≤ j) (hf : IsFar i j) {q q' : Corner}
    {z : Finset ℕ} (hq : q.Fits i z) (hq' : q'.Fits j (q.lowerState i z)) :
    q'.Fits j z ∧ q.Fits i (q'.lowerState j z) ∧
      q'.lowerState j (q.lowerState i z) = q.lowerState i (q'.lowerState j z) := by
  have h1 : i ≠ j ∧ i + 1 ≠ j ∧ i - 1 ≠ j ∧ j + 1 ≠ i ∧ j - 1 ≠ i := by
    rcases hf with h | h <;> omega
  refine ⟨?_, ?_, ?_⟩
  · cases q <;> cases q' <;>
      simp only [Corner.lowerState, Corner.Fits, Finset.mem_insert, Finset.mem_erase, ne_eq]
        at hq hq' ⊢ <;>
      grind
  · cases q <;> cases q' <;>
      simp only [Corner.lowerState, Corner.Fits, Finset.mem_insert, Finset.mem_erase, ne_eq]
        at hq hq' ⊢ <;>
      grind
  · ext a
    cases q <;> cases q' <;>
      simp only [Corner.lowerState, Corner.Fits, Finset.mem_insert, Finset.mem_erase, ne_eq]
        at hq hq' ⊢ <;>
      grind

/-- Every generator in one order gives one in the other. -/
theorem exists_isSquare (hf : IsFar i j) (A : CrossingState m k j) (B : CrossingState m k i)
    (h : B.upper = A.lower) : ∃ B₀ A₁, IsSquare A B B₀ A₁ := by
  have hB : B.corner.Fits i A.lower.1 := h ▸ B.2.2
  obtain ⟨h0, h1, -⟩ := fits_lowerState_comm A.2.1.1 B.2.1.1 hf.symm A.2.2 hB
  refine ⟨⟨(B.corner, A.upper), B.2.1, h0⟩, ?_⟩
  exact ⟨⟨(A.corner, CrossingState.lower ⟨(B.corner, A.upper), B.2.1, h0⟩), A.2.1, h1⟩,
    rfl, h, rfl, rfl, rfl⟩

variable {A A₁ : CrossingState m k j} {B B₀ : CrossingState m k i}

/-- The states below agree. -/
theorem IsSquare.bottom (hf : IsFar i j) (h : IsSquare A B B₀ A₁) : A₁.lower = B.lower := by
  have hA₁ : A.corner.Fits j (B.corner.lowerState i A.upper.1) := by
    have e := A₁.2.2
    change A₁.corner.Fits j A₁.upper.1 at e
    rw [h.middle', h.corner'] at e
    change A.corner.Fits j (B₀.corner.lowerState i B₀.upper.1) at e
    rwa [h.corner, h.top] at e
  have hB : B.corner.Fits i A.upper.1 := by
    have e := B₀.2.2
    change B₀.corner.Fits i B₀.upper.1 at e
    rwa [h.corner, h.top] at e
  refine Subtype.ext ?_
  change A₁.corner.lowerState j A₁.upper.1 = B.corner.lowerState i B.upper.1
  rw [h.middle', h.corner', h.middle]
  change A.corner.lowerState j (B₀.corner.lowerState i B₀.upper.1) =
    B.corner.lowerState i (A.corner.lowerState j A.upper.1)
  rw [h.corner, h.top]
  exact (fits_lowerState_comm B.2.1.1 A.2.1.1 hf hB hA₁).2.2

/-- A square read in the other order. -/
theorem IsSquare.symm (h : IsSquare A B B₀ A₁) : IsSquare B₀ A₁ A B :=
  ⟨h.top.symm, h.middle', h.middle, h.corner'.symm, h.corner.symm⟩

/-- The upward points after two far exchanges do not depend on their order. -/
theorem image_swap_comm (hf : IsFar i j) (S : Finset ℕ) :
    (S.image (Equiv.swap j (j + 1))).image (Equiv.swap i (i + 1)) =
      (S.image (Equiv.swap i (i + 1))).image (Equiv.swap j (j + 1)) := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun t _ => ?_
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  rcases hf with h | h <;> split_ifs <;> omega

end BorderedKnot.CrossingLocal

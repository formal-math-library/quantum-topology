/-
The structure equation of the bimodule of a positive crossing.
-/
import Canon.Lemmas.BorderedKnot.CrossingComposites
import Canon.Lemmas.BorderedKnot.ShortInputs
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The structure equation of a positive crossing

For each set of exterior generators that remain, the terms of the structure equation have one
output, and by the local relations their number is even or that output vanishes.  With five or
more inputs there are no terms at all.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.positiveCrossing_structure_eq`: the structure equation.
-/

namespace BorderedKnot

namespace CrossingLocal

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k i : ℕ} {S : Finset ℕ}

/-- Runs given for the criterion may be weakened. -/
theorem dead_mono {X Y : Corner} {x y : Window} {p q : ℤ} {L R L' R' : Prop} (hL : L → L')
    (hR : R → R') (h : Dead X Y x y p q L R) : Dead X Y x y p q L' R' := by
  simp only [Dead, Window.Killed] at *
  grind (splits := 40) only

/-- One input ends in south only from south. -/
theorem south_of_oneInput {X : Corner} {x y : Window} {p q : ℤ}
    (h : OneInput X .south x y p q) : X = .south := by
  obtain ⟨-, h | h⟩ := h
  · exact absurd h (by cases X <;> simp [Initial])
  · exact h.1

/-- The marks of equivalent conditions agree. -/
theorem mark_congr {P Q : Prop} (h : P ↔ Q) : mark P = mark Q := by rw [propext h]

/-- Twice the same mark. -/
theorem mark_add_self (P : Prop) : mark P + mark P = 0 := CharTwo.add_self_eq_zero _

/-- A sum over the four corners. -/
theorem sum_corner {V : Type*} [AddCommMonoid V] (f : Corner → V) :
    ∑ q, f q = f .north + f .south + f .west + f .east := by
  rw [show (Finset.univ : Finset Corner) = {.north, .south, .west, .east} from rfl]
  simp [add_assoc]

/-- Exactly west and east lead to south without input. -/
theorem noInput_corners :
    (NoInput .west ∧ NoInput .east) ∧ ¬ NoInput .north ∧ ¬ NoInput .south := by
  simp [NoInput]

/-- Two iterated sums over a set and its entries. -/
theorem sum_erase_mem {V : Type*} [AddCommMonoid V] (J : Finset ℕ) (v : ℕ) (f : ℕ → V) :
    (∑ j ∈ J, if v ∈ J.erase j then f j else 0) = if v ∈ J then ∑ j ∈ J.erase v, f j else 0 := by
  by_cases hv : v ∈ J
  · rw [if_pos hv, ← Finset.sum_erase_add J _ hv, if_neg (Finset.notMem_erase v J), add_zero]
    exact Finset.sum_congr rfl fun j hj =>
      if_pos (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, hv⟩)
  · rw [if_neg hv]
    exact Finset.sum_eq_zero fun j _ => if_neg fun h => hv (Finset.mem_of_mem_erase h)

/-- Raisings commute. -/
theorem raise_comm (a b : ℕ) (W : ℕ → ℕ) :
    SlicePure.raise a (SlicePure.raise b W) = SlicePure.raise b (SlicePure.raise a W) :=
  funext fun _ => add_right_comm _ _ _

/-- Raising one of two weights raises their sum. -/
theorem raise_add (j : ℕ) (W W' : ℕ → ℕ) :
    (fun t => SlicePure.raise j W t + W' t) = SlicePure.raise j (fun t => W t + W' t) ∧
      (fun t => W t + SlicePure.raise j W' t) = SlicePure.raise j (fun t => W t + W' t) :=
  ⟨funext fun _ => add_right_comm _ _ _, funext fun _ => (add_assoc _ _ _).symm⟩

/-- Raising away from the crossing is not seen in the window. -/
theorem raise_away {j i : ℕ} (h : j ≠ i) (h' : j ≠ i + 1) (W : ℕ → ℕ) :
    SlicePure.raise j W i = W i ∧ SlicePure.raise j W (i + 1) = W (i + 1) := by
  simp [SlicePure.raise, Ne.symm h, Ne.symm h']

/-- The differential of a pure element through data. -/
theorem differential_basisElem (a : PureElement m k S) :
    differential (basisElem a) = ∑ j ∈ a.gens,
      ofOption (PureElement.ofData (S := S) a.left a.right (SlicePure.raise j a.weight)
        (a.gens.erase j)) := by
  rw [differential, extend_basisElem]
  exact Finset.sum_congr rfl fun j hj => by rw [PureElement.deriv, if_pos hj]

/-- The operation on the differential of a single input. -/
theorem extend_op_differential (X Y : CrossingState m k i) (a : PureElement m k S) :
    extend (fun u => (positiveCrossing m k S i).op X [u] Y) (differential (basisElem a)) =
      if a.left = X.upper ∧ a.right = Y.upper then
        ∑ j ∈ a.gens, oneTerms S X Y (SlicePure.raise j a.weight) (a.gens.erase j) else 0 := by
  rw [differential_basisElem, map_sum]
  refine (Finset.sum_congr rfl fun j hj => extend_op_single
    ((possible_weight a).raise (Finset.mem_inter.1 (a.gens_subset hj)).2)
    ((Finset.erase_subset _ _).trans a.gens_subset) X Y).trans ?_
  split_ifs <;> simp

/-- The differential of the terms with one input. -/
theorem differential_oneTerms {X Y : CrossingState m k i} {W : ℕ → ℕ} {J : Finset ℕ}
    (hP : Possible m X.upper.1 Y.upper.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m) :
    differential (oneTerms S X Y W J) =
      (∑ j ∈ J, mark (HasOne X Y W) • termOut S i X Y (SlicePure.raise j W) (J.erase j)) +
      ∑ b : Bool, if side i b ∈ J then ∑ j ∈ J.erase (side i b), mark (HasRemoving b X Y W) •
        termOut S i X Y (SlicePure.raise j (SlicePure.raise (side i b) W))
          ((J.erase (side i b)).erase j) else 0 := by
  rw [oneTerms, map_add, map_sum]
  refine congr_arg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
  · by_cases h : HasOne X Y W
    · rw [if_pos h, differential_termOut (h.outOK hP) hJ]
      simp only [mark_of h, one_smul]
    · rw [if_neg h, map_zero]
      simp only [mark_of_not h, zero_smul, Finset.sum_const_zero]
  · by_cases hv : side i b ∈ J
    · by_cases h : HasRemoving b X Y W
      · rw [if_pos ⟨hv, h⟩, if_pos hv,
          differential_termOut (h.outOK hP) ((Finset.erase_subset _ _).trans hJ)]
        simp only [mark_of h, one_smul]
      · rw [if_neg fun a => h a.2, if_pos hv, map_zero]
        simp only [mark_of_not h, zero_smul, Finset.sum_const_zero]
    · simp [hv]

/-- The structure equation holds without input. -/
theorem relation_no_input (X Y : CrossingState m k i) :
    (positiveCrossing m k S i).relation X [] Y = 0 := by
  refine (relation_nil (positiveCrossing m k S i) X Y).trans ?_
  change differential ((positiveCrossing m k S i).op X [] Y) +
    ∑ Z : CrossingState m k i, posOp S X [] Z * posOp S Z [] Y = 0
  rw [Finset.sum_eq_zero fun Z _ => ?_, add_zero, op_nil]
  · split_ifs with h
    · rw [differential_termOut (outOK_noInput h.1 h.2.1 h.2.2) (Finset.empty_subset _),
        Finset.sum_empty]
    · exact map_zero _
  · rw [posOp_nil, posOp_nil]
    split_ifs with h1 h2 <;> try simp
    exact absurd (h1.2.1 ▸ h2.1) noInput_corners.2.2

/-- The structure equation with one input. -/
theorem relation_one_input (X Y : CrossingState m k i) (a : PureElement m k S) :
    (positiveCrossing m k S i).relation X [a] Y = 0 := by
  refine (relation_single (positiveCrossing m k S i) X a Y).trans ?_
  change differential ((positiveCrossing m k S i).op X [a] Y) +
      extend (fun b => (positiveCrossing m k S i).op X [b] Y) (differential (basisElem a)) +
      (∑ Z : CrossingState m k i, posOp S X [] Z * posOp S Z [a] Y +
        ∑ Z : CrossingState m k i, posOp S X [a] Z * posOp S Z [] Y) = 0
  rw [op_single, extend_op_differential, sum_nil_single, sum_single_nil]
  by_cases hc : a.left = X.upper ∧ a.right = Y.upper
  swap
  · simp [hc]
  rw [if_pos hc, if_pos hc, if_pos hc, if_pos hc]
  obtain ⟨hl, hr⟩ := hc
  have hadm := admissible_pure (i := i) a X.2.1.1
  rw [hl, hr] at hadm
  have hP : Possible m X.upper.1 Y.upper.1 a.weight := hl ▸ hr ▸ possible_weight a
  rw [differential_oneTerms hP a.gens_subset]
  set W := a.weight
  set J := a.gens
  have hy := bits_windowAt i Y.upper.1
  have hX := fitsWindow_upper X
  have hY := fitsWindow_upper Y
  have hext : ∑ j ∈ J, oneTerms S X Y (SlicePure.raise j W) (J.erase j) =
      (∑ j ∈ J, mark (HasOne X Y (SlicePure.raise j W)) •
        termOut S i X Y (SlicePure.raise j W) (J.erase j)) +
      ∑ b : Bool, if side i b ∈ J then ∑ j ∈ J.erase (side i b),
        mark (HasRemoving b X Y (SlicePure.raise j W)) •
          termOut S i X Y (SlicePure.raise j (SlicePure.raise (side i b) W))
            ((J.erase (side i b)).erase j) else 0 := by
    simp only [oneTerms]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ite_eq_mark_smul _ _)
      (Finset.sum_congr rfl fun b _ => ?_)
    rw [← sum_erase_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : side i b ∈ J.erase j
    · rw [if_pos h, raise_comm j, Finset.erase_right_comm (a := side i b) (b := j),
        ← ite_eq_mark_smul]
      simp [h]
    · simp [h]
  have hcancel : ∀ b : Bool, (if side i b ∈ J then ∑ j ∈ J.erase (side i b),
      (mark (HasRemoving b X Y W) + mark (HasRemoving b X Y (SlicePure.raise j W))) •
        termOut S i X Y (SlicePure.raise j (SlicePure.raise (side i b) W))
          ((J.erase (side i b)).erase j) else 0) =
      if side i b ∈ J ∧ side i (!b) ∈ J then
        (mark (HasRemoving b X Y W) +
            mark (HasRemoving b X Y (SlicePure.raise (side i (!b)) W))) •
          termOut S i X Y (SlicePure.raise (side i false) (SlicePure.raise (side i true) W))
            ((J.erase (side i true)).erase (side i false)) else 0 := fun b => by
    by_cases hv : side i b ∈ J
    · rw [if_pos hv, sum_side i _ _ fun j _ h h' => by
        rw [mark_congr (P := HasRemoving b X Y (SlicePure.raise j W))
          (Q := HasRemoving b X Y W) (by simp [HasRemoving, raise_away h h']),
          mark_add_self, zero_smul], Fintype.sum_bool]
      cases b
      · rw [if_neg (c := side i false ∈ _) (by simp), add_zero, raise_comm,
          Finset.erase_right_comm (a := side i false)]
        simp [side, Finset.mem_erase, (show i + 1 ∈ J from hv)]
      · rw [if_neg (c := side i true ∈ _) (by simp), zero_add]
        simp [side, Finset.mem_erase, (show i ∈ J from hv)]
    · simp [hv]
  have hkeep : (mark (NoInput X.corner ∧ OneInput .south Y.corner (windowAt i X.upper.1)
        (windowAt i Y.upper.1) (W i) (W (i + 1))) +
      mark (Y.corner = .south ∧ OneInput X.corner .west (windowAt i X.upper.1)
        (windowAt i Y.upper.1) (W i) (W (i + 1))) +
      mark (Y.corner = .south ∧ OneInput X.corner .east (windowAt i X.upper.1)
        (windowAt i Y.upper.1) (W i) (W (i + 1)))) • termOut S i X Y W J = 0 := by
    simp only [mark, ← Int.cast_add]
    exact cast_smul_eq_zero ((count_one hy hX hY hadm).imp_right fun hd =>
      termOut_eq_zero_of_killed (dead_mono False.elim False.elim hd))
  have hone : ∀ b : Bool, (mark (HasOne X Y W) +
      mark (HasOne X Y (SlicePure.raise (side i b) W)) +
      mark (NoInput X.corner ∧ Removing b Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1)
        (W i + riseI b) (W (i + 1) + riseJ b)) +
      mark (Y.corner = .south ∧ X.corner = .south ∧ Removing b .west (windowAt i X.upper.1)
        (windowAt i Y.upper.1) (W i + riseI b) (W (i + 1) + riseJ b)) +
      mark (Y.corner = .south ∧ X.corner = .south ∧ Removing b .east (windowAt i X.upper.1)
        (windowAt i Y.upper.1) (W i + riseI b) (W (i + 1) + riseJ b))) •
      termOut S i X Y (SlicePure.raise (side i b) W) (J.erase (side i b)) = 0 := fun b => by
    simp only [mark, HasOne, (raise_side b W).1, (raise_side b W).2, and_left_comm, ← Int.cast_add]
    exact cast_smul_eq_zero (((count_one_remove b hy hX hY hadm).imp_left fun h => by
      simpa only [and_left_comm] using h).imp_right fun hd =>
      termOut_eq_zero_of_killed (dead_mono False.elim False.elim (by
        rw [(raise_side b W).1, (raise_side b W).2]; exact hd)))
  have hboth : (mark (HasRemoving true X Y W) +
      mark (HasRemoving true X Y (SlicePure.raise (side i false) W)) +
      (mark (HasRemoving false X Y W) +
        mark (HasRemoving false X Y (SlicePure.raise (side i true) W)))) •
      termOut S i X Y (SlicePure.raise (side i false) (SlicePure.raise (side i true) W))
        ((J.erase (side i true)).erase (side i false)) = 0 := by
    by_cases hS : X.corner = .south
    swap
    · simp [HasRemoving, hS, mark_of_not]
    have h1 := raise_side (i := i) true W
    have h2 := raise_side (i := i) false W
    simp only [riseI, riseJ, if_true, Bool.false_eq_true, if_false, add_zero] at h1 h2
    simp only [mark, HasRemoving, hS, true_and, h1.1, h1.2, h2.1, h2.2, riseI, riseJ, if_true,
      Bool.false_eq_true, if_false, add_zero, ← Int.cast_add, ← add_assoc]
    exact cast_smul_eq_zero ((count_one_remove_both (x := windowAt i X.upper.1) hY).imp_right
      fun hd => termOut_eq_zero_of_killed (dead_mono False.elim False.elim (by
        rw [(raise_side false _).1, (raise_side false _).2, h1.1, h1.2, hS]
        simpa [riseI, riseJ] using hd)))
  have hcancel' : (∑ j ∈ J, (mark (HasOne X Y W) + mark (HasOne X Y (SlicePure.raise j W))) •
      termOut S i X Y (SlicePure.raise j W) (J.erase j)) =
      ∑ b : Bool, if side i b ∈ J then
        (mark (HasOne X Y W) + mark (HasOne X Y (SlicePure.raise (side i b) W))) •
          termOut S i X Y (SlicePure.raise (side i b) W) (J.erase (side i b)) else 0 :=
    sum_side i _ _ fun j _ h h' => by
      rw [mark_congr (P := HasOne X Y (SlicePure.raise j W)) (Q := HasOne X Y W)
        (by simp [HasOne, raise_away h h']), mark_add_self, zero_smul]
  rw [hext]
  have e1 := hcancel true
  have e2 := hcancel false
  have f1 := hone true
  have f2 := hone false
  rw [Finset.sum_congr rfl fun j _ => add_smul _ _ _, Finset.sum_add_distrib] at hcancel'
  simp only [Bool.not_true, Bool.not_false] at e1 e2
  simp only [Fintype.sum_bool, sum_corner, noInput_corners.1.1, noInput_corners.1.2,
    noInput_corners.2.1, noInput_corners.2.2, false_and, and_false, true_and, if_false, add_zero,
    zero_add] at hcancel' hkeep f1 f2 ⊢
  by_cases h1 : side i true ∈ J <;> by_cases h2 : side i false ∈ J <;>
    simp only [h1, h2, if_true, if_false, true_and, and_self, false_and, and_false, add_zero,
      zero_add, add_smul, Finset.sum_add_distrib] at hcancel' e1 e2 hkeep hboth f1 f2 ⊢ <;>
    simp only [ite_eq_mark_smul] <;>
    first
      | linear_combination (norm := module) hcancel' + e1 + e2 + hkeep + hboth + f1 + f2
      | linear_combination (norm := module) hcancel' + e1 + hkeep + f1
      | linear_combination (norm := module) hcancel' + e2 + hkeep + f2
      | linear_combination (norm := module) hcancel' + hkeep

/-- The mark of a conjunction. -/
theorem mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [mark_of, mark_of_not, hP, hQ]

/-- Removal never ends in south. -/
theorem not_removing_south {b : Bool} {x y : Window} {p q : ℤ} :
    ¬ Removing b .south x y p q := by
  rintro ⟨-, h⟩
  cases b <;> exact h

/-- The operation with two inputs on the differential of the first. -/
theorem extend_op_differential_first (X Y : CrossingState m k i) (a c : PureElement m k S) :
    extend (fun u => (positiveCrossing m k S i).op X [u, c] Y) (differential (basisElem a)) =
      if a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper then
        ∑ j ∈ a.gens, twoTerms S X a.right Y (SlicePure.raise j a.weight) c.weight
          (a.gens.erase j) c.gens else 0 := by
  rw [differential_basisElem, map_sum]
  refine (Finset.sum_congr rfl fun j hj => extend_op_first
    ((possible_weight a).raise (Finset.mem_inter.1 (a.gens_subset hj)).2)
    ((Finset.erase_subset _ _).trans a.gens_subset) c X Y).trans ?_
  split_ifs <;> simp

/-- The operation with two inputs on the differential of the second. -/
theorem extend_op_differential_second (X Y : CrossingState m k i) (a c : PureElement m k S) :
    extend (fun u => (positiveCrossing m k S i).op X [a, u] Y) (differential (basisElem c)) =
      if a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper then
        ∑ j ∈ c.gens, twoTerms S X a.right Y a.weight (SlicePure.raise j c.weight)
          a.gens (c.gens.erase j) else 0 := by
  rw [differential_basisElem, map_sum]
  refine (Finset.sum_congr rfl fun j hj => extend_op_second
    ((possible_weight c).raise (Finset.mem_inter.1 (c.gens_subset hj)).2)
    ((Finset.erase_subset _ _).trans c.gens_subset) a X Y).trans ?_
  split_ifs <;> simp

/-- The operation with one input on a product. -/
theorem extend_op_mul (X Y : CrossingState m k i) (a c : PureElement m k S) :
    extend (fun u => (positiveCrossing m k S i).op X [u] Y) (basisElem a * basisElem c) =
      if a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper then
        if Disjoint a.gens c.gens then
          oneTerms S X Y (fun t => a.weight t + c.weight t) (a.gens ∪ c.gens) else 0
      else 0 := by
  rw [mul_def, mulHom_basisElem, PureElement.mul]
  by_cases h : a.right = c.left ∧ Disjoint a.gens c.gens
  · rw [if_pos h]
    refine (extend_op_single ((possible_weight a).add (h.1 ▸ possible_weight c))
      (Finset.union_subset a.gens_subset c.gens_subset) X Y).trans ?_
    rw [if_pos h.2]
    exact ite_congr (propext ⟨fun e => ⟨e.1, h.1.symm, e.2⟩, fun e => ⟨e.1, e.2.2⟩⟩)
      (fun _ => rfl) fun _ => rfl
  · rw [if_neg h, ofOption, map_zero]
    split_ifs with e d
    · exact absurd ⟨e.2.1.symm, d⟩ h
    all_goals rfl

/-- The differential of the term with two inputs. -/
theorem differential_twoTerms {X Y : CrossingState m k i} {z : IdemState m k} {W W' : ℕ → ℕ}
    {J J' : Finset ℕ} (hP : Possible m X.upper.1 z.1 W) (hP' : Possible m z.1 Y.upper.1 W')
    (hJ : J ⊆ S ∩ Finset.Icc 1 m) (hJ' : J' ⊆ S ∩ Finset.Icc 1 m) :
    differential (twoTerms S X z Y W W' J J') =
      ∑ j ∈ J ∪ J', mark (HasTwo X z Y W W' ∧ Disjoint J J') •
        termOut S i X Y (SlicePure.raise j fun t => W t + W' t) ((J ∪ J').erase j) := by
  rw [twoTerms]
  by_cases h : HasTwo X z Y W W' ∧ Disjoint J J'
  · rw [if_pos h, differential_termOut (h.1.outOK hP hP') (Finset.union_subset hJ hJ')]
    simp only [mark_of h, one_smul]
  · rw [if_neg h, map_zero]
    simp only [mark_of_not h, zero_smul, Finset.sum_const_zero]

/-- The structure equation with two inputs. -/
theorem relation_two_inputs (X Y : CrossingState m k i) (a c : PureElement m k S) :
    (positiveCrossing m k S i).relation X [a, c] Y = 0 := by
  refine (relation_pair (positiveCrossing m k S i) X a c Y).trans ?_
  change differential ((positiveCrossing m k S i).op X [a, c] Y) +
      (extend (fun u => (positiveCrossing m k S i).op X [u, c] Y) (differential (basisElem a)) +
        extend (fun u => (positiveCrossing m k S i).op X [a, u] Y) (differential (basisElem c))) +
      extend (fun u => (positiveCrossing m k S i).op X [u] Y) (basisElem a * basisElem c) +
      (∑ Z : CrossingState m k i, posOp S X [] Z * posOp S Z [a, c] Y +
        ∑ Z : CrossingState m k i, posOp S X [a] Z * posOp S Z [c] Y +
        ∑ Z : CrossingState m k i, posOp S X [a, c] Z * posOp S Z [] Y) = 0
  rw [op_pair, extend_op_differential_first, extend_op_differential_second, extend_op_mul,
    sum_nil_pair, sum_single_single, sum_pair_nil]
  by_cases hc : a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper
  swap
  · simp [hc]
  simp only [if_pos hc]
  obtain ⟨hl, hz, hr⟩ := hc
  have hadm := admissible_pure (i := i) a X.2.1.1
  rw [hl] at hadm
  have hadm' := admissible_pure (i := i) c X.2.1.1
  rw [hz, hr] at hadm'
  have hP : Possible m X.upper.1 a.right.1 a.weight := hl ▸ possible_weight a
  have hP' : Possible m a.right.1 Y.upper.1 c.weight := hz ▸ hr ▸ possible_weight c
  rw [differential_twoTerms hP hP' a.gens_subset c.gens_subset]
  set z := a.right
  set W := a.weight
  set W' := c.weight
  set J := a.gens
  set J' := c.gens
  have hx := bits_windowAt i X.upper.1
  have hw := bits_windowAt i z.1
  have hy := bits_windowAt i Y.upper.1
  have hX := fitsWindow_upper X
  have hY := fitsWindow_upper Y
  have hsum : ∀ V : ℕ → ℕ, (∀ t, W t + W' t ≤ V t) → ∀ t,
      |countFrom X.upper.1 t - countFrom z.1 t| + |countFrom Y.upper.1 t - countFrom z.1 t| ≤
        (V t : ℤ) := fun V hV t => by
    have h1 := hP.min_le t
    have h2 := hP'.min_le t
    have h3 := hV t
    rw [abs_sub_comm (countFrom Y.upper.1 t)]
    omega
  have hge : ∀ v t, W t + W' t ≤ SlicePure.raise v (fun t => W t + W' t) t :=
    fun v t => Nat.le_add_right _ _
  have hfirst : ∀ (b : Bool) (E : Finset ℕ),
      (mark (HasTwo X z Y W W') + mark (HasTwo X z Y (SlicePure.raise (side i b) W) W') +
        mark (HasRemoving b X Y fun t => W t + W' t) +
        mark (X.corner = .south ∧ Removing b .north (windowAt i X.upper.1) (windowAt i z.1)
            (W i + riseI b) (W (i + 1) + riseJ b) ∧
          OneInput .north Y.corner (windowAt i z.1) (windowAt i Y.upper.1) (W' i) (W' (i + 1))) +
        mark (X.corner = .south ∧ Removing b .west (windowAt i X.upper.1) (windowAt i z.1)
            (W i + riseI b) (W (i + 1) + riseJ b) ∧
          OneInput .west Y.corner (windowAt i z.1) (windowAt i Y.upper.1) (W' i) (W' (i + 1))) +
        mark (X.corner = .south ∧ Removing b .east (windowAt i X.upper.1) (windowAt i z.1)
            (W i + riseI b) (W (i + 1) + riseJ b) ∧
          OneInput .east Y.corner (windowAt i z.1) (windowAt i Y.upper.1) (W' i) (W' (i + 1)))) •
      termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t) E = 0 := fun b E => by
    simp only [mark, HasTwo, HasRemoving, (raise_side b W).1, (raise_side b W).2, Nat.cast_add,
      ← Int.cast_add]
    exact cast_smul_eq_zero ((count_two_remove_first b hx hw hy hX hY hadm hadm'
      (leftCover_of_via z (hsum _ (hge _))) (rightCover_of_via z (hsum _ (hge _)))).imp_right
      fun hd => termOut_eq_zero_of_killed (by
        rw [(raise_side b _).1, (raise_side b _).2]
        push_cast
        exact hd))
  have hsecond : ∀ (b : Bool) (E : Finset ℕ),
      (mark (HasTwo X z Y W W') + mark (HasTwo X z Y W (SlicePure.raise (side i b) W')) +
        mark (HasRemoving b X Y fun t => W t + W' t) +
        mark (OneInput X.corner .south (windowAt i X.upper.1) (windowAt i z.1) (W i) (W (i + 1)) ∧
          Removing b Y.corner (windowAt i z.1) (windowAt i Y.upper.1)
            (W' i + riseI b) (W' (i + 1) + riseJ b))) •
      termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t) E = 0 := fun b E => by
    rw [mark_congr (P := OneInput X.corner .south _ _ _ _ ∧ _) (Q := X.corner = .south ∧
      OneInput .south .south (windowAt i X.upper.1) (windowAt i z.1) (W i) (W (i + 1)) ∧
      Removing b Y.corner (windowAt i z.1) (windowAt i Y.upper.1)
        (W' i + riseI b) (W' (i + 1) + riseJ b))
      ⟨fun h => ⟨south_of_oneInput h.1, south_of_oneInput h.1 ▸ h.1, h.2⟩,
        fun h => ⟨h.1.symm ▸ h.2.1, h.2.2⟩⟩]
    simp only [mark, HasTwo, HasRemoving, (raise_side b W').1, (raise_side b W').2, Nat.cast_add,
      ← Int.cast_add]
    exact cast_smul_eq_zero ((count_two_remove_second b hx hw hy hX hY hadm hadm'
      (R := RightCover m i X.lower.1 Y.lower.1
        (outWeight i X Y (SlicePure.raise (side i b) fun t => W t + W' t)))
      (leftCover_of_via z (hsum _ (hge _)))).imp_right fun hd => termOut_eq_zero_of_killed (by
        rw [(raise_side b _).1, (raise_side b _).2]
        push_cast
        exact hd))
  by_cases hd : Disjoint J J'
  · have hkeep : (mark (HasOne X Y fun t => W t + W' t) +
        mark (OneInput X.corner .north (windowAt i X.upper.1) (windowAt i z.1) (W i) (W (i + 1)) ∧
          OneInput .north Y.corner (windowAt i z.1) (windowAt i Y.upper.1) (W' i) (W' (i + 1))) +
        mark (OneInput X.corner .south (windowAt i X.upper.1) (windowAt i z.1) (W i) (W (i + 1)) ∧
          OneInput .south Y.corner (windowAt i z.1) (windowAt i Y.upper.1) (W' i) (W' (i + 1))) +
        mark (OneInput X.corner .west (windowAt i X.upper.1) (windowAt i z.1) (W i) (W (i + 1)) ∧
          OneInput .west Y.corner (windowAt i z.1) (windowAt i Y.upper.1) (W' i) (W' (i + 1))) +
        mark (OneInput X.corner .east (windowAt i X.upper.1) (windowAt i z.1) (W i) (W (i + 1)) ∧
          OneInput .east Y.corner (windowAt i z.1) (windowAt i Y.upper.1) (W' i) (W' (i + 1))) +
        mark (Y.corner = .south ∧ TwoInput X.corner .west (windowAt i X.upper.1) (windowAt i z.1)
          (windowAt i Y.upper.1) (W i) (W (i + 1)) (W' i) (W' (i + 1))) +
        mark (Y.corner = .south ∧ TwoInput X.corner .east (windowAt i X.upper.1) (windowAt i z.1)
          (windowAt i Y.upper.1) (W i) (W (i + 1)) (W' i) (W' (i + 1))) +
        mark (NoInput X.corner ∧ TwoInput .south Y.corner (windowAt i X.upper.1) (windowAt i z.1)
          (windowAt i Y.upper.1) (W i) (W (i + 1)) (W' i) (W' (i + 1)))) •
        termOut S i X Y (fun t => W t + W' t) (J ∪ J') = 0 := by
      simp only [mark, HasOne, Nat.cast_add, ← Int.cast_add]
      exact cast_smul_eq_zero ((count_two hx hw hy hX hY hadm hadm'
        (leftCover_of_via z (hsum _ fun _ => le_rfl))
        (rightCover_of_via z (hsum _ fun _ => le_rfl))).imp_right fun hd =>
        termOut_eq_zero_of_killed (by push_cast; exact hd))
    have hl1 : ∀ j ∈ J, (J ∪ J').erase j = J.erase j ∪ J' := fun j hj => by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hd hj)]
    have hl2 : ∀ j ∈ J', (J ∪ J').erase j = J ∪ J'.erase j := fun j hj => by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hd hj)]
    have hA : (∑ j ∈ J ∪ J', mark (HasTwo X z Y W W' ∧ Disjoint J J') •
        termOut S i X Y (SlicePure.raise j fun t => W t + W' t) ((J ∪ J').erase j)) =
        (∑ j ∈ J, mark (HasTwo X z Y W W') •
          termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J.erase j ∪ J')) +
        ∑ j ∈ J', mark (HasTwo X z Y W W') •
          termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J ∪ J'.erase j) := by
      rw [Finset.sum_union hd]
      exact congr_arg₂ (· + ·)
        (Finset.sum_congr rfl fun j hj => by rw [mark_and, mark_of hd, mul_one, hl1 j hj])
        (Finset.sum_congr rfl fun j hj => by rw [mark_and, mark_of hd, mul_one, hl2 j hj])
    have hB1 : (∑ j ∈ J, twoTerms S X z Y (SlicePure.raise j W) W' (J.erase j) J') =
        ∑ j ∈ J, mark (HasTwo X z Y (SlicePure.raise j W) W') •
          termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J.erase j ∪ J') :=
      Finset.sum_congr rfl fun j _ => by
        rw [twoTerms, ite_eq_mark_smul, mark_and,
          mark_of (hd.mono_left (Finset.erase_subset j J)), mul_one, (raise_add j W W').1]
    have hB2 : (∑ j ∈ J', twoTerms S X z Y W (SlicePure.raise j W') J (J'.erase j)) =
        ∑ j ∈ J', mark (HasTwo X z Y W (SlicePure.raise j W')) •
          termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J ∪ J'.erase j) :=
      Finset.sum_congr rfl fun j _ => by
        rw [twoTerms, ite_eq_mark_smul, mark_and,
          mark_of (hd.mono_right (Finset.erase_subset j J')), mul_one, (raise_add j W W').2]
    have c1 := sum_side i J (fun j => (mark (HasTwo X z Y W W') +
        mark (HasTwo X z Y (SlicePure.raise j W) W')) •
        termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J.erase j ∪ J'))
      fun j _ h h' => by
        rw [mark_congr (P := HasTwo X z Y (SlicePure.raise j W) W') (Q := HasTwo X z Y W W')
          (by simp [HasTwo, raise_away h h']), mark_add_self, zero_smul]
    have c2 := sum_side i J' (fun j => (mark (HasTwo X z Y W W') +
        mark (HasTwo X z Y W (SlicePure.raise j W'))) •
        termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J ∪ J'.erase j))
      fun j _ h h' => by
        rw [mark_congr (P := HasTwo X z Y W (SlicePure.raise j W')) (Q := HasTwo X z Y W W')
          (by simp [HasTwo, raise_away h h']), mark_add_self, zero_smul]
    have hC : ∀ b, (if side i b ∈ J ∪ J' ∧ HasRemoving b X Y (fun t => W t + W' t) then
          termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t)
            ((J ∪ J').erase (side i b)) else 0) =
        (mark (side i b ∈ J) * mark (HasRemoving b X Y fun t => W t + W' t)) •
          termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t)
            (J.erase (side i b) ∪ J') +
        (mark (side i b ∈ J') * mark (HasRemoving b X Y fun t => W t + W' t)) •
          termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t)
            (J ∪ J'.erase (side i b)) := fun b => by
      rw [ite_eq_mark_smul, mark_and]
      by_cases h : side i b ∈ J
      · rw [hl1 _ h, mark_of (Finset.mem_union_left J' h), mark_of h,
          mark_of_not (Finset.disjoint_left.1 hd h)]
        simp
      · by_cases h' : side i b ∈ J'
        · rw [hl2 _ h', mark_of (Finset.mem_union_right J h'), mark_of h', mark_of_not h]
          simp
        · rw [mark_of_not (P := side i b ∈ J ∪ J') (by simp [h, h']), mark_of_not h,
            mark_of_not h']
          simp
    have f1 : ∀ b, mark (side i b ∈ J) • _ = (0 : SliceAlgebra m k _) := fun b =>
      (congrArg (mark (side i b ∈ J) • ·) (hfirst b (J.erase (side i b) ∪ J'))).trans (smul_zero _)
    have f2 : ∀ b, mark (side i b ∈ J') • _ = (0 : SliceAlgebra m k _) := fun b =>
      (congrArg (mark (side i b ∈ J') • ·) (hsecond b (J ∪ J'.erase (side i b)))).trans
        (smul_zero _)
    have g1 := f1 true
    have g1' := f1 false
    have g2 := f2 true
    have g2' := f2 false
    rw [hA, hB1, hB2, if_pos hd, oneTerms]
    simp only [Fintype.sum_bool, sum_corner, hC, noInput_corners.1.1, noInput_corners.1.2,
      noInput_corners.2.1, noInput_corners.2.2, not_removing_south, hd, hd.mono_left,
      hd.mono_right, Finset.erase_subset, reduceCtorEq, false_and, and_false, true_and, and_true,
      if_false, add_zero, zero_add, add_smul, Finset.sum_add_distrib] at hkeep g1 g1' g2 g2' c1 c2 ⊢
    simp only [ite_eq_mark_smul, mark_and, smul_add, smul_smul] at hkeep g1 g1' g2 g2' c1 c2 ⊢
    linear_combination (norm := module) hkeep + c1 + c2 + g1 + g1' + g2 + g2'
  · have hK : ∀ j ∈ J, Disjoint (J.erase j) J' → j ∈ J' := fun j hj h => by
      by_contra hn
      refine hd (Finset.disjoint_left.2 fun a ha ha' => ?_)
      exact Finset.disjoint_left.1 h (Finset.mem_erase.2 ⟨fun e => hn (e ▸ ha'), ha⟩) ha'
    have hK' : ∀ j ∈ J', Disjoint J (J'.erase j) → j ∈ J := fun j hj h => by
      by_contra hn
      refine hd (Finset.disjoint_left.2 fun a ha ha' => ?_)
      exact Finset.disjoint_left.1 h ha (Finset.mem_erase.2 ⟨fun e => hn (e ▸ ha), ha'⟩)
    have hU : ∀ j ∈ J, j ∈ J' → J.erase j ∪ J' = J ∪ J' ∧ J ∪ J'.erase j = J ∪ J' := by
      intro j hj hj'
      constructor <;> ext a <;> simp only [Finset.mem_union, Finset.mem_erase] <;> grind
    have hB1 : (∑ j ∈ J, twoTerms S X z Y (SlicePure.raise j W) W' (J.erase j) J') =
        ∑ j ∈ J ∩ J', (mark (Disjoint (J.erase j) J') *
            mark (HasTwo X z Y (SlicePure.raise j W) W')) •
          termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J ∪ J') := by
      refine (Finset.sum_subset Finset.inter_subset_left fun j hj hj' => ?_).symm.trans
        (Finset.sum_congr rfl fun j hj => ?_)
      · exact if_neg fun h => hj' (Finset.mem_inter.2 ⟨hj, hK j hj h.2⟩)
      · rw [twoTerms, ite_eq_mark_smul, mark_and, mul_comm, (raise_add j W W').1,
          (hU j (Finset.mem_inter.1 hj).1 (Finset.mem_inter.1 hj).2).1]
    have hB2 : (∑ j ∈ J', twoTerms S X z Y W (SlicePure.raise j W') J (J'.erase j)) =
        ∑ j ∈ J ∩ J', (mark (Disjoint (J.erase j) J') *
            mark (HasTwo X z Y W (SlicePure.raise j W'))) •
          termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J ∪ J') := by
      refine (Finset.sum_subset Finset.inter_subset_right fun j hj hj' => ?_).symm.trans
        (Finset.sum_congr rfl fun j hj => ?_)
      · exact if_neg fun h => hj' (Finset.mem_inter.2 ⟨hK' j hj h.2, hj⟩)
      · rw [twoTerms, ite_eq_mark_smul, mark_and, mul_comm, (raise_add j W W').2,
          ← mark_congr Finset.disjoint_erase_comm,
          (hU j (Finset.mem_inter.1 hj).1 (Finset.mem_inter.1 hj).2).2]
    have c := sum_side i (J ∩ J') (fun j => (mark (Disjoint (J.erase j) J') *
        mark (HasTwo X z Y (SlicePure.raise j W) W') + mark (Disjoint (J.erase j) J') *
        mark (HasTwo X z Y W (SlicePure.raise j W'))) •
        termOut S i X Y (SlicePure.raise j fun t => W t + W' t) (J ∪ J'))
      fun j _ h h' => by
        rw [mark_congr (P := HasTwo X z Y W (SlicePure.raise j W'))
          (Q := HasTwo X z Y (SlicePure.raise j W) W')
          (by simp [HasTwo, raise_away h h']), CharTwo.add_self_eq_zero, zero_smul]
    have hD1 : ∀ b (P : Prop), mark (side i b ∈ J ∧ P ∧ Disjoint (J.erase (side i b)) J') •
          termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t)
            (J.erase (side i b) ∪ J') =
        (mark (side i b ∈ J ∩ J') * mark (Disjoint (J.erase (side i b)) J') * mark P) •
          termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t) (J ∪ J') :=
      fun b P => by
      rw [← mark_and, ← mark_and, ← ite_eq_mark_smul, ← ite_eq_mark_smul]
      exact ite_congr (propext ⟨fun h =>
        ⟨⟨Finset.mem_inter.2 ⟨h.1, hK _ h.1 h.2.2⟩, h.2.2⟩, h.2.1⟩, fun h =>
        ⟨(Finset.mem_inter.1 h.1.1).1, h.2, h.1.2⟩⟩) (fun h =>
          congrArg _ (hU _ (Finset.mem_inter.1 h.1.1).1 (Finset.mem_inter.1 h.1.1).2).1)
        fun _ => rfl
    have hD2 : ∀ b (P : Prop), mark (side i b ∈ J' ∧ P ∧ Disjoint J (J'.erase (side i b))) •
          termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t)
            (J ∪ J'.erase (side i b)) =
        (mark (side i b ∈ J ∩ J') * mark (Disjoint (J.erase (side i b)) J') * mark P) •
          termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t) (J ∪ J') :=
      fun b P => by
      rw [← mark_and, ← mark_and, ← ite_eq_mark_smul, ← ite_eq_mark_smul]
      exact ite_congr (propext ⟨fun h => ⟨⟨Finset.mem_inter.2 ⟨hK' _ h.1 h.2.2, h.1⟩,
        Finset.disjoint_erase_comm.2 h.2.2⟩, h.2.1⟩, fun h =>
        ⟨(Finset.mem_inter.1 h.1.1).2, h.2, Finset.disjoint_erase_comm.1 h.1.2⟩⟩) (fun h =>
          congrArg _ (hU _ (Finset.mem_inter.1 h.1.1).1 (Finset.mem_inter.1 h.1.1).2).2)
        fun _ => rfl
    have g : ∀ b, (mark (side i b ∈ J ∩ J') * mark (Disjoint (J.erase (side i b)) J')) • _ =
        (0 : SliceAlgebra m k _) := fun b =>
      (congrArg ((mark (side i b ∈ J ∩ J') * mark (Disjoint (J.erase (side i b)) J')) • ·)
        (congr_arg₂ (· + ·) (hfirst b (J ∪ J')) (hsecond b (J ∪ J')))).trans (by simp)
    have hdouble : ∀ b, (mark (side i b ∈ J ∩ J') * mark (Disjoint (J.erase (side i b)) J')) •
        (mark (HasTwo X z Y W W') + mark (HasTwo X z Y W W') +
          (mark (HasRemoving b X Y fun t => W t + W' t) +
            mark (HasRemoving b X Y fun t => W t + W' t))) •
        termOut S i X Y (SlicePure.raise (side i b) fun t => W t + W' t) (J ∪ J') = 0 := fun b => by
      rw [mark_add_self, mark_add_self, add_zero, zero_smul, smul_zero]
    have d1 := hdouble true
    have d2 := hdouble false
    have g1 := g true
    have g2 := g false
    rw [hB1, hB2, if_neg hd]
    simp only [Fintype.sum_bool, sum_corner, not_removing_south, hd, mark_of_not, reduceCtorEq,
      false_and, and_false, true_and, if_false, add_zero, zero_add, zero_smul,
      Finset.sum_const_zero, add_smul, Finset.sum_add_distrib, not_false_eq_true] at g1 g2 d1 d2 c ⊢
    simp only [ite_eq_mark_smul, hD1, hD2, smul_add, smul_smul] at g1 g2 d1 d2 c ⊢
    linear_combination (norm := module) c + g1 + g2 - d1 - d2

/-- A rule with two inputs starts in south. -/
theorem south_of_twoInput {X Y : Corner} {x z y : Window} {p q r s : ℤ}
    (h : TwoInput X Y x z y p q r s) : X = .south :=
  h.1

/-- The structure equation with three inputs, term by term. -/
theorem relation_three_terms {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}
    (D : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x : D.Gen) (a b c : PureElement m₁ k₁ S₁) (y : D.Gen) :
    D.relation x [a, b, c] y = differential (D.op x [a, b, c] y) +
      (extend (fun u => D.op x [u, b, c] y) (differential (basisElem a)) +
        extend (fun u => D.op x [a, u, c] y) (differential (basisElem b)) +
        extend (fun u => D.op x [a, b, u] y) (differential (basisElem c))) +
      (extend (fun u => D.op x [u, c] y) (basisElem a * basisElem b) +
        extend (fun u => D.op x [a, u] y) (basisElem b * basisElem c)) +
      (∑ z : D.Gen, D.op x [] z * D.op z [a, b, c] y + ∑ z : D.Gen, D.op x [a] z * D.op z [b, c] y +
        ∑ z : D.Gen, D.op x [a, b] z * D.op z [c] y +
          ∑ z : D.Gen, D.op x [a, b, c] z * D.op z [] y) := by
  simp [relation, Finset.sum_range_succ, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The structure equation with three inputs. -/
theorem relation_triple (X : CrossingState m k i) (a b c : PureElement m k S)
    (Y : CrossingState m k i) :
    (positiveCrossing m k S i).relation X [a, b, c] Y =
      extend (fun u => (positiveCrossing m k S i).op X [u, c] Y) (basisElem a * basisElem b) +
      extend (fun u => (positiveCrossing m k S i).op X [a, u] Y) (basisElem b * basisElem c) +
      (∑ Z : CrossingState m k i, posOp S X [a] Z * posOp S Z [b, c] Y +
        ∑ Z : CrossingState m k i, posOp S X [a, b] Z * posOp S Z [c] Y) := by
  have hlong : ∀ (X Y : CrossingState m k i) (u v w : PureElement m k S),
      (positiveCrossing m k S i).op X [u, v, w] Y = 0 :=
    fun X Y u v w => op_long X Y [u, v, w] le_rfl
  have hzero : ∀ f : PureElement m k S → SliceAlgebra m k (S.image (Equiv.swap i (i + 1))),
      (∀ p, f p = 0) → ∀ v, extend f v = 0 := fun f hf v => by
    induction v using SliceAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single p r => simp [hf]
  refine (relation_three_terms (positiveCrossing m k S i) X a b c Y).trans ?_
  rw [hlong X Y, map_zero, zero_add, hzero _ (fun u => hlong X Y u b c),
    hzero _ (fun u => hlong X Y a u c), hzero _ (fun u => hlong X Y a b u)]
  simp only [zero_add]
  have h1 : ∑ z, (positiveCrossing m k S i).op X [] z *
      (positiveCrossing m k S i).op z [a, b, c] Y = 0 :=
    Finset.sum_eq_zero fun z _ => by
      change CrossingState m k i at z
      rw [hlong z Y, mul_zero]
  have h2 : ∑ z, (positiveCrossing m k S i).op X [a, b, c] z *
      (positiveCrossing m k S i).op z [] Y = 0 :=
    Finset.sum_eq_zero fun z _ => by
      change CrossingState m k i at z
      rw [hlong X z, zero_mul]
  rw [h1, h2, zero_add, add_zero]
  rfl

/-- The operation with two inputs on a product in the first place. -/
theorem extend_op_mul_first (X Y : CrossingState m k i) (a b c : PureElement m k S) :
    extend (fun u => (positiveCrossing m k S i).op X [u, c] Y) (basisElem a * basisElem b) =
      if a.left = X.upper ∧ b.left = a.right ∧ c.left = b.right ∧ c.right = Y.upper then
        if (HasTwo X b.right Y (fun t => a.weight t + b.weight t) c.weight) ∧
            Disjoint a.gens b.gens ∧ Disjoint (a.gens ∪ b.gens) c.gens then
          termOut S i X Y (fun t => a.weight t + b.weight t + c.weight t)
            (a.gens ∪ b.gens ∪ c.gens) else 0
      else 0 := by
  rw [mul_def, mulHom_basisElem, PureElement.mul]
  by_cases h : a.right = b.left ∧ Disjoint a.gens b.gens
  · rw [if_pos h]
    refine (extend_op_first ((possible_weight a).add (h.1 ▸ possible_weight b))
      (Finset.union_subset a.gens_subset b.gens_subset) c X Y).trans ?_
    refine ite_congr (propext ⟨fun e => ⟨e.1, h.1.symm, e.2⟩, fun e => ⟨e.1, e.2.2⟩⟩)
      (fun _ => ?_) fun _ => rfl
    exact ite_congr (propext ⟨fun e => ⟨e.1, h.2, e.2⟩, fun e => ⟨e.1, e.2.2⟩⟩) (fun _ => rfl)
      fun _ => rfl
  · rw [if_neg h, ofOption, map_zero]
    split_ifs with e d
    · exact absurd ⟨e.2.1.symm, d.2.1⟩ h
    all_goals rfl

/-- The operation with two inputs on a product in the second place. -/
theorem extend_op_mul_second (X Y : CrossingState m k i) (a b c : PureElement m k S) :
    extend (fun u => (positiveCrossing m k S i).op X [a, u] Y) (basisElem b * basisElem c) =
      if a.left = X.upper ∧ b.left = a.right ∧ c.left = b.right ∧ c.right = Y.upper then
        if (HasTwo X a.right Y a.weight fun t => b.weight t + c.weight t) ∧
            Disjoint b.gens c.gens ∧ Disjoint a.gens (b.gens ∪ c.gens) then
          termOut S i X Y (fun t => a.weight t + b.weight t + c.weight t)
            (a.gens ∪ b.gens ∪ c.gens) else 0
      else 0 := by
  rw [mul_def, mulHom_basisElem, PureElement.mul]
  by_cases h : b.right = c.left ∧ Disjoint b.gens c.gens
  · rw [if_pos h]
    refine (extend_op_second ((possible_weight b).add (h.1 ▸ possible_weight c))
      (Finset.union_subset b.gens_subset c.gens_subset) a X Y).trans ?_
    refine ite_congr (propext ⟨fun e => ⟨e.1, e.2.1, h.1.symm, e.2.2⟩,
      fun e => ⟨e.1, e.2.1, e.2.2.2⟩⟩) (fun _ => ?_) fun _ => rfl
    refine ite_congr (propext ⟨fun e => ⟨e.1, h.2, e.2⟩, fun e => ⟨e.1, e.2.2⟩⟩) (fun _ => ?_)
      fun _ => rfl
    rw [Finset.union_assoc]
    simp only [add_assoc]
  · rw [if_neg h, ofOption, map_zero]
    split_ifs with e d
    · exact absurd ⟨e.2.2.1.symm, d.2.1⟩ h
    all_goals rfl

/-- The structure equation holds with three inputs. -/
theorem relation_three_inputs (X Y : CrossingState m k i) (a b c : PureElement m k S) :
    (positiveCrossing m k S i).relation X [a, b, c] Y = 0 := by
  rw [relation_triple, extend_op_mul_first, extend_op_mul_second, sum_single_pair, sum_pair_single]
  by_cases hc : a.left = X.upper ∧ b.left = a.right ∧ c.left = b.right ∧ c.right = Y.upper
  swap
  · simp [hc]
  simp only [if_pos hc, sum_corner]
  obtain ⟨hl, hz, hz', hr⟩ := hc
  have hadm := admissible_pure (i := i) a X.2.1.1
  rw [hl] at hadm
  have hadm' := admissible_pure (i := i) b X.2.1.1
  rw [hz] at hadm'
  have hadm'' := admissible_pure (i := i) c X.2.1.1
  rw [hz', hr] at hadm''
  have hP : Possible m X.upper.1 a.right.1 a.weight := hl ▸ possible_weight a
  have hP' : Possible m a.right.1 b.right.1 b.weight := hz ▸ possible_weight b
  have hP'' : Possible m b.right.1 Y.upper.1 c.weight := hz' ▸ hr ▸ possible_weight c
  by_cases hd : Disjoint a.gens b.gens ∧ Disjoint a.gens c.gens ∧ Disjoint b.gens c.gens
  swap
  · have n1 : ¬ (Disjoint a.gens b.gens ∧ Disjoint (a.gens ∪ b.gens) c.gens) := fun h =>
      hd ⟨h.1, (Finset.disjoint_union_left.1 h.2).1, (Finset.disjoint_union_left.1 h.2).2⟩
    have n2 : ¬ (Disjoint b.gens c.gens ∧ Disjoint a.gens (b.gens ∪ c.gens)) := fun h =>
      hd ⟨(Finset.disjoint_union_right.1 h.2).1, (Finset.disjoint_union_right.1 h.2).2, h.1⟩
    simp only [n1, n2, and_false, if_false, add_zero]
  obtain ⟨d1, d2, d3⟩ := hd
  simp only [d1, d3, Finset.disjoint_union_left.2 ⟨d2, d3⟩,
    Finset.disjoint_union_right.2 ⟨d1, d2⟩, and_true, and_self]
  have hn : ¬ TwoInput X.corner .south (windowAt i X.upper.1) (windowAt i a.right.1)
      (windowAt i b.right.1) (a.weight i) (a.weight (i + 1)) (b.weight i) (b.weight (i + 1)) :=
    fun h => ne_south_of_twoInput h rfl
  simp only [hn, false_and, if_false, add_zero]
  by_cases hS : X.corner = .south
  swap
  · have h1 : ∀ {z : IdemState m k} {V V' : ℕ → ℕ}, ¬ HasTwo X z Y V V' :=
      fun h => hS h.1
    have h2 : ∀ {Y' : Corner} {x z w : Window} {p q r s : ℤ},
        ¬ TwoInput X.corner Y' x z w p q r s := fun h => hS (south_of_twoInput h)
    have h3 : ∀ {x z : Window} {p q : ℤ}, ¬ OneInput X.corner .south x z p q :=
      fun h => hS (south_of_oneInput h)
    simp only [h1, h2, h3, false_and, if_false, add_zero]
  set V := fun t => a.weight t + b.weight t + c.weight t
  have hz1 : ∀ t, |countFrom X.upper.1 t - countFrom a.right.1 t| +
      |countFrom Y.upper.1 t - countFrom a.right.1 t| ≤ (V t : ℤ) := fun t => by
    have h1 := hP.min_le t
    have h2 := (hP'.add hP'').min_le t
    rw [abs_sub_comm (countFrom Y.upper.1 t)]
    push_cast at h2 ⊢
    simp only [V]
    push_cast
    omega
  have hz2 : ∀ t, |countFrom X.upper.1 t - countFrom b.right.1 t| +
      |countFrom Y.upper.1 t - countFrom b.right.1 t| ≤ (V t : ℤ) := fun t => by
    have h1 := (hP.add hP').min_le t
    have h2 := hP''.min_le t
    rw [abs_sub_comm (countFrom Y.upper.1 t)]
    simp only [V]
    push_cast at h1 ⊢
    omega
  have hkey : (mark (OneInput .south .south (windowAt i X.upper.1) (windowAt i a.right.1)
        (a.weight i) (a.weight (i + 1)) ∧
      TwoInput .south Y.corner (windowAt i a.right.1) (windowAt i b.right.1)
        (windowAt i Y.upper.1) (b.weight i) (b.weight (i + 1)) (c.weight i) (c.weight (i + 1))) +
      mark (TwoInput .south .north (windowAt i X.upper.1) (windowAt i a.right.1)
          (windowAt i b.right.1) (a.weight i) (a.weight (i + 1)) (b.weight i) (b.weight (i + 1)) ∧
        OneInput .north Y.corner (windowAt i b.right.1) (windowAt i Y.upper.1) (c.weight i)
          (c.weight (i + 1))) +
      mark (TwoInput .south .west (windowAt i X.upper.1) (windowAt i a.right.1)
          (windowAt i b.right.1) (a.weight i) (a.weight (i + 1)) (b.weight i) (b.weight (i + 1)) ∧
        OneInput .west Y.corner (windowAt i b.right.1) (windowAt i Y.upper.1) (c.weight i)
          (c.weight (i + 1))) +
      mark (TwoInput .south .east (windowAt i X.upper.1) (windowAt i a.right.1)
          (windowAt i b.right.1) (a.weight i) (a.weight (i + 1)) (b.weight i) (b.weight (i + 1)) ∧
        OneInput .east Y.corner (windowAt i b.right.1) (windowAt i Y.upper.1) (c.weight i)
          (c.weight (i + 1))) +
      mark (HasTwo X b.right Y (fun t => a.weight t + b.weight t) c.weight) +
      mark (HasTwo X a.right Y a.weight fun t => b.weight t + c.weight t)) •
      termOut S i X Y V (a.gens ∪ b.gens ∪ c.gens) = 0 := by
    simp only [mark, HasTwo, hS, Nat.cast_add, ← Int.cast_add]
    exact cast_smul_eq_zero ((count_three (bits_windowAt _ _) (bits_windowAt _ _)
      (bits_windowAt _ _) (bits_windowAt _ _) (hS ▸ fitsWindow_upper X) (fitsWindow_upper Y)
      hadm hadm' hadm''
      (L := LeftCover i X.lower.1 Y.lower.1 (outWeight i X Y V))
      (R := RightCover m i X.lower.1 Y.lower.1 (outWeight i X Y V))
      (fun h => h.elim (leftCover_of_via _ hz1) (leftCover_of_via _ hz2))
      (fun h => h.elim (rightCover_of_via _ hz1) (rightCover_of_via _ hz2))).imp_right
      fun hd => termOut_eq_zero_of_killed (by
        rw [hS]
        simp only [V]
        push_cast
        exact hd))
  simp only [hS, ite_eq_mark_smul] at hkey ⊢
  linear_combination (norm := module) hkey

/-- The structure equation holds with four inputs. -/
theorem relation_four_inputs (X Y : CrossingState m k i) (a b c d : PureElement m k S) :
    (positiveCrossing m k S i).relation X [a, b, c, d] Y = 0 := by
  have hlong : ∀ (X Y : CrossingState m k i) (as : List (PureElement m k S)), 3 ≤ as.length →
      (positiveCrossing m k S i).op X as Y = 0 := op_long
  have hzero : ∀ f : PureElement m k S → SliceAlgebra m k (S.image (Equiv.swap i (i + 1))),
      (∀ p, f p = 0) → ∀ v, extend f v = 0 := fun f hf v => by
    induction v using SliceAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single p r => simp [hf]
  unfold DAOperations.relation
  rw [hlong X Y _ (by simp), map_zero, zero_add,
    Finset.sum_eq_zero fun j _ => hzero _ (fun p => hlong X Y _ (by simp)) _, zero_add,
    Finset.sum_eq_zero fun j _ => hzero _ (fun p => hlong X Y _ (by
      have := j.isLt
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop,
        List.length_nil] at this ⊢
      omega)) _, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine Finset.sum_eq_zero fun Z _ => ?_
  change CrossingState m k i at Z
  rcases (show j ≤ 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h
  · rw [hlong Z Y _ (by simp only [List.length_drop, List.length_cons, List.length_nil]; omega),
      mul_zero]
  · subst h
    simp only [List.take, List.drop]
    rw [op_pair, op_pair, twoTerms, twoTerms]
    split_ifs with h1 h2 h3 h4 <;> try simp
    exact absurd (south_of_twoInput h4.1) (ne_south_of_twoInput h2.1)
  · rw [hlong X Z _ (by
      have := Finset.mem_range.1 hj
      simp only [List.length_take, List.length_cons, List.length_nil] at this ⊢
      omega), zero_mul]

end CrossingLocal

open CrossingLocal in
/-- The structure equation of a positive crossing. -/
theorem positiveCrossing_structure_eq {m k i : ℕ} {S : Finset ℕ} :
    ∀ X as Y, (positiveCrossing m k S i).relation X as Y = 0 := by
  intro X as Y
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, r⟩⟩⟩⟩⟩
  · exact relation_no_input X Y
  · exact relation_one_input X Y a
  · exact relation_two_inputs X Y a b
  · exact relation_three_inputs X Y a b c
  · exact relation_four_inputs X Y a b c d
  · exact DAOperations.relation_eq_zero_of_long _ 3 (fun X as Y h => op_long X Y as h) X _ Y
      (by simp) (by simp)

end BorderedKnot

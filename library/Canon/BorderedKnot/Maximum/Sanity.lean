/-
Tests of the bimodule of a maximum.
-/
import Canon.BorderedKnot.Bimodule.Sanity
import Canon.BorderedKnot.Maximum
import Canon.BorderedKnot.SliceAlgebra.Sanity
import Canon.Lemmas.BorderedKnot.AdaptedRows
import Mathlib.Data.Fintype.Card

/-!
# Tests of the bimodule of a maximum

* Allowed states below a maximum, the states above them, points and arcs.
* The global maximum: one generator, whose differential is `U_2 C_1`, or `U_1 C_2` for the other
  orientation.
* A maximum over one strand: three generators, an arrow weighted one at both ends, inputs pushed
  past the two new points, and zero for two inputs.
* There are no generators for a maximum outside the slice.
* The state above is the complement of the state paired to the one below by a critical point.
* With the right end upward and a strand alongside, the arrows and the pushed inputs are there.
* Every maximum inside a slice is an adapted type DA bimodule: the structure equation holds for
  all inputs, such as a crossing strand followed by an exterior generator.
-/

namespace BorderedKnot

namespace MaximumSanity

open SliceAlgebra SliceAlgebraSanity

/-- States allowed below a maximum, and states that are not. -/
theorem isAllowedBelowMax_values :
    IsAllowedBelowMax 1 1 {0, 1} ∧ IsAllowedBelowMax 1 1 {1, 2} ∧ IsAllowedBelowMax 1 1 {1, 3} ∧
      ¬ IsAllowedBelowMax 1 1 {2, 3} ∧ ¬ IsAllowedBelowMax 1 1 {0, 1, 2} ∧
      ¬ IsAllowedBelowMax 1 0 {0, 1} ∧ ¬ IsAllowedBelowMax 1 3 {2, 3} ∧
      IsAllowedBelowMax 1 2 {2, 3} ∧ IsAllowedBelowMax 1 2 {1, 2} ∧
      ¬ IsAllowedBelowMax 1 2 {1, 2, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [IsAllowedBelowMax]

/-- No generators for a maximum outside the slice. -/
theorem gen_isEmpty :
    IsEmpty (maximum 1 1 ∅ 0 true).Gen ∧ IsEmpty (maximum 1 1 ∅ 3 true).Gen :=
  ⟨⟨fun y => absurd y.2.1.1 (by omega)⟩, ⟨fun y => absurd y.2.1.2 (by omega)⟩⟩

/-- The state `{0}` of one point. -/
def a0 : IdemState 1 1 := ⟨{0}, by decide⟩

/-- The state `{1}` of one point. -/
def a1 : IdemState 1 1 := ⟨{1}, by decide⟩

/-- The state `{0, 1}` below. -/
def b01 : IdemState (1 + 2) (1 + 1) := ⟨{0, 1}, by decide⟩

/-- The state `{1, 2}` below. -/
def b12 : IdemState (1 + 2) (1 + 1) := ⟨{1, 2}, by decide⟩

/-- The state `{1, 3}` below. -/
def b13 : IdemState (1 + 2) (1 + 1) := ⟨{1, 3}, by decide⟩

/-- `{0, 1}` as a generator. -/
def g01 : (maximum 1 1 {1} 1 true).Gen := ⟨b01, by unfold IsAllowedBelowMax; decide⟩

/-- `{1, 2}` as a generator. -/
def g12 : (maximum 1 1 {1} 1 true).Gen := ⟨b12, by unfold IsAllowedBelowMax; decide⟩

/-- `{1, 3}` as a generator. -/
def g13 : (maximum 1 1 {1} 1 true).Gen := ⟨b13, by unfold IsAllowedBelowMax; decide⟩

/-- The states above. -/
theorem aboveMaximum_values :
    (maximum 1 1 {1} 1 true).right g01 = a0 ∧ (maximum 1 1 {1} 1 true).right g12 = a0 ∧
      (maximum 1 1 {1} 1 true).right g13 = a1 ∧ (maximum 1 1 {1} 1 true).left g13 = b13 := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> exact Subtype.ext (by decide)

/-- The state above merges the two neighbours of the maximum and shifts the intervals after. -/
theorem mergeInterval_values :
    mergeInterval 2 0 = 0 ∧ mergeInterval 2 1 = 1 ∧ mergeInterval 2 3 = 1 ∧
      mergeInterval 2 4 = 2 := by
  decide

/-- Points after the maximum move by two. -/
theorem shiftUp_values : shiftUp 2 1 = 1 ∧ shiftUp 2 2 = 4 := by decide

/-- The state `{1, 3}` below a maximum at `1` gives `{1}` above. -/
theorem aboveMaximum_value :
    (aboveMaximum (m := 1) b13 g13.2).1 = {1} ∧ (aboveMaximum (m := 1) b01 g01.2).1 = {0} :=
  ⟨by decide, by decide⟩

/-- The upward points below a maximum. -/
theorem maximumPoints_values :
    maximumPoints 1 true {1} = {1, 3} ∧ maximumPoints 1 false {1} = {2, 3} ∧
      maximumPoints 1 true ∅ = {1} := by
  decide

/-- Points before the maximum stay. -/
theorem maximumPoints_before :
    maximumPoints 2 true {1} = {1, 2} ∧ maximumPoints 3 false {1, 2} = {1, 2, 4} := by
  decide

/-- The one-manifold of a maximum among three strands. -/
theorem maximumArcs_values :
    maximumArcs 2 (Sum.inl 2) = Sum.inl 3 ∧ maximumArcs 2 (Sum.inl 3) = Sum.inl 2 := by
  decide

/-- The other strands go straight through. -/
theorem maximumArcs_through :
    maximumArcs 2 (Sum.inl 1) = Sum.inr 1 ∧ maximumArcs 2 (Sum.inl 5) = Sum.inr 3 := by
  decide

/-- The other strands come straight down. -/
theorem maximumArcs_down :
    maximumArcs 2 (Sum.inr 1) = Sum.inl 1 ∧ maximumArcs 2 (Sum.inr 2) = Sum.inl 4 := by
  decide

/-- A pure element below. -/
def below (x y : IdemState (1 + 2) (1 + 1)) (a b d : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed (1 + 2) (maximumPoints 1 true {1}) x.1 y.1
      (fun t => if t = 1 then a else if t = 2 then b else if t = 3 then d else 0) J) :
    PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  ⟨x, y, _, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem below_support (a b d : ℕ) : ∀ t, t = 0 ∨ 1 + 2 < t →
    (if t = 1 then a else if t = 2 then b else if t = 3 then d else 0) = 0 := fun t h => by
  split_ifs <;> omega

/-- `R_2 R_1`. -/
def r21 : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b01 b12 1 1 0 ∅
    (isAllowed_of_bounded _ _ _ _ (below_support 1 1 0) (by decide) (by decide) (by decide))

/-- `U_2 C_1` at `{1, 3}`. -/
def u2c1 : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b13 b13 0 2 0 {1}
    (isAllowed_of_bounded _ _ _ _ (below_support 0 2 0) (by decide) (by decide) (by decide))

/-- `L_3`. -/
def l3 : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b13 b12 0 0 1 ∅
    (isAllowed_of_bounded _ _ _ _ (below_support 0 0 1) (by decide) (by decide) (by decide))

/-- `C_3` at `{1, 2}`. -/
def c3 : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b12 b12 0 0 0 {3}
    (isAllowed_of_bounded _ _ _ _ (below_support 0 0 0) (by decide) (by decide) (by decide))

/-- A pure element above. -/
def above (x y : IdemState 1 1) (a : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed 1 {1} x.1 y.1 (fun t => if t = 1 then a else 0) J) :
    PureElement 1 1 {1} :=
  ⟨x, y, _, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem above_support (a : ℕ) : ∀ t, t = 0 ∨ 1 < t → (if t = 1 then a else 0) = 0 := fun t h => by
  split_ifs <;> omega

/-- `L_1` above. -/
def l1 : PureElement 1 1 {1} :=
  above a1 a0 1 ∅ (isAllowed_of_bounded _ _ _ _ (above_support 1) (by decide) (by decide) (by decide))

/-- `C_1` above. -/
def c1 : PureElement 1 1 {1} :=
  above a0 a0 0 {1} (isAllowed_of_bounded _ _ _ _ (above_support 0) (by decide) (by decide) (by decide))

theorem weights_eq {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h : ∀ n, P (n + 4)) : ∀ t, P t
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | n + 4 => h n

/-- The differential: an arrow weighted one at both ends to the generator with the same state
above, and `U_2 C_1` to the generator itself. -/
theorem op_nil :
    (maximum 1 1 {1} 1 true).op g01 [] g12 = basisElem r21 ∧
      (maximum 1 1 {1} 1 true).op g13 [] g13 = basisElem u2c1 := by
  classical
  constructor
  · refine (if_pos (show DAOperations.Composable _ [] _ from Subtype.ext (by decide))).trans ?_
    refine (if_neg (show g01 ≠ g12 from
      fun e => absurd (congrArg (fun g => g.1.1) e) (by decide))).trans ?_
    refine pureOf_eq r21 rfl rfl rfl (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [PureElement.totalWeight, r21, below]
  · refine (if_pos (show DAOperations.Composable _ [] _ from rfl)).trans ?_
    refine (if_pos rfl).trans ?_
    refine pureOf_eq u2c1 rfl rfl (by decide) (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [PureElement.totalWeight, u2c1, below]

/-- With the right end upward the differential takes each of the three generators over one
strand, whether or not it occupies a neighbour of the maximum, to itself with a non-zero
coefficient, `U_1 C_2`. -/
theorem op_diagonal_ne_zero :
    ∀ y : (maximum 1 1 ∅ 1 false).Gen, (maximum 1 1 ∅ 1 false).op y [] y ≠ 0 := by
  classical
  intro y
  have hcases : ∀ u : IdemState (1 + 2) (1 + 1), IsAllowedBelowMax 1 1 u.1 →
      u = b01 ∨ u = b12 ∨ u = b13 := by
    unfold IsAllowedBelowMax; decide
  have hy : PureElement.IsAllowed (1 + 2) (maximumPoints 1 false ∅) y.1.1 y.1.1
      (fun t => if t = 1 then 2 else 0) {2} := by
    rcases hcases y.1 y.2 with h | h | h <;> rw [h] <;>
      exact isAllowed_of_bounded _ _ _ _ (fun t ht => if_neg (by omega)) (by decide) (by decide)
        (by decide)
  let r : PureElement (1 + 2) (1 + 1) (maximumPoints 1 false ∅) :=
    ⟨y.1, y.1, _, _, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩
  have e : (maximum 1 1 ∅ 1 false).op y [] y = basisElem r := by
    refine (if_pos (show DAOperations.Composable _ [] _ from rfl)).trans ((if_pos rfl).trans ?_)
    refine pureOf_eq r rfl rfl rfl (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
      intros <;> simp [PureElement.totalWeight, r]
  exact fun h => basisElem_ne_zero r (e.symm.trans h)

/-- An input is pushed past the two new points. -/
theorem op_one :
    (maximum 1 1 {1} 1 true).op g13 [l1] g12 = basisElem l3 ∧
      (maximum 1 1 {1} 1 true).op g12 [c1] g12 = basisElem c3 := by
  classical
  constructor
  · refine (if_pos (show DAOperations.Composable _ [l1] _ from
      ⟨Subtype.ext (by decide), Subtype.ext (by decide)⟩)).trans ?_
    refine pureOf_eq l3 rfl rfl (by decide) (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [PureElement.totalWeight, l1, l3, below, above]
  · refine (if_pos (show DAOperations.Composable _ [c1] _ from
      ⟨Subtype.ext (by decide), Subtype.ext (by decide)⟩)).trans ?_
    refine pureOf_eq c3 rfl rfl (by decide) (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [PureElement.totalWeight, c1, c3, below, above]

/-- Two inputs give zero, and so does no input between different states above. -/
theorem op_zero :
    (maximum 1 1 {1} 1 true).op g01 [] g13 = 0 ∧
      ∀ (y z : (maximum 1 1 {1} 1 true).Gen) (a b : PureElement 1 1 {1}),
        (maximum 1 1 {1} 1 true).op y [a, b] z = 0 := by
  refine ⟨if_neg fun h => ?_, fun y z a b => ?_⟩
  · exact absurd (congrArg (fun s : IdemState 1 1 => s.1) h) (by decide)
  · simp [maximum]

/-- The state `{1}` below the global maximum. -/
def top : IdemState (0 + 2) (0 + 1) := ⟨{1}, by decide⟩

/-- The global maximum has one generator. -/
theorem global_gen (up : Bool) :
    (∀ y : (maximum 0 0 ∅ 1 up).Gen, (maximum 0 0 ∅ 1 up).left y = top) ∧
      Nonempty (maximum 0 0 ∅ 1 up).Gen ∧ Subsingleton (maximum 0 0 ∅ 1 up).Gen := by
  have h : ∀ y : (maximum 0 0 ∅ 1 up).Gen, y.1 = top := fun y => Subtype.ext <| by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 y.1.card
    have := y.2.2.1
    rw [ha, Finset.mem_singleton] at this
    rw [ha, ← this]; rfl
  exact ⟨h, ⟨⟨top, by unfold IsAllowedBelowMax; decide⟩⟩,
    ⟨fun y z => Subtype.ext ((h y).trans (h z).symm)⟩⟩

/-- The differential of the global maximum is `U_2 C_1` or `U_1 C_2`, by its orientation. -/
theorem global_differential (up : Bool) (y : (maximum 0 0 ∅ 1 up).Gen) :
    ∃ r : PureElement (0 + 2) (0 + 1) (maximumPoints 1 up ∅),
      (maximum 0 0 ∅ 1 up).op y [] y = basisElem r ∧
        r.weight (if up then 2 else 1) = 2 ∧ r.gens = {if up then 1 else 2} := by
  classical
  have e := (global_gen up).1 y
  have h := isAllowed_of_bounded (S := maximumPoints 1 up ∅) top top
    (fun t => if t = (if up then 2 else 1) then 2 else 0) {if up then 1 else 2}
    (fun t ht => by cases up <;> simp <;> omega) (by cases up <;> decide)
    (by cases up <;> decide) (by cases up <;> decide)
  refine ⟨⟨top, top, _, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, ?_, if_pos rfl, rfl⟩
  refine (if_pos (show DAOperations.Composable _ [] _ from rfl)).trans ?_
  refine (if_pos rfl).trans ?_
  refine pureOf_eq _ e.symm e.symm rfl ?_
  intro t
  rcases t with _ | _ | _ | n <;> cases up <;> simp +decide [PureElement.totalWeight]

/-- The differential of a global maximum does not vanish. -/
theorem exists_differential :
    ∃ y : (maximum 0 0 ∅ 1 true).Gen, (maximum 0 0 ∅ 1 true).op y [] y ≠ 0 := by
  obtain ⟨y⟩ := (global_gen true).2.1
  obtain ⟨r, hr, -, -⟩ := global_differential true y
  exact ⟨y, hr ▸ basisElem_ne_zero r⟩

/-- The global maximum is a type DA bimodule, with a differential, adapted to its arc: the square
of `U_2 C_1` and its derivative `U_1 U_2` vanish at the state `{1}`. -/
theorem global_isDABimodule :
    (maximum 0 0 ∅ 1 true).IsDABimodule ∧
      (maximum 0 0 ∅ 1 true).IsAdapted (maximumArcs 1) := by
  classical
  let e : PureElement (0 + 2) (0 + 1) (maximumPoints 1 true ∅) := PureElement.idem top
  have hb := isAllowed_of_bounded (S := maximumPoints 1 true ∅) top top
    (fun t => if t = 2 then 2 else 0) {1} (fun t ht => by simp; omega) (by decide) (by decide)
    (by decide)
  let r : PureElement (0 + 2) (0 + 1) (maximumPoints 1 true ∅) :=
    ⟨top, top, _, _, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  obtain ⟨hleft, -, hsub⟩ := global_gen true
  have hcomp : ∀ (y z : (maximum 0 0 ∅ 1 true).Gen) (as : List (PureElement 0 0 ∅)),
      DAOperations.Composable (aboveMaximum y.1 y.2) as (aboveMaximum z.1 z.2) := by
    intro y z as
    generalize aboveMaximum y.1 y.2 = u
    generalize aboveMaximum z.1 z.2 = v
    induction as generalizing u with
    | nil => exact (BimoduleSanity.eq_pt u).trans (BimoduleSanity.eq_pt v).symm
    | cons a l ih => exact ⟨(BimoduleSanity.eq_pt _).trans (BimoduleSanity.eq_pt u).symm, ih _⟩
  have h0 : ∀ y z, (maximum 0 0 ∅ 1 true).op y [] z = basisElem r := fun y z => by
    obtain rfl := Subsingleton.elim y z
    refine (if_pos (hcomp y y [])).trans ((if_pos rfl).trans ?_)
    refine pureOf_eq r (hleft y).symm (hleft y).symm rfl fun t => ?_
    rcases t with _ | _ | _ | n <;> simp +decide [PureElement.totalWeight, r]
  have h1 : ∀ y z a, (maximum 0 0 ∅ 1 true).op y [a] z = basisElem e := fun y z a => by
    refine (if_pos (hcomp y z [a])).trans ?_
    refine pureOf_eq e (hleft y).symm (hleft z).symm ?_ fun t => ?_
    · simp [e, PureElement.idem, BimoduleSanity.eq_unitPt a, BimoduleSanity.unitPt]
    · simp [e, PureElement.idem, PureElement.totalWeight, BimoduleSanity.eq_unitPt a,
        BimoduleSanity.unitPt]
  have h2 : ∀ y as z, 2 ≤ as.length → (maximum 0 0 ∅ 1 true).op y as z = 0 := fun y as z h => by
    match as, h with
    | a :: b :: l, _ => exact if_pos (hcomp y z _)
  have dr : differential (basisElem r) = 0 := by
    simp only [differential, extend_basisElem, r, Finset.sum_singleton, PureElement.deriv,
      Finset.mem_singleton, if_pos]
    rw [PureElement.ofData, dif_neg]
    · rfl
    · refine fun a => a.2.2.2.2 (Or.inr ⟨0, 2, by omega, le_rfl, by decide, by decide,
        fun t ht ht' => ?_⟩)
      interval_cases t <;> decide
  have de : differential (basisElem e) = 0 := by simp [differential, e, PureElement.idem]
  have rr : basisElem r * basisElem r = 0 := by
    rw [mul_def, mulHom_basisElem, PureElement.mul,
      if_neg fun a => by simpa [r] using Finset.disjoint_left.1 a.2 (Finset.mem_singleton_self 1)]
    rfl
  have er : basisElem e * basisElem r = basisElem r := by
    rw [mul_def, mulHom_basisElem, idem_mul, if_pos rfl]; rfl
  have re : basisElem r * basisElem e = basisElem r := by
    rw [mul_def, mulHom_basisElem, mul_idem, if_pos rfl]; rfl
  have ee : basisElem e * basisElem e = basisElem e := by
    rw [mul_def, mulHom_basisElem, idem_mul, if_pos (show top = e.left from rfl)]; rfl
  have hsum : ∀ (f : (maximum 0 0 ∅ 1 true).Gen → SliceAlgebra (0 + 2) (0 + 1) (maximumPoints 1
      true ∅)) (x : (maximum 0 0 ∅ 1 true).Gen), ∑ z, f z = f x := fun f x =>
    Fintype.sum_eq_single x fun z hz => absurd (Subsingleton.elim z x) hz
  have coeffs : ∀ y as z b, coeff ((maximum 0 0 ∅ 1 true).op y as z) b ≠ 0 →
      (as = [] ∧ b = r) ∨ (∃ a, as = [a] ∧ b = e) := by
    intro y as z b hc
    have single : ∀ p : PureElement (0 + 2) (0 + 1) (maximumPoints 1 true ∅),
        coeff (basisElem p) b ≠ 0 → b = p := fun p h => by
      by_contra hn
      exact h (Finsupp.single_eq_of_ne hn)
    match as with
    | [] => exact .inl ⟨rfl, single r (h0 y z ▸ hc)⟩
    | [a] => exact .inr ⟨a, rfl, single e (h1 y z a ▸ hc)⟩
    | a :: c :: l => exact absurd (by rw [h2 y _ z (by simp)]; rfl) hc
  have hm : ∀ y as z b, coeff ((maximum 0 0 ∅ 1 true).op y as z) b ≠ 0 →
      b.maslov + (maximum 0 0 ∅ 1 true).maslov z =
        (maximum 0 0 ∅ 1 true).maslov y + (as.map PureElement.maslov).sum + as.length - 1 := by
    intro y as z b hc
    rcases coeffs y as z b hc with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · simp +decide [PureElement.maslov, PureElement.totalWeight, r, maximum]
    · simp [PureElement.maslov, PureElement.totalWeight, e, maximum, PureElement.idem,
        BimoduleSanity.eq_unitPt a, BimoduleSanity.unitPt]
  refine ⟨⟨fun y as z b hc => ?_, fun y as z _ => hcomp y z as, fun y => ?_, fun y z h => ?_,
    fun y as z h _ => h2 y as z h, hm, fun y as z b hc => ?_, fun y as z => ?_⟩, ⟨?_, hm,
    fun _ _ => 0, fun _ _ _ => rfl, fun y => ?_, fun y as z b hc p hp => ?_⟩,
    fun _ => (DAOperations.allowsOccupied_maximumArcs le_rfl le_rfl).2 ⟨rfl, by omega⟩⟩
  · rcases coeffs y as z b hc with ⟨-, rfl⟩ | ⟨a, -, rfl⟩ <;>
      exact ⟨(hleft y).symm, (hleft z).symm⟩
  · rw [h1, hleft y]
  · exact absurd (Subsingleton.elim y z) h
  · rcases coeffs y as z b hc with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · have hI : Finset.Icc 1 (0 + 2) = {1, 2} := by decide
      simp +decide [PureElement.alexander, PureElement.totalWeight, r, maximum, hI]
    · simp [PureElement.alexander, PureElement.totalWeight, e, maximum, PureElement.idem,
        BimoduleSanity.eq_unitPt a, BimoduleSanity.unitPt]
  · have d0 : ∀ a : PureElement 0 0 ∅, differential (basisElem a) = 0 := fun a =>
      BimoduleSanity.eq_unitPt a ▸ BimoduleSanity.differential_e₀
    match as with
    | [] => rw [DAOperations.relation_nil, hsum _ y, h0, h0, dr, rr, add_zero]
    | [a] =>
      rw [DAOperations.relation_single, hsum _ y, hsum _ y, h0, h0, h1, h1, de, d0, map_zero,
        re, er]
      simp only [ZModModule.add_self]
    | [a, b] =>
      have hab : basisElem a * basisElem b = BimoduleSanity.e₀ := by
        rw [BimoduleSanity.eq_unitPt a, BimoduleSanity.eq_unitPt b]; exact BimoduleSanity.e₀_mul
      rw [DAOperations.relation_pair, hsum _ y, hsum _ y, hsum _ y, d0, d0, map_zero, map_zero,
        hab, BimoduleSanity.e₀, extend_basisElem]
      simp only [h0, h1, h2 _ [a, b] _ le_rfl, ee, map_zero, mul_zero, zero_mul, add_zero,
        zero_add]
      exact ZModModule.add_self _
    | a :: b :: c :: l =>
      exact DAOperations.relation_eq_zero_of_long _ 2 h2 y _ z (by simp) (by simp)
  · intro p hp
    rcases p with t | t <;> simp [DAOperations.boundaryPoints] at hp
    (obtain rfl | rfl : t = 1 ∨ t = 2 := by omega) <;>
      simp +decide [DAOperations.IsUpward, maximumArcs]
  · simp [maximum]
  · rcases p with t | t <;> simp [DAOperations.boundaryPoints] at hp
    (obtain rfl | rfl : t = 1 ∨ t = 2 := by omega) <;>
      rcases coeffs y as z b hc with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;>
      simp +decide [PureElement.totalWeight, r, e, maximumArcs, DAOperations.inputWeight,
        PureElement.idem]

/-- The state `{0, 2}` below a maximum at `2`. -/
def d02 : IdemState (1 + 2) (1 + 1) := ⟨{0, 2}, by decide⟩

/-- The state `{1, 2}` below a maximum at `2`. -/
def d12 : IdemState (1 + 2) (1 + 1) := ⟨{1, 2}, by decide⟩

/-- The state `{2, 3}` below a maximum at `2`. -/
def d23 : IdemState (1 + 2) (1 + 1) := ⟨{2, 3}, by decide⟩

/-- For a maximum at `2` the arrow back is `L_2 L_3`, and `R_1` above gives `R_1` below. -/
theorem op_second :
    ∃ (x y z : (maximum 1 1 ∅ 2 true).Gen) (a : PureElement 1 1 ∅)
      (r s : PureElement (1 + 2) (1 + 1) (maximumPoints 2 true ∅)),
      x.1 = d23 ∧ y.1 = d12 ∧ z.1 = d02 ∧ a.weight 1 = 1 ∧
        r.weight 2 = 1 ∧ r.weight 3 = 1 ∧ (maximum 1 1 ∅ 2 true).op x [] y = basisElem r ∧
        s.weight 1 = 1 ∧ s.weight 3 = 0 ∧ (maximum 1 1 ∅ 2 true).op z [a] y = basisElem s := by
  classical
  have hr := isAllowed_of_bounded (S := maximumPoints 2 true ∅) d23 d12
    (fun t => if t = 2 ∨ t = 3 then 1 else 0) ∅ (fun t ht => by simp; omega) (by decide)
    (by decide) (by decide)
  have hs := isAllowed_of_bounded (S := maximumPoints 2 true ∅) d02 d12
    (fun t => if t = 1 then 1 else 0) ∅ (fun t ht => by simp; omega) (by decide) (by decide)
    (by decide)
  have ha := isAllowed_of_bounded (S := ∅) a0 a1 (fun t => if t = 1 then 1 else 0) ∅
    (fun t ht => by simp; omega) (by decide) (by decide) (by decide)
  let x : (maximum 1 1 ∅ 2 true).Gen := ⟨d23, by unfold IsAllowedBelowMax; decide⟩
  let y : (maximum 1 1 ∅ 2 true).Gen := ⟨d12, by unfold IsAllowedBelowMax; decide⟩
  let z : (maximum 1 1 ∅ 2 true).Gen := ⟨d02, by unfold IsAllowedBelowMax; decide⟩
  refine ⟨x, y, z, ⟨a0, a1, _, _, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩,
    ⟨d23, d12, _, _, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩,
    ⟨d02, d12, _, _, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · refine (if_pos (show DAOperations.Composable _ [] _ from Subtype.ext (by decide))).trans ?_
    refine (if_neg (show x ≠ y from
      fun e => absurd (congrArg (fun g => g.1.1) e) (by decide))).trans ?_
    refine pureOf_eq _ rfl rfl rfl fun t => ?_
    rcases t with _ | _ | _ | _ | n <;> simp [PureElement.totalWeight]
  · have hz : aboveMaximum z.1 z.2 = a0 :=
      Subtype.ext (show (d02.1.erase 2).image (mergeInterval 2) = a0.1 from by decide)
    have hy : aboveMaximum y.1 y.2 = a1 :=
      Subtype.ext (show (d12.1.erase 2).image (mergeInterval 2) = a1.1 from by decide)
    refine (if_pos ?_).trans ?_
    · exact ⟨hz.symm, hy.symm⟩
    refine pureOf_eq _ rfl rfl (by simp) fun t => ?_
    rcases t with _ | _ | _ | _ | n <;> simp [PureElement.totalWeight]

/-- The arcs of a maximum over one upward strand match its upward points, and not those of the
other orientation. -/
theorem maximumArcs_matching :
    DAOperations.IsOrientedMatching (1 + 2) (maximumPoints 1 true {1}) 1 {1} (maximumArcs 1) ∧
      ¬ DAOperations.IsOrientedMatching (1 + 2) (maximumPoints 1 true {1}) 1 ∅ (maximumArcs 1) := by
  refine ⟨?_, fun h => ?_⟩
  · intro p hp
    rcases p with t | t <;> simp [DAOperations.boundaryPoints] at hp
    · (obtain rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 := by omega) <;>
        simp +decide [DAOperations.IsUpward, maximumArcs,
          maximumPoints_values.1, shiftUp]
    · obtain rfl : t = 1 := by omega
      simp +decide [DAOperations.IsUpward, maximumArcs,
        maximumPoints_values.1, shiftUp]
  · have := (h (Sum.inr 1) (by simp [DAOperations.boundaryPoints])).2.2.2
    simp +decide [DAOperations.IsUpward, maximumArcs, maximumPoints_values.1, shiftUp] at this

/-- An interval lies in the state above exactly when the interval it continues to is occupied, or
when it is the merged one and the interval to the right of the maximum is occupied. -/
theorem mem_aboveMaximum {m k c : ℕ} (y : IdemState (m + 2) (k + 1))
    (h : IsAllowedBelowMax m c y.1) (t : ℕ) :
    t ∈ (aboveMaximum y h).1 ↔ shiftUp c t ∈ y.1 ∨ (t = c - 1 ∧ c + 1 ∈ y.1) := by
  obtain ⟨⟨hc, -⟩, -, -⟩ := h
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hac, hay⟩ := Finset.mem_erase.1 ha
    by_cases he : a = c + 1
    · subst he
      refine .inr ⟨?_, hay⟩
      unfold mergeInterval; split_ifs <;> omega
    · refine .inl ?_
      rwa [show shiftUp c (mergeInterval c a) = a by
        unfold shiftUp mergeInterval; split_ifs <;> omega]
  · rintro (ht | ⟨rfl, ht⟩)
    · refine Finset.mem_image.2 ⟨shiftUp c t, Finset.mem_erase.2 ⟨?_, ht⟩, ?_⟩
      · unfold shiftUp; split_ifs <;> omega
      · unfold shiftUp mergeInterval; split_ifs <;> omega
    · refine Finset.mem_image.2 ⟨c + 1, Finset.mem_erase.2 ⟨by omega, ht⟩, ?_⟩
      unfold mergeInterval; split_ifs <;> omega

/-- The intervals outside the state above form the state that a critical point pairs with the
one below: they continue to empty intervals, and with the occupied ones among `c - 1`, `c`,
`c + 1` they make two. -/
theorem aboveMaximum_compl {m k c : ℕ} (y : IdemState (m + 2) (k + 1))
    (h : IsAllowedBelowMax m c y.1) :
    (y.1 ∩ {c - 1, c, c + 1}).card +
        ((Finset.range (m + 1) \ (aboveMaximum y h).1) ∩ {c - 1}).card = 2 ∧
      Disjoint ((Finset.range (m + 1) \ (aboveMaximum y h).1).image (shiftUp c)) y.1 := by
  obtain ⟨⟨hc, hcm⟩, hy, hn⟩ := id h
  refine ⟨?_, Finset.disjoint_left.2 fun u hu huy => ?_⟩
  · have hc1 : c - 1 ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have hm : c - 1 ∈ (aboveMaximum y h).1 ↔ c - 1 ∈ y.1 ∨ c + 1 ∈ y.1 := by
      rw [mem_aboveMaximum, show shiftUp c (c - 1) = c - 1 from if_pos (by omega)]
      simp
    have e₁ : c - 1 ≠ c := by omega
    have e₂ : c - 1 ≠ c + 1 := by omega
    rw [Finset.inter_comm, Finset.inter_comm (Finset.range (m + 1) \ _) {c - 1}]
    by_cases hl : c - 1 ∈ y.1
    · have hr : c + 1 ∉ y.1 := fun e => hn ⟨hl, e⟩
      simp [Finset.insert_inter_of_mem, hl, hr, hy, hm, e₁]
    · by_cases hr : c + 1 ∈ y.1
      · simp [Finset.insert_inter_of_mem, hl, hr, hy, hm]
      · simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, hl, hr, hy, hm, hc1]
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    exact (Finset.mem_sdiff.1 ht).2 ((mem_aboveMaximum y h t).2 (.inl huy))

/-- Intervals to the left of a maximum keep their numbers. -/
theorem aboveMaximum_left :
    ∀ (y : IdemState (2 + 2) (1 + 1)) (h : IsAllowedBelowMax 2 3 y.1),
      y.1 = {0, 3} → (aboveMaximum y h).1 = {0} := by
  intro y h hy
  show (y.1.erase 3).image (mergeInterval 3) = {0}
  rw [hy]; decide

/-- With the right end upward and a strand alongside, a generator goes to itself with `U_1 C_2`,
and the strand carries nothing. -/
theorem op_right_end :
    ∃ (y : (maximum 1 1 {1} 1 false).Gen)
      (r : PureElement (1 + 2) (1 + 1) (maximumPoints 1 false {1})),
      y.1 = b13 ∧ r.weight 1 = 2 ∧ r.weight 3 = 0 ∧ r.gens = {2} ∧
        (maximum 1 1 {1} 1 false).op y [] y = basisElem r := by
  classical
  have h := isAllowed_of_bounded (S := maximumPoints 1 false {1}) b13 b13
    (fun t => if t = 1 then 2 else 0) {2} (fun t ht => if_neg (by omega)) (by decide) (by decide)
    (by decide)
  let y : (maximum 1 1 {1} 1 false).Gen := ⟨b13, by unfold IsAllowedBelowMax; decide⟩
  refine ⟨y, ⟨b13, b13, _, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, rfl, rfl, rfl, rfl,
    ?_⟩
  refine (if_pos (show DAOperations.Composable _ [] _ from rfl)).trans ((if_pos rfl).trans ?_)
  refine pureOf_eq _ rfl rfl rfl (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
    intros <;> simp +decide [PureElement.totalWeight]

/-- The arrow `L_2 L_3` back from the second type of generator to the first is there. -/
theorem op_back_ne_zero :
    ∀ y z : (maximum 1 1 ∅ 2 true).Gen, y.1.1 = {2, 3} → z.1.1 = {1, 2} →
      (maximum 1 1 ∅ 2 true).op y [] z ≠ 0 := by
  classical
  intro y z hy hz
  have ey : y.1 = d23 := Subtype.ext hy
  have ez : z.1 = d12 := Subtype.ext hz
  have hr := isAllowed_of_bounded (S := maximumPoints 2 true ∅) d23 d12
    (fun t => if t = 2 ∨ t = 3 then 1 else 0) ∅ (fun t ht => by simp; omega) (by decide)
    (by decide) (by decide)
  have e : (maximum 1 1 ∅ 2 true).op y [] z =
      basisElem ⟨d23, d12, _, _, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩ := by
    refine (if_pos (show DAOperations.Composable _ [] _ from Subtype.ext ?_)).trans ?_
    · show (y.1.1.erase 2).image (mergeInterval 2) = (z.1.1.erase 2).image (mergeInterval 2)
      rw [hy, hz]; decide
    refine (if_neg (show y ≠ z from fun e => ?_)).trans ?_
    · subst e; exact absurd (hy.symm.trans hz) (by decide)
    refine pureOf_eq _ ey.symm ez.symm rfl fun t => ?_
    rcases t with _ | _ | _ | _ | n <;> simp [PureElement.totalWeight]
  exact fun h => basisElem_ne_zero _ (e.symm.trans h)

/-- With the right end upward, the exterior generator of the strand is pushed to the strand
below. -/
theorem op_push_gens :
    ∀ (y : (maximum 1 1 {1} 1 false).Gen) (a : PureElement 1 1 {1}), y.1.1 = {1, 2} →
      a.gens = {1} → a.weight 1 = 0 → a.left.1 = {0} → a.right.1 = {0} →
      (maximum 1 1 {1} 1 false).op y [a] y ≠ 0 := by
  classical
  intro y a hy hJ hW hl hr
  have ey : y.1 = b12 := Subtype.ext hy
  have hs := isAllowed_of_bounded (S := maximumPoints 1 false {1}) b12 b12
    (fun _ => 0) {3} (fun _ _ => rfl) (by decide) (by decide) (by decide)
  have e : (maximum 1 1 {1} 1 false).op y [a] y =
      basisElem ⟨b12, b12, _, _, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩ := by
    have hab : (aboveMaximum y.1 y.2).1 = {0} := by
      show (y.1.1.erase 1).image (mergeInterval 1) = {0}
      rw [hy]; decide
    refine (if_pos (show DAOperations.Composable _ [a] _ from
      ⟨Subtype.ext (hl.trans hab.symm), Subtype.ext (hr.trans hab.symm)⟩)).trans ?_
    refine pureOf_eq _ ey.symm ey.symm (by rw [hJ]; rfl) (weights_eq ?_ ?_ ?_ ?_ fun n => ?_)
    · simp +decide [PureElement.totalWeight, hJ, a.support 0 (.inl rfl)]
    · simp +decide [PureElement.totalWeight]
    · simp +decide [PureElement.totalWeight]
    · simp +decide [PureElement.totalWeight, hJ, hW]
    · simp +decide [PureElement.totalWeight, hJ, a.support (n + 2) (.inr (by omega))]
  exact fun h => basisElem_ne_zero _ (e.symm.trans h)

/-- An input to the left of the maximum keeps its weight. -/
theorem op_push_left :
    ∀ (z y : (maximum 1 1 ∅ 2 true).Gen) (a : PureElement 1 1 ∅), z.1.1 = {0, 2} →
      y.1.1 = {1, 2} → a.weight 1 = 1 → a.gens = ∅ → a.left.1 = {0} → a.right.1 = {1} →
      (maximum 1 1 ∅ 2 true).op z [a] y ≠ 0 := by
  classical
  intro z y a hz hy hW hJ hl hr
  have ez : z.1 = d02 := Subtype.ext hz
  have ey : y.1 = d12 := Subtype.ext hy
  have hs := isAllowed_of_bounded (S := maximumPoints 2 true ∅) d02 d12
    (fun t => if t = 1 then 1 else 0) ∅ (fun t ht => by simp; omega) (by decide) (by decide)
    (by decide)
  have e : (maximum 1 1 ∅ 2 true).op z [a] y =
      basisElem ⟨d02, d12, _, _, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩ := by
    have hza : (aboveMaximum z.1 z.2).1 = {0} := by
      show (z.1.1.erase 2).image (mergeInterval 2) = {0}
      rw [hz]; decide
    have hya : (aboveMaximum y.1 y.2).1 = {1} := by
      show (y.1.1.erase 2).image (mergeInterval 2) = {1}
      rw [hy]; decide
    refine (if_pos (show DAOperations.Composable _ [a] _ from
      ⟨Subtype.ext (hl.trans hza.symm), Subtype.ext (hr.trans hya.symm)⟩)).trans ?_
    refine pureOf_eq _ ez.symm ey.symm (by rw [hJ]; rfl) (weights_eq ?_ ?_ ?_ ?_ fun n => ?_)
    · simp +decide [PureElement.totalWeight, hJ, a.support 0 (.inl rfl)]
    · simp +decide [PureElement.totalWeight, hJ, hW]
    · simp +decide [PureElement.totalWeight]
    · simp +decide [PureElement.totalWeight]
    · simp +decide [PureElement.totalWeight, hJ, a.support (n + 2) (.inr (by omega))]
  exact fun h => basisElem_ne_zero _ (e.symm.trans h)

/-- `L_1 L_2`. -/
def l12 : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b12 b01 1 1 0 ∅
    (isAllowed_of_bounded _ _ _ _ (below_support 1 1 0) (by decide) (by decide) (by decide))

/-- `U_2 C_1` at `{0, 1}`. -/
def u2c1Left : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b01 b01 0 2 0 {1}
    (isAllowed_of_bounded _ _ _ _ (below_support 0 2 0) (by decide) (by decide) (by decide))

/-- `U_1 U_2` at `{0, 1}`. -/
def u12 : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b01 b01 2 2 0 ∅
    (isAllowed_of_bounded _ _ _ _ (below_support 2 2 0) (by decide) (by decide) (by decide))

/-- `U_2 C_1` at `{1, 2}`. -/
def u2c1Right : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b12 b12 0 2 0 {1}
    (isAllowed_of_bounded _ _ _ _ (below_support 0 2 0) (by decide) (by decide) (by decide))

/-- `U_2 C_1 L_3`. -/
def u2c1l3 : PureElement (1 + 2) (1 + 1) (maximumPoints 1 true {1}) :=
  below b13 b12 0 2 1 {1}
    (isAllowed_of_bounded _ _ _ _ (below_support 0 2 1) (by decide) (by decide) (by decide))

/-- A sum over the generators over one strand. -/
theorem sum_gen {V : Type*} [AddCommMonoid V] (f : (maximum 1 1 {1} 1 true).Gen → V) :
    ∑ z, f z = f g01 + f g12 + f g13 := by
  classical
  have hcases : ∀ u : IdemState (1 + 2) (1 + 1), IsAllowedBelowMax 1 1 u.1 →
      u = b01 ∨ u = b12 ∨ u = b13 := by
    unfold IsAllowedBelowMax; decide
  have hu : (Finset.univ : Finset (maximum 1 1 {1} 1 true).Gen) = {g01, g12, g13} := by
    refine Finset.eq_univ_iff_forall.2 (fun z => ?_) |>.symm
    rcases hcases z.1 z.2 with h | h | h
    · simp [show z = g01 from Subtype.ext h]
    · simp [show z = g12 from Subtype.ext h]
    · simp [show z = g13 from Subtype.ext h]
  rw [hu, Finset.sum_insert, Finset.sum_pair, add_assoc]
  · exact fun e => absurd (congrArg (fun g => g.1.1) e) (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e) <;> exact absurd (congrArg (fun g => g.1.1) e) (by decide)

/-- The structure equation over one strand: the derivative `U_1 U_2` of `U_2 C_1` cancels the
composite of the two arrows, and the differential commutes with the pushed input `L_1`. -/
theorem structure_eq_values :
    (maximum 1 1 {1} 1 true).relation g01 [] g01 = 0 ∧
      (maximum 1 1 {1} 1 true).relation g13 [l1] g12 = 0 := by
  classical
  have ne {y z : (maximum 1 1 {1} 1 true).Gen} (h : y.1.1 ≠ z.1.1) : y ≠ z :=
    fun e => h (e ▸ rfl)
  constructor
  · have d : (maximum 1 1 {1} 1 true).op g01 [] g01 = basisElem u2c1Left := by
      refine (if_pos (show DAOperations.Composable _ [] _ from rfl)).trans ((if_pos rfl).trans ?_)
      refine pureOf_eq u2c1Left rfl rfl (by decide) (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
        intros <;> simp +decide [PureElement.totalWeight, u2c1Left, below]
    have back : (maximum 1 1 {1} 1 true).op g12 [] g01 = basisElem l12 := by
      refine (if_pos (show DAOperations.Composable _ [] _ from Subtype.ext (by decide))).trans ?_
      refine (if_neg (ne (by decide))).trans ?_
      refine pureOf_eq l12 rfl rfl rfl (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
        intros <;> simp +decide [PureElement.totalWeight, l12, below]
    have z13 : (maximum 1 1 {1} 1 true).op g01 [] g13 = 0 := op_zero.1
    have sq : basisElem u2c1Left * basisElem u2c1Left = 0 := by
      rw [mul_def, mulHom_basisElem, PureElement.mul,
        if_neg fun a => by
          simpa [u2c1Left, below] using Finset.disjoint_left.1 a.2 (Finset.mem_singleton_self 1)]
      rfl
    have rl : basisElem r21 * basisElem l12 = basisElem u12 :=
      basisElem_mul r21 l12 u12 rfl (Finset.disjoint_empty_left _) rfl rfl
        (fun t => by rcases t with _ | _ | _ | _ | n <;> rfl) rfl
    have dd : differential (basisElem u2c1Left) = basisElem u12 :=
      differential_of_gens u2c1Left u12 1 rfl rfl rfl
        (funext fun t => by rcases t with _ | _ | _ | _ | n <;> rfl) rfl
    rw [DAOperations.relation_nil, sum_gen, d, op_nil.1, back, z13, sq, rl, dd, zero_mul,
      zero_add, add_zero]
    exact ZModModule.add_self _
  · have d13 := op_nil.2
    have d12 : (maximum 1 1 {1} 1 true).op g12 [] g12 = basisElem u2c1Right := by
      refine (if_pos (show DAOperations.Composable _ [] _ from rfl)).trans ((if_pos rfl).trans ?_)
      refine pureOf_eq u2c1Right rfl rfl (by decide) (weights_eq ?_ ?_ ?_ ?_ ?_) <;>
        intros <;> simp +decide [PureElement.totalWeight, u2c1Right, below]
    have up (z : (maximum 1 1 {1} 1 true).Gen) (h : (aboveMaximum z.1 z.2).1 ≠ {1}) :
        (maximum 1 1 {1} 1 true).op g13 [] z = 0 :=
      if_neg fun e => h ((congrArg Subtype.val e).symm.trans (by decide))
    have push : (maximum 1 1 {1} 1 true).op g13 [l1] g01 = 0 := by
      refine (if_pos (show DAOperations.Composable _ [l1] _ from
        ⟨Subtype.ext (by decide), Subtype.ext (by decide)⟩)).trans ?_
      refine pureOf_eq_zero fun a => absurd (a.1 2) ?_
      simp +decide
    have stay : (maximum 1 1 {1} 1 true).op g13 [l1] g13 = 0 :=
      if_neg fun e => absurd (congrArg Subtype.val e.2) (by decide)
    have same : basisElem l3 * basisElem u2c1Right = basisElem u2c1l3 :=
      basisElem_mul l3 u2c1Right u2c1l3 rfl (Finset.disjoint_empty_left _) rfl rfl
        (fun t => by rcases t with _ | _ | _ | _ | n <;> rfl) rfl
    have same' : basisElem u2c1 * basisElem l3 = basisElem u2c1l3 :=
      basisElem_mul u2c1 l3 u2c1l3 rfl (Finset.disjoint_empty_right _) rfl rfl
        (fun t => by rcases t with _ | _ | _ | _ | n <;> rfl) rfl
    have dl3 : differential (basisElem l3) = 0 := by simp [differential, l3, below]
    have dl1 : differential (basisElem l1) = 0 := by simp [differential, l1, above]
    rw [DAOperations.relation_single, sum_gen, sum_gen, dl1, map_zero, op_one.1, dl3,
      up g01 (by decide), up g12 (by decide), d13, push, d12, stay, same, same']
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    exact ZModModule.add_self _

/-- For every slice and both orientations the maximum is a type DA bimodule adapted to its
one-manifold: the structure equation holds for all inputs of the incoming algebra. -/
theorem maximum_isAdaptedDABimodule {m k c : ℕ} {S : Finset ℕ} (up : Bool)
    (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (maximum m k S c up).IsDABimodule ∧ (maximum m k S c up).IsAdapted (maximumArcs c) :=
  ⟨maximum_isDABimodule hS hc hcm, maximum_isAdapted hS hc hcm⟩

/-- Over one strand the structure equation holds at the inputs `L_1`, `C_1` and `L_1, C_1`, on
which the operations with an input are not zero. -/
theorem relation_inputs (z : (maximum 1 1 {1} 1 true).Gen) :
    (maximum 1 1 {1} 1 true).op g13 [l1] g12 ≠ 0 ∧
      (maximum 1 1 {1} 1 true).relation g13 [l1] z = 0 ∧
      (maximum 1 1 {1} 1 true).relation g12 [c1] z = 0 ∧
      (maximum 1 1 {1} 1 true).relation g13 [l1, c1] z = 0 := by
  have h := (maximum_isAdaptedDABimodule (m := 1) (k := 1) (S := {1}) true (by decide) le_rfl
    one_le_two).1.structure_eq
  exact ⟨fun e => basisElem_ne_zero l3 (op_one.1.symm.trans e), h _ _ _, h _ _ _, h _ _ _⟩

end MaximumSanity

end BorderedKnot

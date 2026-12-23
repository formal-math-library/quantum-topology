/-
Tests of the bimodules of crossings.
-/
import Canon.BorderedKnot.Crossing
import Canon.BorderedKnot.SliceAlgebra.Sanity
import Canon.Lemmas.BorderedKnot.AdaptedRows
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.OppositeCrossing
import Mathlib.Tactic.NormNum

/-!
# Tests of the bimodules of crossings

* Partial Kauffman states: the twelve generators of a crossing of two strands, the states below,
  and none when the crossing is not inside the slice.
* Local gradings for both strands upwards, both downwards and opposite directions, of both kinds
  of crossing.
* Operations of a positive crossing of two upward strands: `δ¹(W) = L_1 S`, `δ¹(E) = R_2 S`,
  `W · R_1 = N`, `N · L_1 = U_2 W`, `S · C_2 = R_1 W`, an operation with two inputs, and values
  that are zero.
* Two occupied intervals: inputs of every kind between all four corners, exterior generators that
  are used up or pass through, and the source's example `δ³(S, U_1, U_2²)`.
* A third strand beside the crossing passes through.
* The negative crossing turns these round, with the inputs in reverse order: the three rules for
  no, one and two inputs, its idempotents, and the printed actions for any slice and position.
* The four corners are the four regions at a crossing, told apart by their refined gradings.
* The one-manifold of a crossing.
* Both bimodules satisfy the structure equation and are adapted to that one-manifold; the weight
  grading of an operation balances the vectors of `ℚ^m` of its two corners.
-/

namespace BorderedKnot

namespace CrossingSanity

open SliceAlgebra SliceAlgebraSanity

/-! ### Generators and gradings -/

/-- Whether a corner fits a state at the crossing of two strands. -/
def fitsHere (k : ℕ) (p : Corner × IdemState 2 k) : Bool :=
  match p.1 with
  | .north => decide (1 ∈ p.2.1)
  | .south => decide (1 ∉ p.2.1)
  | .west => decide (1 ∉ p.2.1 ∧ 0 ∈ p.2.1)
  | .east => decide (1 ∉ p.2.1 ∧ 2 ∈ p.2.1)

theorem card_eq (k : ℕ) :
    Fintype.card (CrossingState 2 k 1) =
      (Finset.univ.filter fun p : Corner × IdemState 2 k => fitsHere k p = true).card := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  obtain ⟨q, y⟩ := p
  cases q <;> simp [fitsHere, Corner.Fits]

/-- A crossing of two strands has twelve generators: one, five, five and one for zero to three
occupied intervals. -/
theorem card_crossingState :
    Fintype.card (CrossingState 2 0 1) = 1 ∧ Fintype.card (CrossingState 2 1 1) = 5 ∧
      Fintype.card (CrossingState 2 2 1) = 5 ∧ Fintype.card (CrossingState 2 3 1) = 1 := by
  simp only [card_eq]
  decide +kernel

/-- No generators for a crossing outside the slice. -/
theorem crossingState_isEmpty :
    IsEmpty (CrossingState 2 1 2) ∧ IsEmpty (CrossingState 2 1 0) :=
  ⟨⟨fun g => absurd g.2.1.2 (by omega)⟩, ⟨fun g => absurd g.2.1.1 (by omega)⟩⟩

/-- West and east move an outer occupied interval to the middle; north and south keep the state. -/
theorem lowerState_values :
    Corner.west.lowerState 1 {0} = {1} ∧ Corner.east.lowerState 1 {2} = {1} ∧
      Corner.north.lowerState 1 {1} = {1} ∧ Corner.south.lowerState 1 {0, 2} = {0, 2} := by
  decide

/-- Both strands upwards: the corner between the outgoing ends is north, with `(M, A) =
(-1, -1/2)`; the corner between the incoming ends is south, with `(0, 1/2)`. -/
theorem gradings_up :
    Corner.north.maslov {1, 2} 1 = -1 ∧ Corner.north.alexander {1, 2} 1 = -1 / 2 ∧
      Corner.south.maslov {1, 2} 1 = 0 ∧ Corner.south.alexander {1, 2} 1 = 1 / 2 ∧
      Corner.west.alexander {1, 2} 1 = 0 ∧ Corner.east.maslov {1, 2} 1 = 0 := by
  simp +decide [Corner.maslov, Corner.alexander, Corner.grading, Corner.betweenOutgoing,
    Corner.positiveSign]
  norm_num

/-- Both strands downwards: south is between the outgoing ends. -/
theorem gradings_down :
    Corner.south.maslov ∅ 1 = -1 ∧ Corner.south.alexander ∅ 1 = -1 / 2 ∧
      Corner.north.maslov ∅ 1 = 0 ∧ Corner.north.alexander ∅ 1 = 1 / 2 := by
  simp +decide [Corner.maslov, Corner.alexander, Corner.grading, Corner.betweenOutgoing,
    Corner.positiveSign]
  norm_num

/-- Opposite directions make the crossing negative: the corner between the outgoing ends, east
when the left end below is upward and west otherwise, has `(M, A) = (1, 1/2)`. -/
theorem gradings_opposite :
    Corner.east.maslov {1} 1 = 1 ∧ Corner.east.alexander {1} 1 = 1 / 2 ∧
      Corner.west.maslov {1} 1 = 0 ∧ Corner.west.alexander {1} 1 = -1 / 2 ∧
      Corner.west.maslov {2} 1 = 1 ∧ Corner.west.alexander {2} 1 = 1 / 2 ∧
      Corner.north.maslov {1} 1 = 0 ∧ Corner.north.alexander {1} 1 = 0 := by
  simp +decide [Corner.maslov, Corner.alexander, Corner.grading, Corner.betweenOutgoing,
    Corner.positiveSign]
  norm_num

/-! ### Elements of `B(2, 1, {1, 2})` -/

/-- The upward points below the crossing of two upward strands. -/
def below : Finset ℕ := ({1, 2} : Finset ℕ).image (Equiv.swap 1 (1 + 1))

/-- The state `{0}`. -/
def t0 : IdemState 2 1 := ⟨{0}, by decide⟩

/-- The state `{1}`. -/
def t1 : IdemState 2 1 := ⟨{1}, by decide⟩

/-- The state `{2}`. -/
def t2 : IdemState 2 1 := ⟨{2}, by decide⟩

/-- The weight `a` at the point `1` and `b` at the point `2`. -/
def at12 (a b : ℕ) : ℕ → ℕ := fun t => if t = 1 then a else if t = 2 then b else 0

theorem at12_support (a b : ℕ) : ∀ t, t = 0 ∨ 2 < t → at12 a b t = 0 := fun t h => by
  simp only [at12]; split <;> [omega; split <;> omega]

/-- A pure element with the weights `a` and `b`. -/
def elem {S : Finset ℕ} (x y : IdemState 2 1) (a b : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed 2 S x.1 y.1 (at12 a b) J) : PureElement 2 1 S :=
  ⟨x, y, at12 a b, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `R_1` above. -/
def r1' : PureElement 2 1 {1, 2} :=
  elem t0 t1 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support 1 0) (by decide) (by decide) (by decide))

/-- `L_1` above. -/
def l1' : PureElement 2 1 {1, 2} :=
  elem t1 t0 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support 1 0) (by decide) (by decide) (by decide))

/-- `R_2` above. -/
def r2' : PureElement 2 1 {1, 2} :=
  elem t1 t2 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support 0 1) (by decide) (by decide) (by decide))

/-- `C_2` at `{0}` above. -/
def c2' : PureElement 2 1 {1, 2} :=
  elem t0 t0 0 0 {2} (isAllowed_of_bounded _ _ _ _ (at12_support 0 0) (by decide) (by decide) (by decide))

/-- `R_1` below. -/
def r1b : PureElement 2 1 below :=
  elem t0 t1 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support 1 0) (by decide) (by decide) (by decide))

/-- `L_1` below. -/
def l1b : PureElement 2 1 below :=
  elem t1 t0 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support 1 0) (by decide) (by decide) (by decide))

/-- `R_2` below. -/
def r2b : PureElement 2 1 below :=
  elem t1 t2 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support 0 1) (by decide) (by decide) (by decide))

/-- `U_2` at `{1}` below. -/
def u2b : PureElement 2 1 below :=
  elem t1 t1 0 2 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support 0 2) (by decide) (by decide) (by decide))

/-- North. -/
def genN : CrossingState 2 1 1 := ⟨(.north, t1), by decide, by simp +decide [Corner.Fits, t1]⟩

/-- South, to the left. -/
def genS₀ : CrossingState 2 1 1 := ⟨(.south, t0), by decide, by simp +decide [Corner.Fits, t0]⟩

/-- South, to the right. -/
def genS₂ : CrossingState 2 1 1 := ⟨(.south, t2), by decide, by simp +decide [Corner.Fits, t2]⟩

/-- West. -/
def genW : CrossingState 2 1 1 := ⟨(.west, t0), by decide, by simp +decide [Corner.Fits, t0]⟩

/-- East. -/
def genE : CrossingState 2 1 1 := ⟨(.east, t2), by decide, by simp +decide [Corner.Fits, t2]⟩

/-- The operation of the crossing, from its weights. -/
theorem output_eq (X Y : CrossingState 2 1 1) (T : ℕ → ℕ) (J drop : Finset ℕ)
    (r : PureElement 2 1 below) (hl : r.left = X.lower) (hr : r.right = Y.lower)
    (hJ : r.gens = (J \ drop).image (Equiv.swap 1 (1 + 1)))
    (hT : ∀ t, ((T (Equiv.swap 1 (1 + 1) t) : ℤ) +
      if t = 1 then (X.corner.grading.1 - Y.corner.grading.1) / 2
      else if t = 1 + 1 then (X.corner.grading.2 - Y.corner.grading.2) / 2 else 0) =
        r.totalWeight t) :
    crossingOutput (S := {1, 2}) 1 X Y T J drop = basisElem r :=
  SliceAlgebraSanity.pureOf_eq r hl hr hJ hT

theorem weights_eq {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ n, P (n + 3)) :
    ∀ t, P t
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | n + 3 => h n

/-- `δ¹(W) = L_1 ⊗ S` and `δ¹(E) = R_2 ⊗ S`. -/
theorem op_nil :
    (positiveCrossing 2 1 {1, 2} 1).op genW [] genS₀ = basisElem l1b ∧
      (positiveCrossing 2 1 {1, 2} 1).op genE [] genS₂ = basisElem r2b := by
  classical
  constructor
  · refine (if_pos (show DAOperations.Composable genW.upper [] genS₀.upper from rfl)).trans ?_
    refine (if_pos (show _ ∧ _ from ⟨Or.inl rfl, rfl⟩)).trans ?_
    refine output_eq _ _ _ _ _ l1b (by decide) (by decide) (by decide) (weights_eq ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [genW, genS₀, CrossingState.corner, Corner.grading,
        PureElement.totalWeight, l1b, elem, at12, Equiv.swap_apply_def]
  · refine (if_pos (show DAOperations.Composable genE.upper [] genS₂.upper from rfl)).trans ?_
    refine (if_pos (show _ ∧ _ from ⟨Or.inr rfl, rfl⟩)).trans ?_
    refine output_eq _ _ _ _ _ r2b (by decide) (by decide) (by decide) (weights_eq ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [genE, genS₂, CrossingState.corner, Corner.grading,
        PureElement.totalWeight, r2b, elem, at12, Equiv.swap_apply_def]

/-- `δ²(W, R_1) = N` and `δ²(N, L_1) = U_2 ⊗ W`. -/
theorem op_west_north :
    (positiveCrossing 2 1 {1, 2} 1).op genW [r1'] genN = basisElem (PureElement.idem t1) ∧
      (positiveCrossing 2 1 {1, 2} 1).op genN [l1'] genW = basisElem u2b := by
  classical
  constructor
  · refine (if_pos (show DAOperations.Composable genW.upper [r1'] genN.upper from ⟨rfl, rfl⟩)).trans ?_
    simp only [crossingOne]
    rw [if_neg (by decide), if_pos (by simp +decide [crossingMoves, genW, genN,
      CrossingState.corner, r1', elem, at12])]
    refine output_eq _ _ _ _ _ (PureElement.idem t1) (by decide) (by decide) (by decide)
      (weights_eq ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [genW, genN, CrossingState.corner, Corner.grading,
        PureElement.totalWeight, PureElement.idem, r1', elem, at12, Equiv.swap_apply_def]
  · refine (if_pos (show DAOperations.Composable genN.upper [l1'] genW.upper from ⟨rfl, rfl⟩)).trans ?_
    simp only [crossingOne]
    rw [if_neg (by decide), if_pos (by simp +decide [crossingMoves, genN, genW,
      CrossingState.corner])]
    refine output_eq _ _ _ _ _ u2b (by decide) (by decide) (by decide)
      (weights_eq ?_ ?_ ?_ ?_) <;>
      intros <;> simp +decide [genW, genN, CrossingState.corner, Corner.grading,
        PureElement.totalWeight, u2b, l1', elem, at12, Equiv.swap_apply_def]

/-- `δ²(S, C_2) = R_1 ⊗ W`: the exterior generator is used up. -/
theorem op_south_west :
    (positiveCrossing 2 1 {1, 2} 1).op genS₀ [c2'] genW = basisElem r1b := by
  classical
  refine (if_pos (show DAOperations.Composable genS₀.upper [c2'] genW.upper from ⟨rfl, rfl⟩)).trans ?_
  simp only [crossingOne]
  rw [if_pos (by decide), if_neg (by decide),
    if_pos (by simp +decide [genW, CrossingState.corner, c2', elem, at12]),
    if_neg (by simp +decide [c2', elem]), add_zero]
  refine output_eq _ _ _ _ _ r1b (by decide) (by decide) (by decide)
    (weights_eq ?_ ?_ ?_ ?_) <;>
    intros <;> simp +decide [genW, genS₀, CrossingState.corner, Corner.grading,
      PureElement.totalWeight, r1b, c2', elem, at12, Equiv.swap_apply_def]

/-- `δ³(S, R_1, R_2) = R_1 ⊗ E`: the weights of the product are equal at the two positions and
the first input is heavier at the left one. -/
theorem op_two :
    (positiveCrossing 2 1 {1, 2} 1).op genS₀ [r1', r2'] genE = basisElem r1b := by
  classical
  refine (if_pos (show DAOperations.Composable genS₀.upper [r1', r2'] genE.upper from
    ⟨rfl, rfl, rfl⟩)).trans ?_
  simp only [crossingTwo]
  rw [if_pos (by simp +decide [genS₀, genE, CrossingState.corner, r1', r2', elem, at12])]
  refine output_eq _ _ _ _ _ r1b (by decide) (by decide) (by decide)
    (weights_eq ?_ ?_ ?_ ?_) <;>
    intros <;> simp +decide [genE, genS₀, CrossingState.corner, Corner.grading,
      PureElement.totalWeight, r1b, r1', r2', elem, at12, Equiv.swap_apply_def]

/-- Two inputs whose weights add up to the same at both positions lead from south to east when the
first is heavier at the left one. -/
theorem exists_south_east_two :
    ∃ (X Y : CrossingState 2 1 1) (a b : PureElement 2 1 {1, 2}),
      X.corner = .south ∧ Y.corner = .east ∧ a.weight 2 < a.weight 1 ∧
        a.weight 1 + b.weight 1 = a.weight 2 + b.weight 2 ∧
        (positiveCrossing 2 1 {1, 2} 1).op X [a, b] Y ≠ 0 :=
  ⟨genS₀, genE, r1', r2', rfl, rfl, by decide, by decide,
    op_two ▸ SliceAlgebraSanity.basisElem_ne_zero _⟩

/-- North has no operation without input, south none to south at another state, and more than two
inputs give zero. -/
theorem op_zero :
    (positiveCrossing 2 1 {1, 2} 1).op genN [] genN = 0 ∧
      (positiveCrossing 2 1 {1, 2} 1).op genS₀ [r1'] genS₂ = 0 ∧
      ∀ (X Y : CrossingState 2 1 1) (a b c : PureElement 2 1 {1, 2}),
        (positiveCrossing 2 1 {1, 2} 1).op X [a, b, c] Y = 0 := by
  classical
  refine ⟨?_, ?_, fun X Y a b c => ?_⟩
  · exact (if_pos (show DAOperations.Composable genN.upper [] genN.upper from rfl)).trans
      (if_neg (by simp +decide [genN, CrossingState.corner]))
  · exact if_neg (fun h => absurd (congrArg Subtype.val h.2) (by decide))
  · simp [positiveCrossing]

/-- The negative crossing: `δ¹(S) = R_1 ⊗ W`, and south has `(M, A)` of opposite sign. -/
theorem negative_values :
    (negativeCrossing 2 1 {1, 2} 1).op genS₀ [] genW = basisElem r1b ∧
      (negativeCrossing 2 1 {1, 2} 1).maslov genN = 1 ∧
      (negativeCrossing 2 1 {1, 2} 1).alexander genN = 1 / 2 ∧
      (positiveCrossing 2 1 {1, 2} 1).maslov genN = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show opposite ((positiveCrossing 2 1 {1, 2} 1).op genW [] genS₀) = basisElem r1b
    rw [op_nil.1]
    exact (extend_basisElem _ _).trans rfl
  all_goals
    simp +decide [negativeCrossing, positiveCrossing, genN, CrossingState.corner, Corner.maslov,
      Corner.alexander, Corner.grading, Corner.betweenOutgoing, Corner.positiveSign]
  norm_num

/-- There are exactly the four corners, all different. -/
theorem card_corner : Fintype.card Corner = 4 ∧
    ({.north, .south, .west, .east} : Finset Corner).card = 4 :=
  ⟨rfl, by decide⟩

/-- The four quadrants are told apart by their refined gradings, which are all four vectors with
coordinates `±1/4` at the two strands. -/
theorem grading_bijective_signs : Function.Injective Corner.grading ∧
    ∀ v ∈ ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ), ∃ q, Corner.grading q = v := by
  refine ⟨fun a b h => ?_, by decide⟩
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The corner `q` with the occupied intervals `y` above and `x` below gives each of the four
regions at a crossing of two strands one mark: its quadrant if chosen, an interval of it above that
is not occupied, or one below that is. -/
def oneMarkEach (q : Corner) (y x : Finset ℕ) : Bool :=
  let mark (b : Bool) : ℕ := if b then 1 else 0
  mark (decide (q = .west)) + mark (decide (0 ∉ y)) + mark (decide (0 ∈ x)) == 1 &&
    mark (decide (q = .east)) + mark (decide (2 ∉ y)) + mark (decide (2 ∈ x)) == 1 &&
    mark (decide (q = .north)) + mark (decide (1 ∉ y)) == 1 &&
    mark (decide (q = .south)) + mark (decide (1 ∈ x)) == 1

/-- North, south, west and east are the quadrants above, below, to the left and to the right: a
corner and two sets of intervals are a partial Kauffman state exactly when every region gets one
mark. -/
theorem fits_iff_oneMarkEach : ∀ y ∈ (Finset.range 3).powerset, ∀ x ∈ (Finset.range 3).powerset,
    ∀ q : Corner, (q.Fits 1 y ∧ q.lowerState 1 y = x) ↔ oneMarkEach q y x = true := by
  let fits (q : Corner) (y : Finset ℕ) : Bool := match q with
    | .north => decide (1 ∈ y)
    | .south => decide (1 ∉ y)
    | .west => decide (1 ∉ y ∧ 0 ∈ y)
    | .east => decide (1 ∉ y ∧ 2 ∈ y)
  have hfits : ∀ q y, Corner.Fits 1 y q ↔ fits q y = true := fun q y => by
    cases q <;> simp [fits, Corner.Fits]
  simp only [hfits, fits]
  decide +kernel

/-- A crossing further to the right has partial Kauffman states too. -/
theorem crossingState_second : Nonempty (CrossingState 3 1 2) :=
  ⟨⟨(.north, ⟨{2}, by decide⟩), by decide, by simp [Corner.Fits]⟩⟩

/-- North of two upward strands has Alexander grading minus one half. -/
theorem alexander_north : Corner.north.alexander {1, 2} 1 = -1 / 2 := gradings_up.2.1

/-- North of two upward strands has Maslov grading minus one. -/
theorem maslov_north : Corner.north.maslov {1, 2} 1 = -1 := gradings_up.1

/-- North of a negative crossing has both gradings of the opposite sign. -/
theorem negativeCrossing_north :
    ∀ g : CrossingState 2 1 1, g.corner = .north →
      (negativeCrossing 2 1 {1, 2} 1).maslov g = 1 ∧
        (negativeCrossing 2 1 {1, 2} 1).alexander g = 1 / 2 := fun g hg => by
  show -g.corner.maslov _ 1 = 1 ∧ -g.corner.alexander _ 1 = 1 / 2
  rw [hg]
  simp +decide [Corner.maslov, Corner.alexander, Corner.grading, Corner.betweenOutgoing,
    Corner.positiveSign]
  norm_num

/-- The top end at the left of a crossing continues to the bottom end at the right. -/
theorem crossingArcs_top : crossingArcs 1 (Sum.inr 1) = Sum.inl 2 := by decide

/-- West goes to south without input, with a non-zero coefficient. -/
theorem exists_west_south :
    ∃ X Y : CrossingState 2 1 1, X.corner = .west ∧ Y.corner = .south ∧
      (positiveCrossing 2 1 {1, 2} 1).op X [] Y ≠ 0 :=
  ⟨genW, genS₀, rfl, rfl, op_nil.1 ▸ SliceAlgebraSanity.basisElem_ne_zero _⟩

/-- East goes to south without input, with a non-zero coefficient. -/
theorem exists_east_south :
    ∃ X Y : CrossingState 2 1 1, X.corner = .east ∧ Y.corner = .south ∧
      (positiveCrossing 2 1 {1, 2} 1).op X [] Y ≠ 0 :=
  ⟨genE, genS₂, rfl, rfl, op_nil.2 ▸ SliceAlgebraSanity.basisElem_ne_zero _⟩

/-- The state `{0, 2}`. -/
def t02 : IdemState 2 2 := ⟨{0, 2}, by decide⟩

/-- A pure element of `B(2, 2, S)`. -/
def elem2 {S : Finset ℕ} (x y : IdemState 2 2) (a b : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed 2 S x.1 y.1 (at12 a b) J) : PureElement 2 2 S :=
  ⟨x, y, at12 a b, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- South goes to east along an exterior generator whose monomial is heavier by a full turn. -/
theorem exists_south_east :
    ∃ (X Y : CrossingState 2 2 1) (a : PureElement 2 2 {1, 2}),
      X.corner = .south ∧ Y.corner = .east ∧ a.gens = {2} ∧ a.weight 1 = 2 ∧ a.weight 2 = 0 ∧
        (positiveCrossing 2 2 {1, 2} 1).op X [a] Y ≠ 0 := by
  classical
  let a : PureElement 2 2 {1, 2} := elem2 t02 t02 2 0 {2}
    (isAllowed_of_bounded _ _ _ _ (at12_support 2 0) (by decide) (by decide) (by decide))
  let X : CrossingState 2 2 1 :=
    ⟨(.south, t02), by decide, by simp +decide [Corner.Fits, t02]⟩
  let Y : CrossingState 2 2 1 :=
    ⟨(.east, t02), by decide, by simp +decide [Corner.Fits, t02]⟩
  let r : PureElement 2 2 below := elem2 t02 ⟨{0, 1}, by decide⟩ 2 1 ∅
    (isAllowed_of_bounded _ _ _ _ (at12_support 2 1) (by decide) (by decide) (by decide))
  refine ⟨X, Y, a, rfl, rfl, rfl, rfl, rfl, ?_⟩
  suffices e : (positiveCrossing 2 2 {1, 2} 1).op X [a] Y = basisElem r from
    e ▸ SliceAlgebraSanity.basisElem_ne_zero r
  refine (if_pos (show DAOperations.Composable X.upper [a] Y.upper from ⟨rfl, rfl⟩)).trans ?_
  simp only [crossingOne]
  rw [if_pos (show X.corner = .south from rfl), if_neg (show Y.corner ≠ .south by decide),
    if_pos (by simp +decide [X, Y, CrossingState.corner, a, elem2, at12]),
    if_neg (by simp +decide [a, elem2]), add_zero]
  refine SliceAlgebraSanity.pureOf_eq r rfl (Subtype.ext (by decide)) (by decide)
    (weights_eq ?_ ?_ ?_ ?_) <;>
    intros <;> simp +decide [X, Y, CrossingState.corner, Corner.grading,
      PureElement.totalWeight, r, a, elem2, at12, Equiv.swap_apply_def]

/-- West keeps to itself when the left position is at least as heavy as the right one. -/
theorem exists_west_west :
    ∃ (X : CrossingState 2 2 1) (a : PureElement 2 2 {1, 2}),
      X.corner = .west ∧ a.weight 1 = 2 ∧ a.weight 2 = 0 ∧
        (positiveCrossing 2 2 {1, 2} 1).op X [a] X ≠ 0 := by
  classical
  let a : PureElement 2 2 {1, 2} := elem2 t02 t02 2 0 ∅
    (isAllowed_of_bounded _ _ _ _ (at12_support 2 0) (by decide) (by decide) (by decide))
  let X : CrossingState 2 2 1 :=
    ⟨(.west, t02), by decide, by simp +decide [Corner.Fits, t02]⟩
  let r : PureElement 2 2 below := elem2 ⟨{1, 2}, by decide⟩ ⟨{1, 2}, by decide⟩ 0 2 ∅
    (isAllowed_of_bounded _ _ _ _ (at12_support 0 2) (by decide) (by decide) (by decide))
  refine ⟨X, a, rfl, rfl, rfl, ?_⟩
  suffices e : (positiveCrossing 2 2 {1, 2} 1).op X [a] X = basisElem r from
    e ▸ SliceAlgebraSanity.basisElem_ne_zero r
  refine (if_pos (show DAOperations.Composable X.upper [a] X.upper from ⟨rfl, rfl⟩)).trans ?_
  simp only [crossingOne]
  rw [if_neg (show X.corner ≠ .south by decide),
    if_pos (by simp +decide [crossingMoves, X, CrossingState.corner, a, elem2, at12])]
  refine SliceAlgebraSanity.pureOf_eq r (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) (weights_eq ?_ ?_ ?_ ?_) <;>
    intros <;> simp +decide [X, CrossingState.corner, Corner.grading,
      PureElement.totalWeight, r, a, elem2, at12, Equiv.swap_apply_def]

/-! ### Two occupied intervals -/

/-- The state `{0, 1}`. -/
def t01 : IdemState 2 2 := ⟨{0, 1}, by decide⟩

/-- The state `{1, 2}`. -/
def t12 : IdemState 2 2 := ⟨{1, 2}, by decide⟩

/-- South over `{0, 2}`. -/
def south₂ : CrossingState 2 2 1 := ⟨(.south, t02), by decide, by simp +decide [Corner.Fits]⟩

/-- West over `{0, 2}`. -/
def west₂ : CrossingState 2 2 1 := ⟨(.west, t02), by decide, by simp +decide [Corner.Fits]⟩

/-- East over `{0, 2}`. -/
def east₂ : CrossingState 2 2 1 := ⟨(.east, t02), by decide, by simp +decide [Corner.Fits]⟩

/-- North over `{0, 1}`. -/
def north₀₁ : CrossingState 2 2 1 := ⟨(.north, t01), by decide, by simp +decide [Corner.Fits]⟩

/-- North over `{1, 2}`. -/
def north₁₂ : CrossingState 2 2 1 := ⟨(.north, t12), by decide, by simp +decide [Corner.Fits]⟩

/-- The conditions on an element of `B(2, 2, S)`, point by point. -/
def Allowed₂ (S : Finset ℕ) (x y : IdemState 2 2) (a b : ℕ) (J : Finset ℕ) : Prop :=
  (∀ t ∈ Finset.range (2 + 1),
    |SliceState.countFrom x.1 t - SliceState.countFrom y.1 t| ≤ at12 a b t ∧
    ((at12 a b t : ℤ) - (SliceState.countFrom x.1 t - SliceState.countFrom y.1 t)) % 2 = 0 ∧
    SliceState.countFrom x.1 (t + 1) ≤ SliceState.countFrom y.1 t ∧
    SliceState.countFrom y.1 (t + 1) ≤ SliceState.countFrom x.1 t) ∧
  J ⊆ S ∩ Finset.Icc 1 2 ∧
  ∀ i ∈ Finset.range (2 + 1), ∀ j ∈ Finset.range (2 + 1), i < j → i ∉ x.1 ∩ y.1 → j ∉ x.1 ∩ y.1 →
    ∃ t ∈ Finset.Ioc i j,
      ¬ (SliceState.countFrom x.1 t = SliceState.countFrom y.1 t ∧ 2 ≤ at12 a b t)

instance (S : Finset ℕ) (x y : IdemState 2 2) (a b : ℕ) (J : Finset ℕ) :
    Decidable (Allowed₂ S x y a b J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- An element above the crossing. -/
def top₂ (x y : IdemState 2 2) (a b : ℕ) (J : Finset ℕ)
    (h : Allowed₂ {1, 2} x y a b J := by decide) : PureElement 2 2 {1, 2} :=
  elem2 x y a b J (isAllowed_of_bounded _ _ _ _ (at12_support a b) h.2.1 h.1 h.2.2)

/-- An element below the crossing. -/
def bottom₂ (x y : IdemState 2 2) (a b : ℕ) (J : Finset ℕ)
    (h : Allowed₂ below x y a b J := by decide) : PureElement 2 2 below :=
  elem2 x y a b J (isAllowed_of_bounded _ _ _ _ (at12_support a b) h.2.1 h.1 h.2.2)

/-- An output at two positions, from its weights there. -/
theorem output₂_eq (X Y : CrossingState 2 2 1) (T : ℕ → ℕ) (J drop : Finset ℕ)
    (r : PureElement 2 2 below) (hs : ∀ t, t = 0 ∨ 2 < t → T t = 0)
    (h : r.left = X.lower ∧ r.right = Y.lower ∧
      r.gens = (J \ drop).image (Equiv.swap 1 (1 + 1)) ∧
      (T 2 : ℤ) + (X.corner.grading.1 - Y.corner.grading.1) / 2 = r.totalWeight 1 ∧
      (T 1 : ℤ) + (X.corner.grading.2 - Y.corner.grading.2) / 2 = r.totalWeight 2) :
    crossingOutput (S := {1, 2}) 1 X Y T J drop = basisElem r := by
  refine SliceAlgebraSanity.pureOf_eq r h.1 h.2.1 h.2.2.1 fun t => ?_
  by_cases ht : t = 0 ∨ 2 < t
  · have hr : t ∉ r.gens := fun e => by
      have := Finset.mem_Icc.1 (Finset.mem_inter.1 (r.gens_subset e)).2
      omega
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), hs t ht, if_neg (by omega),
      if_neg (by omega), PureElement.totalWeight, r.support t ht, if_neg hr]
    simp
  · obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
    · simpa using h.2.2.2.1
    · simpa using h.2.2.2.2

theorem totalWeight_support (a : PureElement 2 2 {1, 2}) (t : ℕ) (ht : t = 0 ∨ 2 < t) :
    a.totalWeight t = 0 := by
  have hr : t ∉ a.gens := fun e => by
    have := Finset.mem_Icc.1 (Finset.mem_inter.1 (a.gens_subset e)).2
    omega
  simp [PureElement.totalWeight, a.support t ht, hr]

theorem totalWeight_support₂ (a b : PureElement 2 2 {1, 2}) (t : ℕ) (ht : t = 0 ∨ 2 < t) :
    a.totalWeight t + b.totalWeight t = 0 := by
  rw [totalWeight_support a t ht, totalWeight_support b t ht]

theorem op_single {m k i : ℕ} {S : Finset ℕ} {X Y : CrossingState m k i} {a : PureElement m k S}
    (h : a.left = X.upper ∧ a.right = Y.upper) :
    (positiveCrossing m k S i).op X [a] Y = crossingOne i X a Y :=
  if_pos ⟨h.1, h.2⟩

theorem op_double {m k i : ℕ} {S : Finset ℕ} {X Y : CrossingState m k i}
    {a b : PureElement m k S}
    (h : a.left = X.upper ∧ b.left = a.right ∧ b.right = Y.upper) :
    (positiveCrossing m k S i).op X [a, b] Y = crossingTwo i X a b Y :=
  if_pos ⟨h.1, h.2.1, h.2.2⟩

/-- The weights move to the other position and change by the corners: `δ²(E, U_2) = U_1 E +
R_2 R_1 W`, `δ²(W, U_1) ∋ L_1 L_2 E`, `δ²(E, L_2) = N`, `δ²(N, U_1) ∋ U_2 N` and
`δ²(N, R_2) ∋ U_1 E`. -/
theorem op_moves :
    (positiveCrossing 2 2 {1, 2} 1).op east₂ [top₂ t02 t02 0 2 ∅] east₂ =
        basisElem (bottom₂ t01 t01 2 0 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op east₂ [top₂ t02 t02 0 2 ∅] west₂ =
        basisElem (bottom₂ t01 t12 1 1 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op west₂ [top₂ t02 t02 2 0 ∅] east₂ =
        basisElem (bottom₂ t12 t01 1 1 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op east₂ [top₂ t02 t01 0 1 ∅] north₀₁ =
        basisElem (bottom₂ t01 t01 0 0 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op north₀₁ [top₂ t01 t01 2 0 ∅] north₀₁ =
        basisElem (bottom₂ t01 t01 0 2 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op north₀₁ [top₂ t01 t02 0 1 ∅] east₂ =
        basisElem (bottom₂ t01 t01 2 0 ∅) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide

/-- South stays south exactly when the two positions are equally heavy. -/
theorem op_south_south :
    (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 2 2 ∅] south₂ =
        basisElem (bottom₂ t02 t02 2 2 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 2 0 ∅] south₂ = 0 ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 0 2 ∅] south₂ = 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, ↓reduceIte]
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, south₂, CrossingState.corner, top₂, elem2, at12, ↓reduceIte]

/-- Inputs between east and west that are too light on their own side give zero. -/
theorem op_moves_zero :
    (positiveCrossing 2 2 {1, 2} 1).op east₂ [top₂ t02 t02 2 0 ∅] east₂ = 0 ∧
      (positiveCrossing 2 2 {1, 2} 1).op east₂ [top₂ t02 t02 2 0 ∅] west₂ = 0 ∧
      (positiveCrossing 2 2 {1, 2} 1).op west₂ [top₂ t02 t02 0 2 ∅] west₂ = 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, west₂, east₂, CrossingState.corner, top₂,
      elem2, at12, ↓reduceIte]

/-- The exterior generators of the list of the source: `δ²(S, C_1) = L_2 E`, `δ²(S, C_1 C_2) =
C_2 R_1 W + C_1 L_2 E`, `δ²(S, C_1 U_2) = R_1 U_2 W`, `δ²(S, R_1 C_2) = R_1 N`,
`δ²(S, L_2 C_1) = L_2 N` and `δ²(W, C_1) = C_2 W`. -/
theorem op_exterior :
    (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 0 0 {1}] east₂ =
        basisElem (bottom₂ t02 t01 0 1 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 0 0 {1, 2}] west₂ =
        basisElem (bottom₂ t02 t12 1 0 {2}) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 0 0 {1, 2}] east₂ =
        basisElem (bottom₂ t02 t01 0 1 {1}) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 0 2 {1}] west₂ =
        basisElem (bottom₂ t02 t12 1 2 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t12 1 0 {2}] north₁₂ =
        basisElem (bottom₂ t02 t12 1 0 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t01 0 1 {1}] north₀₁ =
        basisElem (bottom₂ t02 t01 0 1 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op west₂ [top₂ t02 t02 0 0 {1}] west₂ =
        basisElem (bottom₂ t12 t12 0 0 {2}) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
    decide

/-- `δ³(S, U_1, U_2²) = L_2 U_1² E + R_1 U_1 U_2 W`, `δ³(S, U_2, U_1) = R_1 U_2 W` and
`δ³(S, U_2, R_1 U_1) = R_1 U_2 N`. -/
theorem op_pairs :
    (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 2 0 ∅, top₂ t02 t02 0 4 ∅] east₂ =
        basisElem (bottom₂ t02 t01 4 1 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 2 0 ∅, top₂ t02 t02 0 4 ∅] west₂ =
        basisElem (bottom₂ t02 t12 3 2 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 0 2 ∅, top₂ t02 t02 2 0 ∅] west₂ =
        basisElem (bottom₂ t02 t12 1 2 ∅) ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 0 2 ∅, top₂ t02 t12 3 0 ∅] north₁₂ =
        basisElem (bottom₂ t02 t12 1 2 ∅) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (op_double ⟨rfl, rfl, rfl⟩).trans ?_
    simp +decide only [crossingTwo, south₂, west₂, east₂, north₁₂, CrossingState.corner, top₂,
      elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support₂ _ _) ?_
    decide
  · refine (op_double ⟨rfl, rfl, rfl⟩).trans ?_
    simp +decide only [crossingTwo, south₂, west₂, east₂, north₁₂, CrossingState.corner, top₂,
      elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support₂ _ _) ?_
    decide
  · refine (op_double ⟨rfl, rfl, rfl⟩).trans ?_
    simp +decide only [crossingTwo, south₂, west₂, east₂, north₁₂, CrossingState.corner, top₂,
      elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support₂ _ _) ?_
    decide
  · refine (op_double ⟨rfl, rfl, rfl⟩).trans ?_
    simp +decide only [crossingTwo, south₂, west₂, east₂, north₁₂, CrossingState.corner, top₂,
      elem2, at12, ↓reduceIte, add_zero, zero_add]
    refine output₂_eq _ _ _ _ _ _ (totalWeight_support₂ _ _) ?_
    decide

/-- Two inputs give zero when the heavier position does not change, when the tie goes the other
way, when they share an exterior generator and from a corner other than south. -/
theorem op_pairs_zero :
    (positiveCrossing 2 2 {1, 2} 1).op south₂ [top₂ t02 t02 2 0 ∅, top₂ t02 t02 2 0 ∅] east₂ = 0 ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂
        [top₂ t02 t02 0 2 ∅, top₂ t02 t02 2 0 ∅] east₂ = 0 ∧
      (positiveCrossing 2 2 {1, 2} 1).op south₂
        [top₂ t02 t02 2 0 {1}, top₂ t02 t02 0 4 {1}] east₂ = 0 ∧
      (positiveCrossing 2 2 {1, 2} 1).op west₂
        [top₂ t02 t02 2 0 ∅, top₂ t02 t02 0 4 ∅] east₂ = 0 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine (op_double ⟨rfl, rfl, rfl⟩).trans ?_
    simp +decide only [crossingTwo, south₂, west₂, east₂, CrossingState.corner, top₂, elem2, at12,
      ↓reduceIte]

/-! ### A strand beside the crossing -/

/-- A pure element of `B(3, 2, S)` of weight `a` at the third point. -/
def far {S : Finset ℕ} (x y : IdemState 3 2) (a : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed 3 S x.1 y.1 (fun t => if t = 3 then a else 0) J) :
    PureElement 3 2 S :=
  ⟨x, y, _, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem far_support (a : ℕ) : ∀ t, t = 0 ∨ 3 < t → (if t = 3 then a else 0) = 0 := fun t h => by
  split_ifs <;> omega

/-- `δ²(W, R_3) = R_3 W`, and `C_3` passes through north. -/
theorem op_far :
    (∃ (X Y : CrossingState 3 2 1) (a : PureElement 3 2 {3})
        (r : PureElement 3 2 (({3} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))),
      X.corner = .west ∧ Y.corner = .west ∧ a.weight 3 = 1 ∧ r.weight 3 = 1 ∧ r.gens = ∅ ∧
        (positiveCrossing 3 2 {3} 1).op X [a] Y = basisElem r) ∧
      ∃ (X : CrossingState 3 2 1) (a : PureElement 3 2 {3})
        (r : PureElement 3 2 (({3} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))),
      X.corner = .north ∧ a.gens = {3} ∧ r.gens = {3} ∧
        (positiveCrossing 3 2 {3} 1).op X [a] X = basisElem r := by
  classical
  let x02 : IdemState 3 2 := ⟨{0, 2}, by decide⟩
  let x03 : IdemState 3 2 := ⟨{0, 3}, by decide⟩
  let x12 : IdemState 3 2 := ⟨{1, 2}, by decide⟩
  let x13 : IdemState 3 2 := ⟨{1, 3}, by decide⟩
  let X : CrossingState 3 2 1 := ⟨(.west, x02), by decide, by simp +decide [Corner.Fits, x02]⟩
  let Y : CrossingState 3 2 1 := ⟨(.west, x03), by decide, by simp +decide [Corner.Fits, x03]⟩
  let N : CrossingState 3 2 1 := ⟨(.north, x12), by decide, by simp +decide [Corner.Fits, x12]⟩
  refine ⟨⟨X, Y, far x02 x03 1 ∅ (isAllowed_of_bounded _ _ _ _ (far_support 1) (by decide)
      (by decide) (by decide)), far x12 x13 1 ∅ (isAllowed_of_bounded _ _ _ _ (far_support 1)
      (by decide) (by decide) (by decide)), rfl, rfl, rfl, rfl, rfl, ?_⟩,
    ⟨N, far x12 x12 0 {3} (isAllowed_of_bounded _ _ _ _ (far_support 0) (by decide)
      (by decide) (by decide)), far x12 x12 0 {3} (isAllowed_of_bounded _ _ _ _ (far_support 0)
      (by decide) (by decide) (by decide)), rfl, rfl, rfl, ?_⟩⟩ <;>
  · refine (op_single ⟨rfl, rfl⟩).trans ?_
    simp +decide only [crossingOne, crossingMoves, X, Y, N, CrossingState.corner, far, ↓reduceIte]
    refine SliceAlgebraSanity.pureOf_eq _ (Subtype.ext (by decide)) (Subtype.ext (by decide))
      (by decide) fun t => ?_
    rcases t with _ | _ | _ | _ | n <;>
      simp +decide [Corner.grading, CrossingState.corner, PureElement.totalWeight,
        Equiv.swap_apply_def]

/-! ### The negative crossing with inputs -/

/-- `δ²(E, R_1) = R_2 R_1 N` and `δ³(W, R_1, R_2) = R_2 S` for the negative crossing. -/
theorem negative_inputs :
    (negativeCrossing 2 2 {1, 2} 1).op east₂ [top₂ t02 t12 1 0 ∅] north₁₂ =
        basisElem (bottom₂ t01 t12 1 1 ∅) ∧
      (negativeCrossing 2 1 {1, 2} 1).op genW [r1', r2'] genS₂ = basisElem r2b := by
  classical
  constructor
  · show opposite ((positiveCrossing 2 2 {1, 2} 1).op north₁₂
      [(top₂ t02 t12 1 0 ∅).opposite] east₂) = _
    have e : (positiveCrossing 2 2 {1, 2} 1).op north₁₂ [top₂ t12 t02 1 0 ∅] east₂ =
        basisElem (bottom₂ t12 t01 1 1 ∅) := by
      refine (op_single ⟨rfl, rfl⟩).trans ?_
      simp +decide only [crossingOne, crossingMoves, south₂, west₂, east₂, north₀₁, north₁₂,
      CrossingState.corner, top₂, elem2, at12, ↓reduceIte, add_zero, zero_add]
      refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
      decide
    exact (congrArg opposite e).trans ((extend_basisElem _ _).trans rfl)
  · show opposite ((positiveCrossing 2 1 {1, 2} 1).op genS₂ [r2'.opposite, r1'.opposite] genW) = _
    let l2b : PureElement 2 1 below := elem t2 t1 0 1 ∅
      (isAllowed_of_bounded _ _ _ _ (at12_support 0 1) (by decide) (by decide) (by decide))
    have e : (positiveCrossing 2 1 {1, 2} 1).op genS₂ [r2'.opposite, r1'.opposite] genW =
        basisElem l2b := by
      refine (op_double ⟨rfl, rfl, rfl⟩).trans ?_
      simp only [crossingTwo]
      rw [if_pos (by simp +decide)]
      refine output_eq _ _ _ _ _ l2b (by decide) (by decide) (by decide)
        (weights_eq ?_ ?_ ?_ ?_) <;>
        intros <;> simp +decide [genW, genS₂, CrossingState.corner, Corner.grading,
          PureElement.totalWeight, PureElement.opposite, l2b, r1', r2', elem, at12,
          Equiv.swap_apply_def]
    exact (congrArg opposite e).trans ((extend_basisElem _ _).trans rfl)

/-- The negative crossing reads two inputs that move along. -/
theorem exists_negative_two :
    ∃ (X Y : CrossingState 2 1 1) (a b : PureElement 2 1 {1, 2}),
      a.left = X.upper ∧ b.left = a.right ∧ b.right = Y.upper ∧ b.left ≠ b.right ∧
        (negativeCrossing 2 1 {1, 2} 1).op X [a, b] Y ≠ 0 :=
  ⟨genW, genS₂, r1', r2', rfl, rfl, rfl, by decide,
    negative_inputs.2 ▸ SliceAlgebraSanity.basisElem_ne_zero _⟩

/-- The three rules of the negative crossing, read with the algebras of the positive one, and
no operation with more inputs. -/
theorem negative_rules :
    ∀ (m k : ℕ) (S : Finset ℕ) (i : ℕ) (X Y : CrossingState m k i) (a b : PureElement m k S),
      (negativeCrossing m k S i).op Y [] X = opposite ((positiveCrossing m k S i).op X [] Y) ∧
        (negativeCrossing m k S i).op Y [a.opposite] X =
          opposite ((positiveCrossing m k S i).op X [a] Y) ∧
        (negativeCrossing m k S i).op Y [b.opposite, a.opposite] X =
          opposite ((positiveCrossing m k S i).op X [a, b] Y) ∧
        ∀ as : List (PureElement m k S), 2 < as.length →
          (negativeCrossing m k S i).op Y as X = 0 := fun _ _ _ _ X Y a b =>
  ⟨negativeCrossing_op_turn X Y [], negativeCrossing_op_turn X Y [a],
    negativeCrossing_op_turn X Y [a, b], fun as h => (congrArg opposite
      (CrossingLocal.op_long X Y (as.reverse.map PureElement.opposite) (by simp; omega))).trans
      (map_zero _)⟩

/-- The printed action without input, for any slice and position: south goes to west by `R_i`
and to east by `L_{i+1}`, read in the outgoing algebra. -/
theorem negative_south :
    ∀ (m k : ℕ) (S : Finset ℕ) (i : ℕ) (X Y : CrossingState m k i),
      X.corner = .south → Y.upper = X.upper →
      (Y.corner = .west → (negativeCrossing m k S i).op X [] Y =
        idempotent X.lower * rightShift i * idempotent Y.lower) ∧
      (Y.corner = .east → (negativeCrossing m k S i).op X [] Y =
        idempotent X.lower * leftShift (i + 1) * idempotent Y.lower) :=
  fun _ _ _ _ _ _ hX h => ⟨fun hY => negativeCrossing_south_west hX hY h,
    fun hY => negativeCrossing_south_east hX hY h⟩

/-- The printed action with two inputs, `R_i U_i^n` and `R_{i+1}`, for any slice and position:
west goes to south by `R_{i+1} U_{i+1}^n`. -/
theorem negative_west_south :
    ∀ (m k : ℕ) (S : Finset ℕ) (i n : ℕ) (X Y : CrossingState m k i) (a b : PureElement m k S),
      X.corner = .west → Y.corner = .south →
      a.left = X.upper → b.left = a.right → b.right = Y.upper → a.gens = ∅ → b.gens = ∅ →
      a.weight = Pi.single i (2 * n + 1) → b.weight = Pi.single (i + 1) 1 →
      (negativeCrossing m k S i).op X [a, b] Y =
        pureOf X.lower Y.lower (Pi.single (i + 1) (2 * n + 1)) ∅ :=
  fun _ _ _ _ n _ _ a b hX hY hl hab hr hga hgb hwa hwb =>
    negativeCrossing_west_south hX hY n a b hl hab hr hga hgb hwa hwb

/-- The idempotents are on the sides they have for the positive crossing: west reads an outer
interval in the incoming algebra and puts out the middle one. -/
theorem negative_idempotents :
    ∀ g : CrossingState 2 1 1, g.corner = .west →
      (negativeCrossing 2 1 {1, 2} 1).left g = ⟨{1}, by decide⟩ ∧
        (negativeCrossing 2 1 {1, 2} 1).right g = ⟨{0}, by decide⟩ := by
  rintro ⟨⟨q, y⟩, hb, hf⟩ (rfl : q = Corner.west)
  have hy : ∀ z : IdemState 2 1, 1 ∉ z.1 ∧ 1 - 1 ∈ z.1 → z = t0 := by decide
  obtain rfl := hy y hf
  exact ⟨Subtype.ext rfl, rfl⟩

/-- South goes to west without input, by an element from the state below south to the state below
west: the idempotents could not be those above, which are equal. -/
theorem exists_negative_south :
    ∃ (X Y : CrossingState 2 1 1) (b : PureElement 2 1 (({1, 2} : Finset ℕ).image
        (Equiv.swap 1 (1 + 1)))),
      X.corner = .south ∧ Y.corner = .west ∧
        coeff ((negativeCrossing 2 1 {1, 2} 1).op X [] Y) b ≠ 0 ∧
        b.left = X.lower ∧ b.right = Y.lower ∧ b.left ≠ b.right :=
  ⟨genS₀, genW, r1b, rfl, rfl, by
    rw [negative_values.1]
    exact (Finsupp.single_eq_same (a := r1b) (b := (1 : SliceField))).trans_ne one_ne_zero,
    Subtype.ext (by decide), Subtype.ext (by decide), by decide⟩

/-- Turning the negative crossing round gives the positive one back. -/
theorem negative_turned_back :
    ∀ (m k : ℕ) (S : Finset ℕ) (i : ℕ) (X Y : CrossingState m k i)
      (as : List (PureElement m k S)),
      opposite ((negativeCrossing m k S i).op Y (as.reverse.map PureElement.opposite) X) =
          (positiveCrossing m k S i).op X as Y ∧
        (negativeCrossing m k S i).maslov X = -(positiveCrossing m k S i).maslov X ∧
        (negativeCrossing m k S i).alexander X = -(positiveCrossing m k S i).alexander X :=
  fun _ _ _ _ X Y as =>
    ⟨by rw [negativeCrossing_op_turn]; exact opposite_opposite _, rfl, rfl⟩

/-- The one-manifold of the crossing of the strands `1`, `2` among three, oriented by its
upward points. -/
theorem crossingArcs_values :
    crossingArcs 1 (Sum.inl 1) = Sum.inr 2 ∧ crossingArcs 1 (Sum.inr 1) = Sum.inl 2 ∧
      crossingArcs 1 (Sum.inl 3) = Sum.inr 3 ∧
      DAOperations.IsOrientedMatching 2 {2} 2 {1} (crossingArcs 1) ∧
      ¬ DAOperations.IsOrientedMatching 2 {1} 2 {1} (crossingArcs 1) := by
  refine ⟨by decide, by decide, by decide, ?_, fun h => ?_⟩
  · intro p hp
    rcases p with t | t <;> simp [DAOperations.boundaryPoints] at hp <;>
      (obtain rfl | rfl : t = 1 ∨ t = 2 := by omega) <;>
      simp +decide [DAOperations.boundaryPoints, DAOperations.IsUpward, crossingArcs]
  · have := (h (Sum.inl 1) (by simp [DAOperations.boundaryPoints])).2.2.2
    simp +decide [DAOperations.IsUpward, crossingArcs] at this

/-- `δ²(W, U_1)` is `U_2 ⊗ W + L_1 L_2 ⊗ E`: its coefficient at `W`. -/
theorem op_west_heavy :
    (positiveCrossing 2 2 {1, 2} 1).op west₂ [top₂ t02 t02 2 0 ∅] west₂ =
      basisElem (bottom₂ t12 t12 0 2 ∅) := by
  classical
  refine (op_single ⟨rfl, rfl⟩).trans ?_
  simp +decide only [crossingOne, crossingMoves, west₂, CrossingState.corner, top₂, elem2, at12,
    ↓reduceIte]
  refine output₂_eq _ _ _ _ _ _ (totalWeight_support _) ?_
  decide

/-! ### Laws -/

/-- Both bimodules are type DA bimodules, adapted to the one-manifold of the crossing. -/
theorem crossing_laws : ∀ (m k : ℕ) (S : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
    (positiveCrossing m k S i).IsDABimodule ∧
      (positiveCrossing m k S i).IsAdapted (crossingArcs i) ∧
      (negativeCrossing m k S i).IsDABimodule ∧
      (negativeCrossing m k S i).IsAdapted (crossingArcs i) :=
  fun _ _ _ _ hi him => ⟨positiveCrossing_isDABimodule, positiveCrossing_isAdapted hi him,
    negativeCrossing_isDABimodule, negativeCrossing_isAdapted hi him⟩

/-- The vector of `ℚ^m` of a corner. -/
def gradingVector (i : ℕ) (q : Corner) (t : ℕ) : ℚ :=
  if t = i then (q.grading.1 : ℚ) / 4 else if t = i + 1 then (q.grading.2 : ℚ) / 4 else 0

/-- The four vectors of a crossing of the first two of three strands. -/
theorem gradingVector_values :
    [1, 2, 3].map (gradingVector 1 .north) = [1 / 4, 1 / 4, 0] ∧
      [1, 2, 3].map (gradingVector 1 .west) = [1 / 4, -1 / 4, 0] ∧
      [1, 2, 3].map (gradingVector 1 .east) = [-1 / 4, 1 / 4, 0] ∧
      [1, 2, 3].map (gradingVector 1 .south) = [-1 / 4, -1 / 4, 0] := by
  simp +decide [gradingVector, Corner.grading]

/-- The vector of a corner and the exchanged weights of the inputs add up to the weight of the
output and the vector of the other corner. -/
theorem weight_grading {m k i : ℕ} {S : Finset ℕ} {X Y : CrossingState m k i}
    {as : List (PureElement m k S)} {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((positiveCrossing m k S i).op X as Y) b ≠ 0) (t : ℕ) :
    gradingVector i X.corner t +
        (DAOperations.inputWeight as (Equiv.swap i (i + 1) t) : ℚ) / 2 =
      (b.totalWeight t : ℚ) / 2 + gradingVector i Y.corner t := by
  classical
  obtain ⟨-, -, -, hw, -⟩ := positiveCrossing_coeff_cases h
  have e : (b.totalWeight t : ℚ) =
      (DAOperations.inputWeight as (Equiv.swap i (i + 1) t) : ℚ) +
        (crossingShift i X.corner Y.corner t : ℚ) := by exact_mod_cast hw t
  rw [e]
  simp only [gradingVector, crossingShift]
  by_cases h1 : t = i
  · cases X.corner <;> cases Y.corner <;> simp [h1, Corner.grading] <;> ring
  · by_cases h2 : t = i + 1
    · cases X.corner <;> cases Y.corner <;> simp [h1, h2, Corner.grading] <;> ring
    · simp [h1, h2]

end CrossingSanity

end BorderedKnot

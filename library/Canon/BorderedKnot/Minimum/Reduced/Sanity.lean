/-
Tests of the bimodule of a minimum on its partial Kauffman states.
-/
import Canon.BorderedKnot.Minimum.Reduced
import Canon.BorderedKnot.Minimum.Sanity
import Canon.Lemmas.FurtherTheory.BorderedKnot.MinimumInclusion
import Canon.Lemmas.FurtherTheory.BorderedKnot.MinimumSamples
import Canon.Lemmas.FurtherNotions.Agreement.ReducedMinimum

/-!
# Tests of the bimodule of a minimum on its partial Kauffman states

* The generators are the partial Kauffman states, with both gradings zero; there are none outside
  the slice.
* They are among the generators of the iterated product, with the same gradings: the two crossings
  of a step contribute opposite amounts.
* At `c = 1` it is the minimum of the operation graph.
* It is a type DA bimodule adapted to the arcs of the minimum, and homotopy equivalent to the
  iterated product, which at `c = 2` has more generators.  One step of the recursion is a homotopy
  equivalence too.
* At `c = 2` it passes the unit on, and reads the two moves that carry an occupied interval across
  the minimum, an operation that exists only along a zigzag through a cancelled pair.
* The pairs that are cancelled, in their direction, are disjoint and joined by unit arrows, and
  finitely many zigzags run through them.
* What remains after the cancellation is in bijection with the preferred states, and the gradings,
  operations and idempotents are its.
* Operations at every place: none without input, inputs to the right of the cup, the shifts across
  it, and, on the leftmost interval, turns and exterior generators at either leg.
-/

namespace BorderedKnot

namespace ReducedMinimumSanity

open SliceAlgebra SliceAlgebraSanity DAOperations FurtherTheory MinimumSanity

/-! ### Generators -/

/-- No generators outside the slice. -/
theorem gen_isEmpty (S : Finset ℕ) :
    IsEmpty (reducedMinimum 2 1 0 S).Gen ∧ IsEmpty (reducedMinimum 2 1 2 S).Gen :=
  ⟨⟨fun z => absurd z.2.1.1 (by omega)⟩, ⟨fun z => absurd z.2.1.2 (by omega)⟩⟩

/-- By the states above them, the generators are the preferred states, one for each. -/
theorem generators (m k c : ℕ) (S : Finset ℕ) :
    Function.Injective (reducedMinimum m k c S).right ∧
      ∀ z, (∃ g, (reducedMinimum m k c S).right g = z) ↔ IsPreferred m c z.1 :=
  ⟨fun _ _ h => Subtype.ext h, fun _ => ⟨fun ⟨g, h⟩ => h ▸ g.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩⟩

/-- The model at `2` has the preferred states as generators, below them the states they determine
and above them themselves, and zero gradings. -/
theorem gen_two :
    ∃ g : (reducedMinimum 4 2 2 {1, 3}).Gen,
      (reducedMinimum 4 2 2 {1, 3}).right g = z14 ∧
        ((reducedMinimum 4 2 2 {1, 3}).left g).1 = {2} ∧
        (reducedMinimum 4 2 2 {1, 3}).maslov g = 0 ∧
        (reducedMinimum 4 2 2 {1, 3}).alexander g = 0 :=
  ⟨⟨z14, by simp +decide [IsPreferred]⟩, rfl, belowMinimum_values.2.2.1, rfl, rfl⟩

/-- For the leftmost minimum the model is the minimum. -/
theorem reducedMinimum_first (m k : ℕ) (S : Finset ℕ) :
    reducedMinimum m k 1 S = minimum m k 1 S := by
  simp only [reducedMinimum, minimum, minimumOver, reducedMinimumOver, reducedMinimumOp]

/-- Beyond `c = 1`, the generators left after the cancellation are, by their states above, in
bijection with the preferred states at `c`; when one end is upward their gradings, their states
below and their operations are those of the model at `c`. -/
theorem remaining_generators {m k i : ℕ} {S : Finset ℕ} (hm : i + 3 ≤ m)
    (hone : i + 2 ∈ S ↔ i + 3 ∉ S) :
    let M := reducedMinimumOver m k (minimumPoints (i + 2) S) (i + 1)
      ((S.image (Equiv.swap (i + 1) (i + 2))).image (Equiv.swap (i + 2) (i + 2 + 1)))
    let X := ((M.box (positiveCrossing m k (S.image (Equiv.swap (i + 1) (i + 2))) (i + 2))).box
      (positiveCrossing m k S (i + 1))).cancel (minimumPair (i := i + 1) (S := S) M)
    ∃ e : X.Gen ≃ (reducedMinimum m k (i + 2) S).Gen,
      (∀ g, (reducedMinimum m k (i + 2) S).right (e g) = X.right g) ∧
      (∀ g, (reducedMinimum m k (i + 2) S).left (e g) = X.left g) ∧
      (∀ g, (reducedMinimum m k (i + 2) S).maslov (e g) = X.maslov g ∧
        (reducedMinimum m k (i + 2) S).alexander (e g) = X.alexander g) ∧
      ∀ g as h, (reducedMinimum m k (i + 2) S).op (e g) as (e h) = X.op g as h := by
  classical
  intro M X
  have hp : 1 ≤ i + 1 := by omega
  have key := MinimumStack.minimum_succ (m := m) (k := k) (S := S)
    (S₂ := minimumPoints (i + 2) S) (i + 1) hp
  rw [show i + 1 + 1 = i + 2 by omega] at key
  suffices main : ∀ N : DAOperations (m - 2) (k - 1) (minimumPoints (i + 2) S) m k S,
      N = MinimumStack.nextMinimum M → ∃ e : X.Gen ≃ N.Gen, (∀ g, N.right (e g) = X.right g) ∧
        (∀ g, N.left (e g) = X.left g) ∧
        (∀ g, N.maslov (e g) = X.maslov g ∧ N.alexander (e g) = X.alexander g) ∧
        ∀ g as h, N.op (e g) as (e h) = X.op g as h from main _ key
  rintro _ rfl
  exact ⟨Equiv.ofBijective _ (MinimumStack.nextGen_bijective (S₂ := minimumPoints (i + 2) S) hp hm),
    fun g => rfl,
    fun g => (MinimumStack.left_unpaired hp hm
      ((MinimumStack.isUnpaired_iff hp hm g.1).1 g.2)).symm,
    fun g => ⟨(MinimumStack.unpaired_gradings hone
      ((MinimumStack.isUnpaired_iff hp hm g.1).1 g.2)).1.symm,
      (MinimumStack.unpaired_gradings hone ((MinimumStack.isUnpaired_iff hp hm g.1).1 g.2)).2.symm⟩,
    fun g as h => MinimumStack.nextMinimum_op hp hm g h as⟩

/-! ### The iterated product -/

/-- The generators are among those of the iterated product, with the same states on either side and
the same gradings. -/
theorem generators_in_product {m k c : ℕ} {S : Finset ℕ} (hc : 1 ≤ c) (hm : c + 1 ≤ m)
    (hone : c ∈ S ↔ c + 1 ∉ S) :
    ∃ i : (reducedMinimum m k c S).Gen → (minimum m k c S).Gen, Function.Injective i ∧ ∀ g,
      (minimum m k c S).left (i g) = (reducedMinimum m k c S).left g ∧
      (minimum m k c S).right (i g) = (reducedMinimum m k c S).right g ∧
      (minimum m k c S).maslov (i g) = (reducedMinimum m k c S).maslov g ∧
      (minimum m k c S).alexander (i g) = (reducedMinimum m k c S).alexander g :=
  exists_inclusion_minimumOver c hc hm S hone

/-- In the product for a minimum at `2`, the generator that remains over `{3}` has the Maslov degrees
`1` and `-1` and the Alexander degrees `1 / 2` and `-1 / 2` at the two crossings.  A generator of a
cancelled pair has Maslov degree `-1`. -/
theorem gradings_two :
    let S : Finset ℕ := {3}
    let M := reducedMinimum 3 1 1
      ((S.image (Equiv.swap 1 (1 + 1))).image (Equiv.swap (1 + 1) (1 + 1 + 1)))
    let P := positiveCrossing 3 1 (S.image (Equiv.swap 1 (1 + 1))) (1 + 1)
    let Q := positiveCrossing 3 1 S 1
    ∃ es ns : ((M.box P).box Q).Gen,
      (((M.box P).box Q).right es).1 = {3} ∧ DAOperations.IsUnpaired (minimumPair M) es ∧
        (P.maslov es.1.1.1.2 = 1 ∧ Q.maslov es.1.2 = -1) ∧
        (P.alexander es.1.1.1.2 = 1 / 2 ∧ Q.alexander es.1.2 = -1 / 2) ∧
        ¬ DAOperations.IsUnpaired (minimumPair M) ns ∧ ((M.box P).box Q).maslov ns = -1 := by
  intro S M P Q
  let x1 : IdemState 3 1 := ⟨{1}, by decide⟩
  let x2 : IdemState 3 1 := ⟨{2}, by decide⟩
  let x3 : IdemState 3 1 := ⟨{3}, by decide⟩
  let p2 : M.Gen := ⟨x2, by simp +decide [IsPreferred, x2]⟩
  let w : CrossingState 3 1 2 := ⟨(.west, x1), by decide, by simp +decide [Corner.Fits, x1]⟩
  let n : CrossingState 3 1 2 := ⟨(.north, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let e : CrossingState 3 1 2 := ⟨(.east, x3), by decide, by simp +decide [Corner.Fits, x3]⟩
  let ea : CrossingState 3 1 1 := ⟨(.east, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let sb : CrossingState 3 1 1 := ⟨(.south, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let sc : CrossingState 3 1 1 := ⟨(.south, x3), by decide, by simp +decide [Corner.Fits, x3]⟩
  let we : ((M.box P).box Q).Gen :=
    ⟨(⟨(p2, w), Subtype.ext (by decide)⟩, ea), Subtype.ext (by decide)⟩
  refine ⟨⟨(⟨(p2, e), Subtype.ext (by decide)⟩, sc), Subtype.ext (by decide)⟩,
    ⟨(⟨(p2, n), Subtype.ext (by decide)⟩, sb), Subtype.ext (by decide)⟩, rfl,
    fun q => ⟨fun h => ?_, fun h => ?_⟩, ⟨by decide, by decide⟩, ⟨?_, ?_⟩,
    fun h => (h we).2 ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩, by decide⟩
  · rcases h.1 with ⟨a, -⟩ | ⟨a, -⟩ <;> exact absurd (congrArg Prod.fst a) (by decide)
  · rcases h.1 with ⟨-, b⟩ | ⟨-, b⟩ <;> exact absurd (congrArg Prod.fst b) (by decide)
  · change Corner.alexander _ _ _ = _
    simp +decide [Corner.alexander, Corner.grading, S, e, CrossingState.corner]
    norm_num
  · change Corner.alexander _ _ _ = _
    simp +decide [Corner.alexander, Corner.grading, S, sc, CrossingState.corner]
    norm_num

/-- It is a type DA bimodule adapted to the arcs of the minimum. -/
theorem laws_hold {m k c : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c)
    (hm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S) :
    (reducedMinimum m k c S).IsDABimodule ∧ (reducedMinimum m k c S).IsAdapted (minimumArcs c) :=
  ⟨minimum_isDABimodule (fun _ _ _ _ => positiveCrossing_isDABimodule) hc hm hS hone,
    minimum_isAdapted (fun _ _ _ _ => positiveCrossing_isDABimodule) hc hm hS hone⟩

/-- It is homotopy equivalent to the iterated product. -/
theorem equivalent_product {m k c : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c)
    (hm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S) :
    DAHomotopyEquivalent (reducedMinimum m k c S) (minimum m k c S) :=
  minimum_homotopyEquivalent c hc hm S hS hone

/-- So it is for every minimum: over any upward points `T`, and with either end upward. -/
theorem equivalent_product_of_ends {m k c : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 m)
    (hc : 1 ≤ c) (hm : c ≤ m + 1) (leftUp : Bool) :
    minimumPoints c (maximumPoints c leftUp T) = T ∧
      DAHomotopyEquivalent (reducedMinimum (m + 2) (k + 1) c (maximumPoints c leftUp T))
        (minimum (m + 2) (k + 1) c (maximumPoints c leftUp T)) :=
  ⟨minimumPoints_maximumPoints c leftUp T,
    FurtherNotions.reducedMinimum_homotopyEquivalent k hc hm hT leftUp⟩

/-- One step of the recursion: the model at `p + 1` is homotopy equivalent to the model at `p` below
the crossings at `p + 1` and at `p`. -/
theorem equivalent_step {m k p : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p)
    (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    DAHomotopyEquivalent (reducedMinimum m k (p + 1) S)
      (((reducedMinimumOver m k (minimumPoints (p + 1) S) p
          ((S.image (Equiv.swap p (p + 1))).image (Equiv.swap (p + 1) (p + 1 + 1)))).box
        (positiveCrossing m k (S.image (Equiv.swap p (p + 1))) (p + 1))).box
          (positiveCrossing m k S p)) := by
  have h := equivalent_product (k := k) (innerPoints_subset hS hp hm) hp (by omega)
    (innerPoints_legs hone)
  dsimp only [reducedMinimum, minimum] at h
  rw [minimumPoints_innerPoints] at h
  refine (equivalent_product hS (by omega) hm hone).trans ?_
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
  have e : minimum m k (i + 1 + 1) S = MinimumStack.stack
      (minimumOver m k (minimumPoints (i + 1 + 1) S) (i + 1) (MinimumStack.innerPoints (i + 1) S)) := by
    simp only [minimum, minimumOver]
  rw [e]
  exact (h.stack hp hm).symm

/-! ### Operations at `c = 2` -/

/-- The state `{0, 1, 3}` above a minimum at `2`. -/
def x013 : IdemState 3 3 := ⟨{0, 1, 3}, by decide⟩

/-- The unit of the model at `2`. -/
theorem op_two_unit :
    ∃ x : (reducedMinimum 3 3 2 {2}).Gen, (reducedMinimum 3 3 2 {2}).right x = x013 ∧
      (reducedMinimum 3 3 2 {2}).op x [PureElement.idem x013] x =
        basisElem (PureElement.idem ((reducedMinimum 3 3 2 {2}).left x)) :=
  let x : (reducedMinimum 3 3 2 {2}).Gen := ⟨x013, by simp +decide [IsPreferred]⟩
  ⟨x, rfl, (laws_hold (m := 3) (k := 3) (c := 2) (S := {2}) (by decide) (by omega) le_rfl
    (by decide)).1.unit_self x⟩

/-- The unit of the model at `2` is not zero. -/
theorem exists_two_unit :
    ∃ (x : (reducedMinimum 3 3 2 {2}).Gen) (u : PureElement 3 3 {2}),
      (reducedMinimum 3 3 2 {2}).op x [u] x ≠ 0 := by
  obtain ⟨x, -, h⟩ := op_two_unit
  exact ⟨x, _, h ▸ basisElem_ne_zero _⟩

/-- The state `{1}` of three points. -/
def w1 : IdemState 3 1 := ⟨{1}, by decide⟩

/-- The state `{2}` of three points. -/
def w2 : IdemState 3 1 := ⟨{2}, by decide⟩

/-- The state `{3}` of three points. -/
def w3 : IdemState 3 1 := ⟨{3}, by decide⟩

/-- `L_3` from `{3}` to `{2}`. -/
def move₃ : PureElement 3 1 {3} :=
  have h := isAllowed_of_bounded (S := ({3} : Finset ℕ)) w3 w2 (fun t => if t = 3 then 1 else 0) ∅
    (fun t ht => if_neg (by omega)) (by decide) (by decide) (by decide)
  ⟨w3, w2, _, ∅, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `L_2` from `{2}` to `{1}`. -/
def move₂ : PureElement 3 1 {3} :=
  have h := isAllowed_of_bounded (S := ({3} : Finset ℕ)) w2 w1 (fun t => if t = 2 then 1 else 0) ∅
    (fun t ht => if_neg (by omega)) (by decide) (by decide) (by decide)
  ⟨w2, w1, _, ∅, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- As at `c = 1`, the model at `2` carries the occupied neighbour across the minimum on the moves
at `3` and at `2`, with the unit below.  The product of the minimum at `1` with the two crossings
has no such arrow between the remaining generators: it runs through a cancelled pair. -/
theorem op_two_swap :
    ∃ (x y : (reducedMinimum 3 1 2 {3}).Gen) (a b : PureElement 3 1 {3}),
      ((reducedMinimum 3 1 2 {3}).right x).1 = {3} ∧
        ((reducedMinimum 3 1 2 {3}).right y).1 = {1} ∧
        a.gens = ∅ ∧ b.gens = ∅ ∧ a.weight 1 = 0 ∧ a.weight 2 = 0 ∧ a.weight 3 = 1 ∧
        b.weight 2 = 1 ∧
        coeff ((reducedMinimum 3 1 2 {3}).op x [a, b] y)
          (PureElement.idem ((reducedMinimum 3 1 2 {3}).left x)) = 1 :=
  ⟨⟨w3, by simp +decide [IsPreferred]⟩, ⟨w1, by simp +decide [IsPreferred]⟩, move₃, move₂,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (minimum_laws (m := 3) (k := 1) (fun _ _ _ _ => positiveCrossing_isDABimodule) 2 (by omega)
      le_rfl {3} (by decide) (by decide)).2.2 _ _ (by decide) (by decide) (by decide) move₃ move₂
        ⟨fun _ => rfl, rfl⟩ ⟨fun _ => rfl, rfl⟩ rfl (by decide) rfl rfl⟩

/-- In the product for a minimum at `2` over one occupied interval, west over east is cancelled
against north over south and west over west against south over south, in this direction; the
generators over the preferred states `{1}` and `{3}` stay. -/
theorem minimumPair_values :
    let S : Finset ℕ := {3}
    let M := reducedMinimum 3 1 1
      ((S.image (Equiv.swap 1 (1 + 1))).image (Equiv.swap (1 + 1) (1 + 1 + 1)))
    ∃ we ns ww ss wn es :
        ((M.box (positiveCrossing 3 1 (S.image (Equiv.swap 1 (1 + 1))) (1 + 1))).box
          (positiveCrossing 3 1 S 1)).Gen,
      we.1.2.corner = .east ∧ minimumPair M we ns ∧ ¬ minimumPair M ns we ∧
        ww.1.2.corner = .west ∧ minimumPair M ww ss ∧ ¬ minimumPair M ss ww ∧
        wn.1.2.upper.1 = {1} ∧ DAOperations.IsUnpaired (minimumPair M) wn ∧
        es.1.2.upper.1 = {3} ∧ DAOperations.IsUnpaired (minimumPair M) es := by
  intro S M
  let x0 : IdemState 3 1 := ⟨{0}, by decide⟩
  let x1 : IdemState 3 1 := ⟨{1}, by decide⟩
  let x2 : IdemState 3 1 := ⟨{2}, by decide⟩
  let x3 : IdemState 3 1 := ⟨{3}, by decide⟩
  let p0 : M.Gen := ⟨x0, by simp +decide [IsPreferred, x0]⟩
  let p2 : M.Gen := ⟨x2, by simp +decide [IsPreferred, x2]⟩
  let w : CrossingState 3 1 2 := ⟨(.west, x1), by decide, by simp +decide [Corner.Fits, x1]⟩
  let n : CrossingState 3 1 2 := ⟨(.north, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let s : CrossingState 3 1 2 := ⟨(.south, x0), by decide, by simp +decide [Corner.Fits, x0]⟩
  let e : CrossingState 3 1 2 := ⟨(.east, x3), by decide, by simp +decide [Corner.Fits, x3]⟩
  let wa : CrossingState 3 1 1 := ⟨(.west, x0), by decide, by simp +decide [Corner.Fits, x0]⟩
  let na : CrossingState 3 1 1 := ⟨(.north, x1), by decide, by simp +decide [Corner.Fits, x1]⟩
  let ea : CrossingState 3 1 1 := ⟨(.east, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let sa : CrossingState 3 1 1 := ⟨(.south, x0), by decide, by simp +decide [Corner.Fits, x0]⟩
  let sb : CrossingState 3 1 1 := ⟨(.south, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let sc : CrossingState 3 1 1 := ⟨(.south, x3), by decide, by simp +decide [Corner.Fits, x3]⟩
  have hl : belowMinimum p0.1 p0.2 = belowMinimum p2.1 p2.2 :=
    Subtype.ext ((Finset.card_eq_zero.1 (belowMinimum p0.1 p0.2).card).trans
      (Finset.card_eq_zero.1 (belowMinimum p2.1 p2.2).card).symm)
  refine ⟨⟨(⟨(p2, w), Subtype.ext (by decide)⟩, ea), Subtype.ext (by decide)⟩,
    ⟨(⟨(p2, n), Subtype.ext (by decide)⟩, sb), Subtype.ext (by decide)⟩,
    ⟨(⟨(p2, w), Subtype.ext (by decide)⟩, wa), Subtype.ext (by decide)⟩,
    ⟨(⟨(p0, s), Subtype.ext (by decide)⟩, sa), Subtype.ext (by decide)⟩,
    ⟨(⟨(p2, w), Subtype.ext (by decide)⟩, na), Subtype.ext (by decide)⟩,
    ⟨(⟨(p2, e), Subtype.ext (by decide)⟩, sc), Subtype.ext (by decide)⟩,
    rfl, ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩, fun h => ?_,
    rfl, ⟨Or.inr ⟨rfl, rfl⟩, rfl, hl.symm⟩, fun h => ?_,
    rfl, fun q => ⟨fun h => ?_, fun h => ?_⟩, rfl, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
  · rcases h.1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
      first
        | exact absurd (congrArg Prod.fst a) (by decide)
        | exact absurd (congrArg Prod.snd a) (by decide)
        | exact absurd (congrArg Prod.fst b) (by decide)

/-! ### The cancelled pairs -/

/-- The pairs behind the model can be cancelled: they are disjoint, each is joined by an arrow
with coefficient one, and no other arrows without input join them in a cycle. -/
theorem pairs_cancellable {m k p : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p)
    (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    let M := reducedMinimum m k p
      ((S.image (Equiv.swap p (p + 1))).image (Equiv.swap (p + 1) (p + 1 + 1)))
    let X := (M.box (positiveCrossing m k (S.image (Equiv.swap p (p + 1))) (p + 1))).box
      (positiveCrossing m k S p)
    X.IsDABimodule ∧ X.IsCancellable (minimumPair (i := p) (S := S) M) := by
  intro M X
  obtain ⟨h1, h2, h3⟩ := minimum_laws (m := m) (k := k)
    (fun _ _ _ _ => positiveCrossing_isDABimodule) p hp (by omega)
    (MinimumStack.innerPoints p S) (innerPoints_subset hS hp hm) (innerPoints_legs hone)
  have hX := MinimumStack.stack_isDABimodule hp hm positiveCrossing_isDABimodule
    positiveCrossing_isDABimodule h1
  exact ⟨hX, MinimumStack.isCancellable hp hm h1 hX h2 h3⟩

/-- The pairs are joined by unit arrows.  A pair has equal states on both sides, the source one
Maslov degree above the target, and the idempotent is a term of the differential from the one to
the other, with coefficient one. -/
theorem pairs_unit_arrows {m k p : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p)
    (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    let M := reducedMinimum m k p
      ((S.image (Equiv.swap p (p + 1))).image (Equiv.swap (p + 1) (p + 1 + 1)))
    let X := (M.box (positiveCrossing m k (S.image (Equiv.swap p (p + 1))) (p + 1))).box
      (positiveCrossing m k S p)
    ∀ g h : X.Gen, minimumPair M g h →
      coeff (X.op g [] h) (PureElement.idem (X.left g)) = 1 ∧ X.left h = X.left g ∧
        X.right h = X.right g ∧ X.maslov g = X.maslov h + 1 ∧ X.alexander g = X.alexander h := by
  intro M X g h hgh
  obtain ⟨hX, hP⟩ : X.IsDABimodule ∧ X.IsCancellable (minimumPair (i := p) (S := S) M) :=
    pairs_cancellable (k := k) hS hp hm hone
  have ha := hP.arrow hgh
  have hmas := hX.maslov_op g [] h _ ha
  have halex := hX.alexander_op g [] h _ ha
  refine ⟨(by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ ha, hP.left_eq hX hgh, hP.right_eq hX hgh,
    ?_, ?_⟩
  · simp [PureElement.idem, PureElement.maslov, PureElement.totalWeight] at hmas
    omega
  · simp [PureElement.idem, PureElement.alexander, PureElement.totalWeight] at halex
    linarith

/-- In a cancellation that can be carried out, finitely many zigzags contribute to given inputs. -/
theorem finite_zigzags_of_cancellable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}
    {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {P : X.Gen → X.Gen → Prop} (hP : X.IsCancellable P)
    (g h : X.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    {p : List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen) × List (PureElement m₁ k₁ S₁) |
      (p.1.map fun s => s.1).flatten ++ p.2 = as ∧ X.zigzag P g p.1 p.2 h ≠ 0}.Finite := by
  obtain ⟨ρ, hρ⟩ := hP.ranked
  refine (X.zigzagsOf (stepBound P ρ g as.length) as).finite_toSet.subset fun p hp => ?_
  refine Finset.mem_coe.2 ((mem_zigzagsOf _ as p).2 ⟨?_, hp.1⟩)
  have := length_le_stepBound hρ p.1 g p.2 h hp.2
  rwa [hp.1] at this

/-- For given inputs only finitely many zigzags through the pairs contribute, so no term of the
cancellation is lost to the default value of a sum. -/
theorem zigzags_finite {m k p : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p)
    (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    let M := reducedMinimum m k p
      ((S.image (Equiv.swap p (p + 1))).image (Equiv.swap (p + 1) (p + 1 + 1)))
    let X := (M.box (positiveCrossing m k (S.image (Equiv.swap p (p + 1))) (p + 1))).box
      (positiveCrossing m k S p)
    ∀ (g h : X.Gen) (as : List (PureElement m k S)),
      {z : List (List (PureElement m k S) × X.Gen × X.Gen) × List (PureElement m k S) |
        (z.1.map fun s => s.1).flatten ++ z.2 = as ∧
          X.zigzag (minimumPair (i := p) (S := S) M) g z.1 z.2 h ≠ 0}.Finite :=
  finite_zigzags_of_cancellable (pairs_cancellable hS hp hm hone).2

/-! ### Operations at every place -/

section EveryPlace

variable {m k c : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hm : c + 1 ≤ m)
  (hone : c ∈ S ↔ c + 1 ∉ S) {x y : (reducedMinimum m k c S).Gen}
include hS hc hm hone

/-- At every place the model has no operation without input.  Of inputs to the right of the cup it
reads one at a time, and puts it out moved two places. -/
theorem op_right_of_cup :
    (reducedMinimum m k c S).op x [] y = 0 ∧
      (∀ as : List (PureElement m k S), (∀ a ∈ as, ∀ t ≤ c + 1, a.totalWeight t = 0) →
        as.length ≠ 1 → (reducedMinimum m k c S).op x as y = 0) ∧
      ∀ a : PureElement m k S, (∀ t ≤ c + 1, a.totalWeight t = 0) → Composable x.1 [a] y.1 →
        (reducedMinimum m k c S).op x [a] y =
          pureOf (belowMinimum x.1 x.2) (belowMinimum y.1 y.2)
            (fun t => if t = 0 then 0 else (a.totalWeight (t + 2) : ℤ)) (a.gens.image (· - 2)) :=
  have h := MinimaFirst.minimum_readsLow (k := k) c hc hm S hS hone x y
  ⟨(h [] (by simp)).1 (by simp), fun as has => (h as has).1,
    fun _ ha hxy => minimum_op_right_of_cup hS hc hm hone ha hxy⟩

/-- At every place the shifts `L_{c+1}`, `L_c` act by the idempotent; so do `R_c`, `R_{c+1}` on the
leftmost interval. -/
theorem op_shifts {a b : PureElement m k S} (hab : Composable x.1 [a, b] y.1) :
    (coeff (leftShift (c + 1)) a ≠ 0 → coeff (leftShift c) b ≠ 0 →
      (reducedMinimum m k c S).op x [a, b] y = idempotent (belowMinimum x.1 x.2)) ∧
    ((∀ t, t + 1 < c → t ∉ x.1.1) → coeff (rightShift c) a ≠ 0 → coeff (rightShift (c + 1)) b ≠ 0 →
      (reducedMinimum m k c S).op x [a, b] y = idempotent (belowMinimum x.1 x.2)) :=
  have h := minimumLaws (k := k) hS hc hm hone
  ⟨h.op_leftShift_leftShift hab, h.op_rightShift_rightShift hab⟩

/-- At every place, on the leftmost interval, `L_{c+1}`, `U_c`, `R_{c+1}` act by the idempotent, and
so do `R_c`, `U_{c+1}`, `L_c`. -/
theorem op_turns (hlow : ∀ t, t + 1 < c → t ∉ x.1.1) {a u b : PureElement m k S}
    (hab : Composable x.1 [a, u, b] x.1) :
    (c - 1 ∉ x.1.1 → coeff (leftShift (c + 1)) a ≠ 0 → coeff (varU c) u ≠ 0 →
      coeff (rightShift (c + 1)) b ≠ 0 →
        (reducedMinimum m k c S).op x [a, u, b] x = idempotent (belowMinimum x.1 x.2)) ∧
    (c + 1 ∉ x.1.1 → coeff (rightShift c) a ≠ 0 → coeff (varU (c + 1)) u ≠ 0 →
      coeff (leftShift c) b ≠ 0 →
        (reducedMinimum m k c S).op x [a, u, b] x = idempotent (belowMinimum x.1 x.2)) :=
  (minimumLaws hS hc hm hone).op_shift_varU_shift hab hlow

/-- At every place, on the leftmost interval, the variable of the downward leg and the exterior
generator of the upward leg act by the idempotent, in the two orders together; this is so for
either orientation. -/
theorem op_exterior (hlow : ∀ t, t + 1 < c → t ∉ x.1.1) {u e : PureElement m k S}
    (hue : Composable x.1 [u, e] x.1) :
    (c + 1 ∉ x.1.1 → coeff (varU c) u ≠ 0 → coeff (genC (c + 1)) e ≠ 0 →
      (reducedMinimum m k c S).op x [u, e] x + (reducedMinimum m k c S).op x [e, u] x =
        idempotent (belowMinimum x.1 x.2)) ∧
    (c - 1 ∉ x.1.1 → coeff (varU (c + 1)) u ≠ 0 → coeff (genC c) e ≠ 0 →
      (reducedMinimum m k c S).op x [u, e] x + (reducedMinimum m k c S).op x [e, u] x =
        idempotent (belowMinimum x.1 x.2)) :=
  (minimumLaws hS hc hm hone).op_varU_genC hue hlow

end EveryPlace

end ReducedMinimumSanity

end BorderedKnot

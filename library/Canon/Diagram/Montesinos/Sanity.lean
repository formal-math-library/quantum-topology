/-
Tests for closed rows of rational tangle diagrams and pretzel link diagrams.
-/
import Canon.Diagram.Montesinos
import Canon.Diagram.TangleSum.Sanity
import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Diagram.Witnesses.Standard
import Mathlib.Tactic

namespace Diagram

open Example

/-! ### Closed rows of rational tangles -/

/-- The closed row of no tangles is two circles. -/
theorem closedRow_nil : (closedRow []).numCrossings = 0 ∧ (closedRow []).loops = 2 := by
  decide

/-- The number of crossings of a closed row is the sum of the absolute values of all entries of
its continued fractions. -/
theorem numCrossings_closedRow (a : List (List ℤ)) :
    (closedRow a).numCrossings = (a.map fun l => (l.map Int.natAbs).sum).sum := by
  show ((a.map rationalTangle).foldr tangleSum zeroTangle).numCrossings = _
  induction a with
  | nil => rfl
  | cons l a ih =>
    show (rationalTangle l).numCrossings + _ = _
    rw [ih, numCrossings_rationalTangle]
    simp

/-- The closed row of one continued fraction is the numerator closure of its rational tangle. -/
theorem closedRow_of_one (a : List ℤ) : closedRow [a] = numerator (rationalTangle a) := by
  simp [closedRow, tangleSum_zeroTangle_right]

/-- The closed row of three continued fractions is the numerator closure of the sum of their
three rational tangles. -/
theorem closedRow_of_three (a b c : List ℤ) : closedRow [a, b, c] =
    numerator (tangleSum (rationalTangle a) (tangleSum (rationalTangle b) (rationalTangle c))) := by
  simp [closedRow, tangleSum_zeroTangle_right]

/-- The closed row of one continued fraction with value `p/q`, `p` even, is not a diagram of a
knot: it has at least two components. -/
theorem one_lt_numComponents_closedRow_of_one (a : List ℤ) (h : Even (fraction a).1) :
    1 < (closedRow [a]).numComponentsB := by
  rw [closedRow_of_one]
  exact one_lt_numComponents_numerator_rationalTangle a h

/-- The closed row of one continued fraction with value `p/q` is a knot diagram exactly when `p`
is odd. -/
theorem numComponents_closedRow_of_one_eq_one_iff (a : List ℤ) :
    (closedRow [a]).numComponentsB = 1 ↔ Odd (fraction a).1 := by
  rw [closedRow_of_one]
  exact numComponents_numerator_rationalTangle_eq_one_iff a

/-- The closed row of the single tangle `T(3)` is the numerator closure of a horizontal band of
three crossings: the standard diagram of the left-handed trefoil. -/
theorem closedRow_three_iso_trefoilLeft : (closedRow [[3]]).Iso trefoilLeft := by
  refine ⟨by decide, ((finCongr (by decide)).trans (Equiv.swap (1 : Fin 3) 2) : _ ≃ Fin 3),
    fun _ => 0, ?_, ?_⟩
  · decide
  · decide

/-- The closed row of three tangles of values `1/2`, `2/3` and `-1/3`: eight crossings, one
component, not alternating. -/
theorem closedRow_example :
    (closedRow [[0, 2], [0, 1, 2], [0, -3]]).numCrossings = 8 ∧
    (closedRow [[0, 2], [0, 1, 2], [0, -3]]).numComponentsB = 1 ∧
    ¬ (closedRow [[0, 2], [0, 1, 2], [0, -3]]).IsAlternating := by
  decide +kernel

/-- Closed rows can be drawn on the sphere: the closed row of the tangles of values `1/2` and
`3/2`, and the pretzel diagram `P(-2, 1, 2)`. -/
theorem isPlanar_closedRow : (closedRow [[0, 2], [1, 2]]).IsPlanar ∧
    (closedRow [[0, -2], [0, 1], [0, 2]]).IsPlanar := by
  decide +kernel

/-- The closed row of three tangles with positive entries is alternating. -/
theorem closedRow_isAlternating : (closedRow [[0, 2], [0, 1, 2], [0, 3]]).IsAlternating := by
  decide +kernel

/-- Two tangles of even denominator give a link of two components: the closed row of the tangles
of values `1/2`, `1/2` and `2/3` has two components. -/
theorem closedRow_two_components :
    (closedRow [[0, 2], [0, 2], [0, 1, 2]]).numComponentsB = 2 := by
  decide +kernel

/-! ### Pretzel link diagrams -/

/-- The pretzel diagram `P(1, 1, 1)` is the standard diagram of the left-handed trefoil. -/
theorem pretzel_ones_iso_trefoilLeft : (pretzel [1, 1, 1]).Iso trefoilLeft := by
  refine ⟨by decide, ((finCongr (by decide)).trans (Equiv.swap (1 : Fin 3) 2) : _ ≃ Fin 3),
    fun _ => 0, ?_, ?_⟩
  · decide
  · decide

/-- The pretzel diagram `P(-1, -1, -1)` is the standard diagram of the right-handed trefoil. -/
theorem pretzel_neg_ones_iso_trefoilRight : (pretzel [-1, -1, -1]).Iso trefoilRight := by
  refine ⟨by decide, ((finCongr (by decide)).trans (Equiv.swap (1 : Fin 3) 2) : _ ≃ Fin 3),
    fun _ => 0, ?_, ?_⟩
  · decide
  · decide

/-- The pretzel diagram of the empty list is two circles.  An entry `0` gives a band without
crossings: `P(0)` is one circle, `P(0, 0)` is two circles, and `P(0, 3)` has the three crossings
of its second band, which are the crossings of a diagram of one component. -/
theorem pretzel_nil_zero : (pretzel []).numCrossings = 0 ∧ (pretzel []).loops = 2 ∧
    (pretzel [0]).numCrossings = 0 ∧ (pretzel [0]).loops = 1 ∧
    (pretzel [0, 0]).numCrossings = 0 ∧ (pretzel [0, 0]).loops = 2 ∧
    (pretzel [0, 3]).numCrossings = 3 ∧ (pretzel [0, 3]).numComponentsB = 1 := by
  decide +kernel

/-- The pretzel diagram `P(q₁, …, qₙ)` has `|q₁| + ⋯ + |qₙ|` crossings. -/
theorem numCrossings_pretzel (q : List ℤ) : (pretzel q).numCrossings = (q.map Int.natAbs).sum := by
  unfold pretzel
  rw [numCrossings_closedRow]
  simp [Function.comp_def]

/-- The pretzel diagram `P(2)` is a vertical band of two crossings whose top ends are joined and
whose bottom ends are joined: a knot diagram.  The numerator closure of the horizontal band of
two crossings is a diagram of two components. -/
theorem pretzel_two : (pretzel [2]).numComponentsB = 1 ∧ (closedRow [[2]]).numComponentsB = 2 := by
  decide +kernel

/-- The pretzel diagram `P(q₁, q₂, 1)` with `q₁`, `q₂` equal to `1` or `-2` has two components
when both are even and one component otherwise; `P(-2, -2, -2)` has three components. -/
theorem numComponents_pretzel : (∀ x y : Fin 2,
    (pretzel [![1, -2] x, ![1, -2] y, 1]).numComponentsB = if x = 1 ∧ y = 1 then 2 else 1) ∧
    (pretzel [-2, -2, -2]).numComponentsB = 3 := by
  decide +kernel

/-- The pretzel diagram `P(-2, 3, 7)`: twelve crossings, one component, not alternating;
it is `A`-adequate and not `B`-adequate. -/
theorem pretzel_237 : (pretzel [-2, 3, 7]).numCrossings = 12 ∧
    (pretzel [-2, 3, 7]).numComponentsB = 1 ∧ ¬ (pretzel [-2, 3, 7]).IsAlternating ∧
    (pretzel [-2, 3, 7]).IsAAdequate ∧ ¬ (pretzel [-2, 3, 7]).IsBAdequate := by
  decide +kernel

/-- The pretzel diagram `P(-2, 3, p)` for the odd numbers `p` between `-3` and `3` is
`A`-adequate exactly when `p > 0` and `B`-adequate exactly when `p < 0`. -/
theorem pretzel_adequate : ∀ x : Fin 4,
    ((pretzel [-2, 3, 2 * (x.val : ℤ) - 3]).IsAAdequate ↔ 0 < 2 * (x.val : ℤ) - 3) ∧
    ((pretzel [-2, 3, 2 * (x.val : ℤ) - 3]).IsBAdequate ↔ 2 * (x.val : ℤ) - 3 < 0) := by
  decide +kernel

/-- The pretzel diagram `P(2, 2, -2, -2)`, with two bands of each sign, is not alternating; it
is both `A`-adequate and `B`-adequate. -/
theorem pretzel_two_positive_two_negative : ¬ (pretzel [2, 2, -2, -2]).IsAlternating ∧
    (pretzel [2, 2, -2, -2]).IsAAdequate ∧ (pretzel [2, 2, -2, -2]).IsBAdequate := by
  decide +kernel

/-- In `P(-2, 3, 7)` the two crossings of the first band have the strand through the darts `0`
and `2` on top, the other ten the strand through the darts `1` and `3`. -/
theorem oddOver_pretzel_237 : ∀ c : (pretzel [-2, 3, 7]).Crossing,
    (pretzel [-2, 3, 7]).oddOver c = decide (2 ≤ c.val) := by
  decide +kernel

/-- The pretzel diagram `P(2, 3, 7)` is alternating. -/
theorem pretzel_isAlternating : (pretzel [2, 3, 7]).IsAlternating := by
  decide +kernel

/-- The numbers of circles of the two extreme states of the alternating diagram `P(2, 2, 2)`:
the state with the `A`-smoothing everywhere has `3` circles, one around each gap between two
bands, and the state with the `B`-smoothing everywhere has `5`; together two more than the
number of crossings. -/
theorem numCircles_pretzel_222 : (pretzel [2, 2, 2]).numCircles (fun _ => false) = 3 ∧
    (pretzel [2, 2, 2]).numCircles (fun _ => true) = 5 := by
  decide +kernel

end Diagram

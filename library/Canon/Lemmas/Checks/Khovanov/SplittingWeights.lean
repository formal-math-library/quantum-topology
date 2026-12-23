/-
The weights in the splitting differential of Batson and Seed, strand by strand.
-/
import Canon.Diagram.MixedCrossing
import Canon.Khovanov.BatsonSeed
import Canon.Lemmas.Diagram.Component
import Mathlib.Tactic.LinearCombination

/-!
# Weights of the splitting differential, strand by strand

In the differential of Batson and Seed the weight of the upper strand at a crossing enters with the
sign of the crossing, and the weight of the lower strand with the opposite sign.  The condition on
the signs says that along every arc these signs alternate: at two crossings joined by an arc of a
component, the weight of that component enters with opposite signs.

## Main definition

* `Checks.SplittingWeights.strandSign`: the sign of the weight of a strand at a crossing.

## Main results

* `Checks.SplittingWeights.batsonSeedWeight_eq`: the coefficient of a crossing is the signed sum of
  the weights of its two strands.
* `Checks.SplittingWeights.isSignAssignment_iff`: sign assignments are the families of signs that
  alternate along every arc in this sense.
* `Checks.SplittingWeights.batsonSeedWeight_edge`: the weight of a component at adjacent crossings.
* `Checks.SplittingWeights.batsonSeedPerturbation_congr`: for a link of two components only the
  difference of the two weights matters.
-/

open Diagram KhovanovB

namespace Checks.SplittingWeights

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- The sign with which the weight of the strand through the dart `d` enters at its crossing: the
sign of the crossing on the upper strand, and its opposite on the lower one. -/
def strandSign (s : D.Crossing → ℤˣ) (d : D.Dart) : ℤˣ := if D.isOver d then s d.1 else -s d.1

/-- A dart lies on the component of the upper strand of its crossing or on that of the lower one,
by its label. -/
theorem componentOf_eq (d : D.Dart) :
    D.componentOf d = if D.isOver d then D.overComponent d.1 else D.underComponent d.1 := by
  obtain ⟨c, i⟩ := d
  have h2 : D.componentOf (c, 2) = D.componentOf (c, 0) := D.componentOf_opp (c, 0)
  have h3 : D.componentOf (c, 3) = D.componentOf (c, 1) := D.componentOf_opp (c, 1)
  rw [D.isOver_eq c i, PD.overComponent, PD.underComponent]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl <;> cases D.oddOver c <;>
    simp +decide [h2, h3]

/-- The coefficient of a crossing is the signed sum of the weights of its two strands: the strand
through the dart `d` and the one through the next dart. -/
theorem batsonSeedWeight_eq (s : D.Crossing → ℤˣ) (w : D.Component → R) (d : D.Dart) :
    batsonSeedWeight s w d.1 = ((strandSign s d : ℤ) : R) * w (D.componentOf d) +
      ((strandSign s (D.rot d) : ℤ) : R) * w (D.componentOf (D.rot d)) := by
  have e : D.isOver (D.rot d) = !D.isOver d := D.isOver_rot d.1 d.2
  rw [componentOf_eq d, componentOf_eq (D.rot d), strandSign, strandSign, e, batsonSeedWeight]
  cases D.isOver d <;> simp [PD.rot] <;> ring

/-- **The signs alternate along the strands.**  A family of signs is a sign assignment exactly when
the weight of a strand enters with opposite signs at the two ends of every arc. -/
theorem isSignAssignment_iff (s : D.Crossing → ℤˣ) :
    D.IsSignAssignment s ↔ ∀ d, strandSign s (D.edge d) = -strandSign s d := by
  refine forall_congr' fun d => ?_
  unfold strandSign
  rcases Int.units_eq_one_or (s d.1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (s (D.edge d).1) with h2 | h2 <;>
    cases D.isOver d <;> cases D.isOver (D.edge d) <;> simp [h1, h2]

/-- At a crossing of two components, the weight of the one through the dart `d` enters with the sign
of its strand. -/
theorem batsonSeedWeight_single (s : D.Crossing → ℤˣ) {d : D.Dart} (h : D.IsMixedCrossing d.1) :
    batsonSeedWeight s (Pi.single (D.componentOf d) (1 : R)) d.1 = ((strandSign s d : ℤ) : R) := by
  have e : D.componentOf (D.rot d) ≠ D.componentOf d := by
    have e : D.isOver (D.rot d) = !D.isOver d := D.isOver_rot d.1 d.2
    rw [componentOf_eq d, componentOf_eq (D.rot d), e]
    cases D.isOver d
    · exact h
    · exact h.symm
  rw [batsonSeedWeight_eq, Pi.single_eq_same, Pi.single_eq_of_ne e, mul_one, mul_zero, add_zero]

/-- **Adjacent crossings.**  For a sign assignment, the weight of a component enters with opposite
signs in the coefficients of two crossings with other components that an arc of it joins. -/
theorem batsonSeedWeight_edge {s : D.Crossing → ℤˣ} (hs : D.IsSignAssignment s) {d : D.Dart}
    (h : D.IsMixedCrossing d.1) (h' : D.IsMixedCrossing (D.edge d).1) :
    batsonSeedWeight s (Pi.single (D.componentOf d) (1 : R)) (D.edge d).1 =
      -batsonSeedWeight s (Pi.single (D.componentOf d) (1 : R)) d.1 := by
  rw [batsonSeedWeight_single s h, ← D.componentOf_edge d, batsonSeedWeight_single s h',
    (isSignAssignment_iff s).1 hs d, Units.val_neg, Int.cast_neg]

/-- **Two components.**  The deformation of a link with two components depends only on the
difference of their weights. -/
theorem batsonSeedPerturbation_congr {a b : D.Component} (hab : ∀ x, x = a ∨ x = b)
    (s : D.Crossing → ℤˣ) {w w' : D.Component → R} (h : w a - w b = w' a - w' b) :
    batsonSeedPerturbation R D s w = batsonSeedPerturbation R D s w' := by
  refine Finset.sum_congr rfl fun c _ => congrArg (· • _) ?_
  unfold batsonSeedWeight
  rcases hab (D.overComponent c) with h1 | h1 <;> rcases hab (D.underComponent c) with h2 | h2 <;>
    rw [h1, h2]
  · simp
  · rw [h]
  · linear_combination (-((s c : ℤ) : R)) * h
  · simp

end Checks.SplittingWeights

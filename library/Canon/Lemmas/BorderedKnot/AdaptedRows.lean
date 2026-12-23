/-
The bimodules of crossings, maxima and minima are adapted to their one-manifolds.
-/
import Canon.Lemmas.BorderedKnot.OccupiedIntervals
import Canon.Lemmas.BorderedKnot.RowProduct

/-!
# The bimodule of a row is adapted to its one-manifold

The bimodules of crossings, maxima and minima are graded by their one-manifolds, and the numbers of
occupied intervals on their two lines are among those that these allow.

## Main results

* `BorderedKnot.positiveCrossing_isAdapted`, `BorderedKnot.negativeCrossing_isAdapted`,
  `BorderedKnot.maximum_isAdapted`, `BorderedKnot.minimum_isAdapted`: adaptedness.
-/

namespace BorderedKnot

open DAOperations

variable {m k c : ℕ} {S : Finset ℕ}

/-- A positive crossing is adapted to its arcs. -/
theorem positiveCrossing_isAdapted (hc : 1 ≤ c) (hcm : c + 1 ≤ m) :
    (positiveCrossing m k S c).IsAdapted (crossingArcs c) :=
  ⟨positiveCrossing_isGradedBy hc hcm, fun ⟨g⟩ =>
    allowsOccupied_crossingArcs.2 ⟨rfl, (CrossingState.upper g).le_add_one⟩⟩

/-- A negative crossing is adapted to its arcs. -/
theorem negativeCrossing_isAdapted (hc : 1 ≤ c) (hcm : c + 1 ≤ m) :
    (negativeCrossing m k S c).IsAdapted (crossingArcs c) :=
  ⟨negativeCrossing_isGradedBy hc hcm, fun ⟨g⟩ =>
    allowsOccupied_crossingArcs.2 ⟨rfl, (CrossingState.upper g).le_add_one⟩⟩

/-- A maximum is adapted to its arcs. -/
theorem maximum_isAdapted {up : Bool} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (maximum m k S c up).IsAdapted (maximumArcs c) :=
  ⟨maximum_isGradedBy hS hc hcm, fun ⟨g⟩ =>
    (allowsOccupied_maximumArcs hc hcm).2 ⟨rfl, ((maximum m k S c up).right g).le_add_one⟩⟩

/-- The model of a minimum on preferred states is adapted to its arcs. -/
theorem minimum_isAdapted
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    (hc : 1 ≤ c) (hcm : c + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (hone : c ∈ S ↔ c + 1 ∉ S) :
    (reducedMinimumOver m k (minimumPoints c S) c S).IsAdapted (minimumArcs c) := by
  refine ⟨minimum_isGradedBy hcross hc hcm hS hone, fun ⟨g⟩ => ?_⟩
  have h := ((reducedMinimumOver m k (minimumPoints c S) c S).left g).le_add_one
  obtain ⟨z, -, -, hz⟩ := (g : {z : IdemState m k // IsPreferred m c z.1})
  have : 1 ≤ k := z.card ▸ Finset.card_pos.2 (hz.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩)
  exact (allowsOccupied_minimumArcs hc hcm).2 ⟨by omega, by omega⟩

end BorderedKnot

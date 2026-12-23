/-
Bounded sequences of Reidemeister steps inside a bounded number of crossings.
-/
import Canon.Diagram.MoveBound.Proofs.Chain
import Canon.Diagram.PlaneConnected
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Simplifications with a bound on moves and crossings

A diagram simplifies to another within `m` steps and `B` crossings if at most `m` Reidemeister
steps lead from the first to a diagram plane isotopic to the second and no diagram on the way has
more than `B` crossings.  Lackenby's bound for the unknot is assembled from such simplifications.

## Main definitions

* `LowDimensionalTopology.SimplifiesWithin`.

## Main results

* `LowDimensionalTopology.SimplifiesWithin.trans`: the numbers of steps add.
* `LowDimensionalTopology.SimplifiesWithin.exists_steps_isTrivial`: towards a trivial diagram.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

/-- At most `m` Reidemeister steps, through diagrams with at most `B` crossings, lead from `D` to a
diagram plane isotopic to `D'`. -/
def SimplifiesWithin (m B : ℕ) (D D' : PlaneDiagram 1) : Prop :=
  ∃ m' ≤ m, ∃ E : Fin (m' + 1) → PlaneDiagram 1, E 0 = D ∧
    (∀ i : Fin m', (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
    (∀ i, (E i).crossingNumber ≤ B) ∧ (E (Fin.last m')).PlaneIsotopic D'

namespace SimplifiesWithin

variable {m m' B B' : ℕ} {D D' D'' : PlaneDiagram 1}

/-- Plane isotopic diagrams need no steps. -/
theorem of_planeIsotopic (h : D.PlaneIsotopic D') (hB : D.crossingNumber ≤ B) :
    SimplifiesWithin m B D D' :=
  ⟨0, Nat.zero_le m, fun _ => D, rfl, fun i => i.elim0, fun _ => hB, h⟩

/-- One step. -/
theorem of_step (h : D.ReidemeisterStep D') (hB : D.crossingNumber ≤ B)
    (hB' : D'.crossingNumber ≤ B) : SimplifiesWithin 1 B D D' := by
  refine ⟨1, le_rfl, ![D, D'], rfl, fun i => ?_, fun i => ?_, PlaneIsotopic.refl D'⟩
  · fin_cases i
    exact h
  · fin_cases i
    exacts [hB, hB']

/-- More steps or more crossings may be allowed. -/
theorem mono (h : SimplifiesWithin m B D D') (hm : m ≤ m') (hB : B ≤ B') :
    SimplifiesWithin m' B' D D' := by
  obtain ⟨a, ha, E, h₀, hs, hc, hl⟩ := h
  exact ⟨a, ha.trans hm, E, h₀, hs, fun i => (hc i).trans hB, hl⟩

/-- The numbers of steps add. -/
theorem trans (h : SimplifiesWithin m B D D') (h' : SimplifiesWithin m' B D' D'') :
    SimplifiesWithin (m + m') B D D'' := by
  obtain ⟨a, ha, E, h₀, hs, hc, hl⟩ := h
  obtain ⟨a', ha', E', h₀', hs', hc', hl'⟩ := h'
  obtain ⟨G, hG, hGs, hGc, hGl⟩ := exists_steps_trans (P := fun F => F.crossingNumber ≤ B)
    E hs hc E' hs' hc' (h₀'.symm ▸ hl)
  exact ⟨a + a', Nat.add_le_add ha ha', G, hG.trans h₀, hGs, hGc, hGl.trans hl'⟩

/-- The steps may be read backwards. -/
theorem symm (h : SimplifiesWithin m B D D') : SimplifiesWithin m B D' D := by
  obtain ⟨a, ha, E, h₀, hs, hc, hl⟩ := h
  obtain ⟨G, hG, hGs, hGc, hGl⟩ := exists_steps_symm (P := fun F => F.crossingNumber ≤ B)
    E hs hc (hl.crossingNumber_eq ▸ hc (Fin.last a)) hl
  exact ⟨a, ha, G, hG, hGs, hGc, h₀ ▸ hGl⟩

/-- A simplification to a trivial diagram gives a sequence that ends at a trivial diagram. -/
theorem exists_steps_isTrivial (h : SimplifiesWithin m B D D') (hD' : D'.IsTrivial) :
    ∃ n ≤ m, ∃ E : Fin (n + 1) → PlaneDiagram 1, E 0 = D ∧
      (∀ i : Fin n, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧ (E (Fin.last n)).IsTrivial ∧
      ∀ i, (E i).crossingNumber ≤ B := by
  obtain ⟨a, ha, E, h₀, hs, hc, hl⟩ := h
  refine ⟨a, ha, E, h₀, hs, ?_, hc⟩
  refine (Set.ncard_eq_zero (finite_crossings _)).1
    (show (E (Fin.last a)).crossingNumber = 0 from ?_)
  rw [← hl.crossingNumber_eq]
  simp [PlaneDiagram.crossingNumber, show D'.crossings = ∅ from hD']

end SimplifiesWithin

end LowDimensionalTopology

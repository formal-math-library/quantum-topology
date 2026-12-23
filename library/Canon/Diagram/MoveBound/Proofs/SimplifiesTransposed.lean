/-
Simplifications of transposed diagrams.
-/
import Canon.Diagram.MoveBound.Proofs.Simplifies
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Transposed

/-!
# Simplifications of transposed diagrams

* `LowDimensionalTopology.SimplifiesWithin.transposed`: a simplification gives one of the transposed
  diagrams, with the same bounds.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

variable {m B : ℕ} {D D' : PlaneDiagram 1}

/-- The transposed diagrams simplify within the same bounds. -/
theorem SimplifiesWithin.transposed (h : SimplifiesWithin m B D D') :
    SimplifiesWithin m B (transposed D) (transposed D') := by
  obtain ⟨m', hm, E, h₀, hs, hc, hl⟩ := h
  exact ⟨m', hm, fun i => LowDimensionalTopology.transposed (E i), congrArg LowDimensionalTopology.transposed h₀,
    fun i => reidemeisterStep_transposed (hs i),
    fun i => (crossingNumber_transposed (E i)).trans_le (hc i), planeIsotopic_transposed hl⟩

end LowDimensionalTopology

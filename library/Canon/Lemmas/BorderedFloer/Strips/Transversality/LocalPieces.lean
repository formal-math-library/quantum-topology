/-
The admissible structures are second countable.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Directions

/-!
# Countable bases of the admissible structures

The structures split over an open set are a subspace of the smooth paths of their values, whose
space is second countable.

## Main results

* `BorderedFloer.Strips.secondCountableTopology_structuresSplitOver`: countable bases.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- The admissible structures form a second countable space. -/
theorem secondCountableTopology_structuresSplitOver :
    SecondCountableTopology (H.structuresSplitOver V) := by
  have := PathSpace.secondCountableTopology_smoothPaths (E := ℂ) (X := H.Surface)
    (A := structureValues H V)
  exact (Topology.IsEmbedding.inclusion fun J hJ =>
    (mem_structuresSplitOver_iff.1 hJ).1).toIsInducing.secondCountableTopology

end BorderedFloer.Strips

/-
The compact-open topology on the isometries of a metric space.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Isometry

/-!
# The compact-open topology on an isometry group

The group of distance-preserving bijections of a metric space is given the topology it inherits
from the compact-open topology on continuous self-maps.
-/

namespace RefAgreement.Mostow

/-- The compact-open topology on the group of isometric bijections of a metric space `X`: the
topology induced from the space of continuous maps `X → X` with its compact-open topology.

See more: standard textbooks
Convention: it is a topology to be named where it is used, not a global instance. -/
abbrev isometryTopology (X : Type*) [MetricSpace X] : TopologicalSpace (X ≃ᵢ X) :=
  TopologicalSpace.induced (fun g : X ≃ᵢ X => (⟨g, g.continuous⟩ : C(X, X))) inferInstance

end RefAgreement.Mostow

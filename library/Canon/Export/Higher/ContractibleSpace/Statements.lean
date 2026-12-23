import Canon.Topology.MilnorJoin

/-!
# Contractibility of Milnor's join
-/

universe u

namespace Export

/-- Milnor's space `E G` of a topological group `G`, the join of countably many copies of `G`,
is contractible: its identity map is homotopic to a constant map.

Catalogue: qt-thm-w-export-contractiblespace -/
theorem contractibleSpace_milnorJoin (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ContractibleSpace (MilnorJoin G) ∧ (ContinuousMap.id (MilnorJoin G)).Nullhomotopic :=
  sorry

end Export

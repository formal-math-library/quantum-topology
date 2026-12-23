import Canon.Export.Higher.ContractibleSpace.Statements

/-!
# Proof of the contractibility of Milnor's join
-/

universe u

namespace Export

/-- Milnor's join of a topological group is contractible.

Route: the older theorem `Canon.StableHomotopy.UniversalSpace.contractibleSpace` treats compact
Hausdorff groups only, so it is replaced by the library's contraction of the join
(`MilnorJoin.instContractibleSpace`), which follows the same two homotopies (shift, then slide to
a vertex) and needs no hypothesis on the group. -/
theorem contractibleSpace_milnorJoin_proved (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ContractibleSpace (MilnorJoin G) ∧ (ContinuousMap.id (MilnorJoin G)).Nullhomotopic :=
  have h : ContractibleSpace (MilnorJoin G) := MilnorJoin.instContractibleSpace
  ⟨h, id_nullhomotopic (MilnorJoin G)⟩

end Export

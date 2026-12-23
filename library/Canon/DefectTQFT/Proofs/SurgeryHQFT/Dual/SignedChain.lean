/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map

/-!
# The chain of the system of a triangulation

The system of a triangulation with signs has the signed chain of the triangulation, so it is
oriented when that chain is a fundamental cycle.

## Main results

* `DefectTQFT.SurgeryHQFT.chain_ofTriangulation`: the chain.
* `DefectTQFT.SurgeryHQFT.isOriented_ofTriangulation`: signs of a fundamental cycle orient.
-/

open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {T : TriangulationB M} {ε : T.Simplex 3 → ℤˣ}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The chain of the system of a triangulation is the signed chain. -/
theorem chain_ofTriangulation
    (hε : AlgebraicTopology.singularChainBoundary M 3 (T.signedChain ε) ∈
      AlgebraicTopology.singularChainsIn M ((𝓡∂ 3).boundary M) 2) :
    (TetraSystem.ofTriangulation T ε hε).chain = T.signedChain ε := by
  refine (Fintype.equivFin (T.Simplex 3)).symm.sum_comp (fun s => Finsupp.single s.toSSet
    (if (ε s == -1) = true then (-1 : ℤ) else 1)) |>.trans ?_
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]

/-- The system of a triangulation whose signs make a fundamental cycle is oriented. -/
theorem isOriented_ofTriangulation (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) :
    (TetraSystem.ofTriangulation T ε hε.2.1).IsOriented o :=
  (congrArg (Manifold.IsFundamentalCycle o) (chain_ofTriangulation hε.2.1)).mpr hε

end DefectTQFT.SurgeryHQFT

end

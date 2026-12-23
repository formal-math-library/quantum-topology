/-
Vertex patterns with the standard rim on the exterior of a grid diagram of the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinSphere
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.PicturedUnknot
import Canon.Diagram.MoveBound.Proofs.HalvedParity
import Canon.Diagram.MoveBound.Proofs.HalvedRimPattern
import Canon.Diagram.MoveBound.Proofs.RimVertex
import Canon.Knot.Standard
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinManifold
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Rim
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Connected

/-!
# A vertex pattern on the exterior of a grid diagram of the unknot

For the unknot and a rim without twist the exterior has an acyclic pattern with the standard rim.
It is an oriented exact pseudo-manifold with meridian sets of equal parity that meet the rim once,
so it has a reduced one with coordinates at most exponential in the number of tetrahedra.

## Main results

* `LowDimensionalTopology.GridJoin.exists_vertex_pattern`
-/

open Canon Canon.TetraComplex

namespace LowDimensionalTopology.GridJoin

open Matching

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}

/-- **A vertex pattern with the standard rim.** -/
theorem exists_vertex_pattern (hn : 3 ≤ n) (hR : R.IsRimOf G) (hknot : R.IsKnot)
    (htw : twist G R = 0) (h : G.Presents Knot.unknot.toSphere) :
    ∃ P : (exterior G).tetraComplex.Pattern, P.IsReduced ∧ P.IsAcyclic ∧
      (∀ e ∈ rimEdges G R, P.count e = 1) ∧
      (∀ e, (exterior G).tetraComplex.IsBoundaryEdge e → e ∉ rimEdges G R → P.count e = 0) ∧
      ∀ s ∈ (exterior G).tetraComplex.tets, ∀ U ∈ discParts s,
        P.coord s U ≤ 2 ^ (7 * (exterior G).numTetrahedra) := by
  obtain ⟨e⟩ := nonempty_homeomorph_joinSpace (n := n) hn
  obtain ⟨P₀, hP₀, hin, hout⟩ := exists_pattern_rim hn e.symm hR hknot h htw
  obtain ⟨hex, M, hM, hne, honce, hcover⟩ := exists_parity_exterior hn hR hknot e.symm
  obtain ⟨ε, hε⟩ := exists_isOrientation_exterior G e.symm
  obtain ⟨P, hred, -, hacyc, hin', hout', hcoord⟩ := exists_rim_vertex
    (isPseudoManifold_exterior G e.symm) hε hex hM hne honce hcover hP₀ hin hout
  exact ⟨P, hred, hacyc, hin', hout', hcoord⟩

end LowDimensionalTopology.GridJoin

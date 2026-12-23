/-
The canonical data behind the refined torsion exist.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Exists
import Canon.Bridge.Proofs.EulerStructure.Vect.CanonicalExists

/-!
# Canonical data for the refined torsion

A closed connected oriented smooth three-manifold has a canonical homology orientation, and every
smooth Euler structure on it is the canonical image of a combinatorial one on some triangulation.

## Main results

* `CGP.exists_canonicalData`: orientation, triangulation and Euler structure together.
-/

open scoped Manifold ContDiff
open Topology

noncomputable section

namespace CGP

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A canonical homology orientation exists, and every smooth Euler structure corresponds to a
combinatorial one on some triangulation of the manifold. -/
theorem exists_canonicalData (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M) :
    ∃ ωM : AlgebraicTopology.HomologyOrientation M,
      Manifold.IsCanonicalHomologyOrientation o ωM ∧
        ∃ (S : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
          (_ : CWComplex.Finite (Set.univ : Set M)) (E : Topology.CWComplex.EulerStructure M),
          SmoothEulerStructure.IsCanonical (𝓡 3) S E σ := by
  obtain ⟨ωM, hω⟩ := Manifold.exists_isCanonicalHomologyOrientation o
  exact ⟨ωM, hω, EulerVect.exists_isCanonical σ⟩

end CGP

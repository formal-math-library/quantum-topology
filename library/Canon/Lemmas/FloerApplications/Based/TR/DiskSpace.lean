/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.Diagram
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# The topology of the spaces of holomorphic disks, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TR.DiskSpace`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace FarFloer.Based

open FloerAnalysis

/-- The symmetric product of the surface of a based diagram is compact. -/
theorem compactSpace_symmetricProduct (D : BasedDiagram) :
    CompactSpace (SymmetricProductSpace D.Surface D.d) := by
  refine ⟨?_⟩
  rw [← SymmetricProductSpace.mk_surjective.range_eq]
  exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous

/-- The symmetric product of the surface of a based diagram is second countable. -/
theorem secondCountableTopology_symmetricProduct (D : BasedDiagram) :
    SecondCountableTopology (SymmetricProductSpace D.Surface D.d) :=
  have := compactSpace_symmetricProduct D
  ChartedSpace.secondCountable_of_sigmaCompact (Fin D.d → ℂ) _

/-- The maps of the closed disk into the symmetric product of a based diagram form a second
countable space for uniform convergence. -/
theorem secondCountableTopology_diskMaps (D : BasedDiagram) :
    SecondCountableTopology C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  have := secondCountableTopology_symmetricProduct D
  inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : HeegaardFloer.WhitneyClass Tα Tβ x y}

end FarFloer.Based

/-
Triangulations of closed oriented three-manifolds as oriented singular manifolds.
-/
import Canon.Bridge.Proofs.StateSum.NumberedTriangulation
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Triangulation.Basic

/-!
# Triangulations as oriented singular manifolds

Every triangulation of a closed oriented three-manifold is one by an oriented singular manifold
whose simplices are ordered by the numbers of their vertices.

* `Gauge.SplittingTorsion.exists_eq_ofHomeomorph`.
-/

open Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.SplittingTorsion

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A triangulation of a closed oriented three-manifold is that of an oriented singular manifold
ordered by the numbers of the vertices. -/
theorem exists_eq_ofHomeomorph (o : Manifold.Orientation (𝓡 3) M) (T : TriangulationB M) :
    ∃ (n : ℕ) (S : OrientedSingularManifold (Fin n))
      (f : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M),
      T = TriangulationB.ofHomeomorph S.toAbstractSimplicialComplex f ∧
        ∀ v w, S.rel v w → v < w := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨S, hS, hrel⟩ :=
    (⟨T.numVertices, T.complex, T.toHomeomorph⟩ :
        Canon.Triangulation M).exists_orientedSingularManifold_numbered
      (isOrientableManifold_of_manifoldOrientation o.toOther)
      (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
  obtain ⟨n, F, h₁, h₂, h₃, h⟩ := T
  obtain ⟨⟨K, r, m₁, m₂, m₃, m₄⟩, i₁, s, i₂⟩ := S
  change K = _ at hS
  subst hS
  exact ⟨_, ⟨⟨_, r, m₁, m₂, m₃, m₄⟩, i₁, s, i₂⟩, h, rfl, fun v w hvw => ((hrel v w).1 hvw).1⟩

end Gauge.SplittingTorsion

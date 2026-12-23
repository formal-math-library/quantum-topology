import Canon.Topology.Covering.Classification
import Canon.Topology.IsotopyClasses
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Relative smoothing of homeomorphisms of 3-manifolds

A homeomorphism of smooth 3-manifolds becomes a local diffeomorphism near a compact set after an
isotopy that fixes a closed set of regular points and is supported near the compact set.
-/

open scoped Manifold ContDiff

universe u v

namespace Export

/-- Let `f` be a homeomorphism of smooth 3-manifolds; a point is regular for a map when the map
is a local diffeomorphism there.  For a compact `C`, a closed `K` of regular points of `f` and an
open `U` containing `C` there is a homeomorphism `φ` of the source, isotopic to the identity
through homeomorphisms fixing every point outside `U` and every point of `K`, equal to the
identity outside a compact subset of `U \ K`, and such that every point of `C ∪ K` is regular for
`f ∘ φ`; in particular `f ∘ φ` is a local diffeomorphism on an open set containing `C ∪ K`.

Catalogue: qt-thm-w-export-exists-isisotopictoidrel-regular
Convention: manifolds are Hausdorff and have no boundary. -/
theorem exists_isotopic_regular {M : Type u} {N : Type v} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (f : M ≃ₜ N) {C K U : Set M} (hC : IsCompact C) (hK : IsClosed K)
    (hKr : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (φ : M ≃ₜ M) (hφ : φ ∈ fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)),
      (⟨φ, hφ⟩ : fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)) ∈
        Homeomorph.isotopicToOne (fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ U \ K ∧ ∀ x ∉ S, φ x = x) ∧
      (∀ x ∈ C ∪ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => f (φ y)) x) ∧
      ∃ W : Set M, IsOpen W ∧ C ∪ K ⊆ W ∧
        IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (fun y => f (φ y)) W :=
  sorry

end Export

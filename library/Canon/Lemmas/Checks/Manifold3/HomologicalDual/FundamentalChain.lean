/-
Fundamental classes of a surface with boundary and the chains that represent them.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.TopManifold.RelativeFundamentalClass

/-!
# Chains that represent the fundamental class of a surface

A chain of a surface with boundary in the boundary of the surface represents a fundamental class,
for some orientation of the surface, exactly when it generates the local homology at every interior
point.

## Main results

* `Checks.HomologicalDual.exists_isRelativeFundamentalClass_relChainClass`
* `Checks.HomologicalDual.exists_relChainClass_eq_of_isRelativeFundamentalClass`
-/

open AlgebraicTopology Set Topology TopManifold

noncomputable section

namespace Checks.HomologicalDual

/-- The restriction to a point of the class of a chain. -/
theorem map_relChainClass_boundary {S : Type} [TopologicalSpace S] {z : singularChain S 2}
    (hz : singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 S) 1)
    (x : ↥(manifoldBoundary 2 S)ᶜ) :
    (relativeHomology.map ℤ (ContinuousMap.id S) (subset_univ (manifoldBoundary 2 S))
      (subset_univ ({(x : S)}ᶜ : Set S)) (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val x) 2).hom
        (relChainClass (manifoldBoundary 2 S) 2 z) = relChainClass {(x : S)}ᶜ 2 z := by
  have h := map_relChainClass (n := 2) (ContinuousMap.id S) (mapsTo_id_compl_singleton_val x) hz
  rwa [show singularChainPush 2 (ContinuousMap.id S) z = z from Finsupp.mapDomain_id] at h

/-- A chain that generates the local homology of a surface at its interior points represents a
fundamental class for some orientation. -/
theorem exists_isRelativeFundamentalClass_relChainClass {S : Type} [TopologicalSpace S] [T1Space S]
    [RegularSpace S] (hB : IsClosed (boundary 2 S)) {z : singularChain S 2}
    (hz : singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 S) 1)
    (hgen : ∀ s ∈ (boundary 2 S)ᶜ, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤) :
    ∃ ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 S)ᶜ,
      IsRelativeFundamentalClass ν (relChainClass (manifoldBoundary 2 S) 2 z) := by
  obtain ⟨ν, hν⟩ := exists_rOrientation_of_span_map_eq_top (R := ℤ) (B := manifoldBoundary 2 S) hB
    (relChainClass (manifoldBoundary 2 S) 2 z) fun x => by
      rw [map_relChainClass_boundary hz x]
      exact hgen x x.2
  exact ⟨ν, fun x => (hν x).symm⟩

/-- A fundamental class is represented by a chain that generates the local homology at the interior
points. -/
theorem exists_relChainClass_eq_of_isRelativeFundamentalClass {S : Type} [TopologicalSpace S]
    [T1Space S] (hB : IsClosed (boundary 2 S)) {ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 S)ᶜ}
    {ζ : relativeHomology ℤ (univ : Set S) (manifoldBoundary 2 S) (subset_univ _) 2}
    (h : IsRelativeFundamentalClass ν ζ) :
    ∃ z : singularChain S 2, singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 S) 1 ∧
      relChainClass (manifoldBoundary 2 S) 2 z = ζ ∧
      ∀ s ∈ (boundary 2 S)ᶜ, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤ := by
  obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq (manifoldBoundary 2 S) 1 ζ
  refine ⟨z, hz, rfl, fun s hs => ?_⟩
  let x : ↥(manifoldBoundary 2 S)ᶜ := ⟨s, hs⟩
  rw [← map_relChainClass_boundary hz x, h x]
  exact LinearMap.span_singleton_apply_eq_top _
    (relativeHomology.bijective_map_val_compl_singleton ℤ hB x isClosed_singleton 2).2
    (ν.toFun x).span_eq_top

end Checks.HomologicalDual

/-
Thurston's theorem for knot complements from hyperbolisation.
-/
import Canon.Bridge.Proofs.Knot.HyperbolisationEndgame
import Canon.Bridge.Proofs.TorusTheorem.Homology.Main

/-!
# Hyperbolic knot complements from hyperbolisation

With the torus theorem, Thurston's theorem for knot complements rests on the hyperbolisation of
Haken manifolds bounded by tori alone.

## Main results

* `Knot.exists_completeStructure_compl_of_hyperbolisation`
-/

open Set Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Knot

/-- **Thurston's theorem for knot complements from hyperbolisation.**  If Haken manifolds bounded
by tori hyperbolise outside the two exceptional bundles, then the complement of a tame knot that
is neither a torus knot nor a satellite knot carries a complete hyperbolic structure of finite
volume. -/
theorem exists_completeStructure_compl_of_hyperbolisation
    (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
      Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
      (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
      Nonempty (M ≃ₜ (Circle × Circle) × I) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsTame K) (hT : ¬ IsTorusKnot K)
    (hS : ¬ IsSatellite K) : ∃ S : Hyperbolic.CompleteStructure ↥Kᶜ, S.volume < ⊤ :=
  exists_completeStructure_compl_of_torusTheorem_of_hyperbolisation
    (fun _ _ hX hg hs => TorusTheorem.isAtoroidal_of_isGeomAtoroidal hX hg hs) hyp hK hT hS

end Knot

/-
Twisted Alexander polynomials detect fibred 3-manifolds, from hyperbolisation and geometrisation.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.General
import Canon.Bridge.Proofs.TwistedAlexander.Detection
import Canon.Bridge.Proofs.TwistedAlexander.SymmetryTori

/-!
# Detection of fibred classes from geometrisation

The group of a compact oriented 3-manifold bounded by tori is residually finite by hyperbolisation
and geometrisation, so the twisted Alexander polynomials detect the fibred classes.

* `TwistedAlexanderB.fibersOverCircle_of_geometrisation`: the theorem from these inputs.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace TwistedAlexanderB

/-- **Twisted Alexander polynomials detect fibred 3-manifolds**, given hyperbolisation with torus
boundary, geometrisation of closed manifolds and the Poincaré conjecture. -/
theorem fibersOverCircle_of_geometrisation
    (hhyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ y : M,
      (∀ H : Subgroup (FundamentalGroup M y), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M y, ∃ L ∈ C, H ≤ L) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → Manifold3.IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (Manifold3.SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          Manifold3.IsPi1Injective (range fun p => c (p, 0)))
    (hpoinc : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.IsOrientableB (𝓡 3) M → ∀ x : M, Finite (FundamentalGroup M x) →
        Riemannian.IsSphericalSpaceForm 3 M ∧
          (SimplyConnectedSpace M →
            Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N)
    {k : ℕ} (hbd : Nonempty (Manifold3.BoundaryTori N k))
    (x₀ : N)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (h : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
      Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * Manifold3.thurstonNormOfHom φ +
            ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
              (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    Manifold3.FibersOverCircle φ :=
  haveI := Manifold3.residuallyFinite_of_geometrisation hhyp hgeo o hbd.some.hasToroidalBoundary x₀
  fibersOverCircle_of_residuallyFinite hpoinc o hbd x₀ φ hφ h

end TwistedAlexanderB

end

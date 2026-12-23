/-
The criterion of Friedl and Vidussi for knots from hyperbolisation.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.KnotExterior
import Canon.Bridge.Proofs.TwistedAlexander.KnotDetection

/-!
# Fibred knots and twisted Alexander polynomials, from hyperbolisation

Knot groups are residually finite by hyperbolisation of manifolds bounded by tori, so the
criterion for knots with residually finite group holds for every knot.

* `TwistedAlexanderB.isFibred_iff_isMonic_and_breadth_of_hyperbolisation`: the criterion.
-/

open Set Metric TopManifold
open scoped Manifold ContDiff

namespace TwistedAlexanderB

/-- **The criterion of Friedl and Vidussi for knots**, given hyperbolisation with torus
boundary. -/
theorem isFibred_iff_isMonic_and_breadth_of_hyperbolisation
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
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤) :
    Knot.IsFibred K ↔
      ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup T.exterior x₀ →* G),
        Function.Surjective α →
        ∃ Δ : LaurentPolynomial ℤ,
          IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
            ((Nat.card G * (2 * Knot.genus K - 1) + (φ.comp α.ker.subtype).divisibility : ℤ) :
              WithBot ℤ) :=
  haveI := Manifold3.residuallyFinite_knotExterior hhyp T x₀
  isFibred_iff_isMonic_and_breadth_of_residuallyFinite K T x₀ φ hφ

end TwistedAlexanderB

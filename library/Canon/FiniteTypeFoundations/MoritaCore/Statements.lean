import Canon.Casson.Basic
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Manifold3.Heegaard
import Canon.Surface.Basic
import Canon.Surface.MappingClassRegluing

/-!
# Morita's decomposition of the Casson invariant: statement

On the Johnson kernel the Casson invariant of the reglued spheres is one twenty-fourth of the core
plus a function of the second Johnson homomorphism.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

/-- **Morita's decomposition of the Casson invariant.**  Let `S` be a surface of genus `g ≥ 3` with
one boundary circle, embedded orientation preservingly in the surface of a genus `g` Heegaard
splitting of the 3-sphere, oriented as the boundary of the first handlebody.  The Johnson kernel
`M(2)` is the kernel of `τ₁`, the second Johnson homomorphism exists and is unique, and `τ₁`
extends to a crossed homomorphism with values in `Λ³H_ℚ`.  For each extension the cocycle `c` is
cohomologous to `-3 τ_g` and exactly one rational function `d` on the mapping class group has the
coboundary `c + 3 τ_g`; its restriction to `M(2)`, the core, is an integral homomorphism and does
not depend on the extension.  For `φ` in `M(2)` the regluing exists and is an integral homology
sphere, and `λ(M_φ) = d(φ) / 24 + q̄(τ₂ φ)` for a homomorphism `q̄` from the image of `τ₂` to `ℚ`,
`λ` the Casson invariant.

Convention: the embedding is smooth and preserves orientation, as for the opposite sense the sign of the term d / 24 is the opposite one.
Catalogue: qt-thm-w-morita-s-decomposition-of-the-casson-invariant-o
First proved or stated (we believe): Morita (1989), Casson's invariant for homology 3-spheres and characteristic classes of surface bundles I [the decomposition]; Morita (1993), The extension of Johnson's homomorphism from the Torelli group to the mapping class group [extension of the Johnson homomorphism]. -/
theorem exists_secondJohnson_decomposition_cassonInvariant
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 3 ≤ g) (x₀ : S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (oM : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : IsBoundaryOrientedEmbedding o oM H₁ e) :
    ((∃! τ₁, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ₁) ∧
      ∀ τ₁, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ₁ →
        τ₁.ker.map (Surface.torelliGroup o).subtype = Surface.johnsonFiltration o x₀ hx₀ 2) ∧
    (∃! τ₂, IsSecondJohnsonHomomorphism o x₀ hx₀ τ₂) ∧
    (∃ k, IsExtendedJohnsonHomomorphism o x₀ hx₀ k) ∧
    (∀ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2,
      ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
        (oN : Manifold.Orientation (𝓡 3) N),
        Surface.IsMappingClassRegluing o oM H₁ H₂ e φ oN) ∧
    (∃ lam, Casson.IsCassonInvariant lam) ∧
    ((∃ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q) ∧
      ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), Surface.IsSymplecticBasis o b) ∧
    ∀ k, IsExtendedJohnsonHomomorphism o x₀ hx₀ k →
      (∀ Q b, ∀ (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
        (hb : Surface.IsSymplecticBasis o (g := g) b),
        contractionCocycle o Q k ∈
          groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) ∧
        FurtherTheory.rationalCoreCocycle o hQ hb k ∈
          groupCohomology.coboundaries₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ)) ∧
      (∃! d, IsMoritaCore o x₀ hx₀ k d) ∧
      ∀ d, IsMoritaCore o x₀ hx₀ k d →
        (∃ f : Surface.johnsonFiltration o x₀ hx₀ 2 →* Multiplicative ℤ,
          ∀ φ, ((Multiplicative.toAdd (f φ) : ℤ) : ℚ) = d φ) ∧
        (∀ k' d', IsMoritaCore o x₀ hx₀ k' d' →
          ∀ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2, d' φ = d φ) ∧
        ∀ lam τ₂, Casson.IsCassonInvariant lam → IsSecondJohnsonHomomorphism o x₀ hx₀ τ₂ →
          ∃ q : τ₂.range →* Multiplicative ℚ,
            ∀ (φ : Surface.johnsonFiltration o x₀ hx₀ 2) (N : Type) [TopologicalSpace N]
              [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
              (oN : Manifold.Orientation (𝓡 3) N),
              Surface.IsMappingClassRegluing o oM H₁ H₂ e (φ : Surface.Mod o (∅ : Set S)) oN →
                ∃ hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N,
                  (lam N oN hN : ℚ) = d φ / 24 + Multiplicative.toAdd (q (τ₂.rangeRestrict φ)) :=
  sorry

end FiniteTypeFoundations

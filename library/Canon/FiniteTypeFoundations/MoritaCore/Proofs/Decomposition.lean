import Canon.Casson.Morita.Proofs.JohnsonKernel.KernelTheorem
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.Assembly
import Canon.FiniteTypeFoundations.MoritaCore.Statements

/-!
# Morita's decomposition of the Casson invariant: proof

On the Johnson kernel the Casson invariant of the reglued spheres is one twenty-fourth of the core
plus a function of the second Johnson homomorphism.

## Main results

* `FiniteTypeFoundations.exists_secondJohnson_decomposition_cassonInvariant_proved`.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

/-- **Morita's decomposition of the Casson invariant**, proved.

Route: Casson's invariant is `Casson.existsUnique_invariant_proved`.  Johnson's theorem that
separating twists generate the Johnson kernel is
`FiniteTypeFoundations.separatingTwistSubgroup_eq_johnsonFiltration`; departure: it is proved
algebraically on the automorphisms fixing the surface word
(`FiniteTypeFoundations.JohnsonKernel.secondTrivial_le_normalClosure`), carried
over by `FiniteTypeFoundations.MoritaCore.bijective_frameHom`.  The extension of `τ₁` and the core
are those of the word model (`FiniteTypeFoundations.exists_isExtendedJohnsonHomomorphism`,
`FiniteTypeFoundations.rationalCore_clauses`).  The core is unique as the mapping class group has no
homomorphism to `ℚ` but zero (`FiniteTypeFoundations.MoritaCore.IsCoreFun.unique`; Morita uses that
the group is perfect).  That the contraction cocycle cancels three times
Meyer's cocycle is `FiniteTypeFoundations.MoritaCore.exists_isCoreFun`, from the second cohomology
of the closed mapping class group and Meyer's class there
(`Surface.ClosedOriented.exists_generator_meyerCocycle`).  The value `-4 n (n - 1)` of the core at a
twist is `FiniteTypeFoundations.MoritaCore.core_eq_of_conj_handleTwist`, that of `q̄ ∘ τ₂` is
`FiniteTypeFoundations.moritaQuotient_conj_handleTwist`, and the Casson invariant is a
homomorphism by surgery on the knot of a twist
(`FiniteTypeFoundations.Regluing.exists_monoidHom_cassonInvariant`), whose jump is read from the
Seifert form of a side of the curve (`FiniteTypeFoundations.exists_twistModel_handleTwist`).  As in
Morita's proof the two sides are compared on the generators
(`FiniteTypeFoundations.exists_moritaQuotient_add_core`). -/
theorem exists_secondJohnson_decomposition_cassonInvariant_proved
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
  decomposition_of_generation hS hg hx₀ hH he fun N hN h θ hθ =>
    haveI := hN
    Subgroup.normalClosure_le_normal (JohnsonKernel.blockTwists_subset_of_handleTwist N h)
      (JohnsonKernel.secondTrivial_le_normalClosure (by omega) hθ)

end FiniteTypeFoundations

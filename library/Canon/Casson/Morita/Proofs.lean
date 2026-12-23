/-
The proof of Morita's theorem that the Casson invariant restricts to a homomorphism.
-/
import Canon.Casson.Morita.Statements
import Canon.Casson.Morita.Proofs.JohnsonKernel.KernelTheorem
import Canon.Casson.Morita.Proofs.JohnsonKernel.Reduction
import Canon.Casson.Morita.Proofs.Regluing.Homomorphism

/-!
# The Casson invariant on the separating twists: proof
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Surface

/-- **Morita's theorem: the Casson invariant restricts to a homomorphism.**

Route: the source quotes the theorem from Morita. Following a class by a separating twist is a
surgery with coefficient `±1` on a knot,
`FiniteTypeFoundations.Regluing.exists_surgery_of_isMappingClassRegluing`, so that the surgery
formula of Casson's invariant (`Casson.existsUnique_invariant_proved`) gives the jump at the twist,
`FiniteTypeFoundations.Regluing.casson_jump`. It does not depend on the class before the twist,
since the Alexander polynomial of the knot does not,
`FiniteTypeFoundations.Regluing.IsRegluingData.isNormalizedAlexanderPolynomial_knot`; this gives
the homomorphism, `FiniteTypeFoundations.Regluing.regluing_clauses`. The Johnson homomorphism
exists uniquely, `FiniteTypeFoundations.JohnsonKernel.existsUnique_isJohnsonHomomorphism`, and
kills the separating twists. Departures: the Alexander polynomial is compared by the Alexander
module of the cut complement, without a Seifert matrix; and Johnson's theorem that the twists
generate the kernel has another proof: read as automorphisms of the free fundamental group fixing
the boundary word (`MoritaCore.bijective_frameHom`), the automorphisms trivial modulo the third
term of the lower central series are products of twists of blocks of handles
(`FiniteTypeFoundations.JohnsonKernel.secondTrivial_le_normalClosure`). -/
theorem exists_monoidHom_cassonInvariant_separatingTwistSubgroup_proved
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : IsOfType S g 1 0) (hg : 1 ≤ g)
    (oM : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (he : Topology.IsEmbedding e) (he' : Set.range e ⊆ H₁ ∩ H₂) :
    separatingTwistSubgroup o ≤ torelliGroup o ∧
    (2 ≤ g → ∀ (x₀ : S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S),
      (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
      ∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ →
        τ.ker.map (torelliGroup o).subtype = separatingTwistSubgroup o) ∧
    (∀ φ ∈ separatingTwistSubgroup o,
      ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
        (oN : Manifold.Orientation (𝓡 3) N), IsMappingClassRegluing o oM H₁ H₂ e φ oN) ∧
    (∀ φ ∈ separatingTwistSubgroup o,
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N),
      IsMappingClassRegluing o oM H₁ H₂ e φ oN →
        Manifold3.IsIntegralHomologySphere (𝓡 3) N ∧
        ∀ (N' : Type) [TopologicalSpace N'] [T2Space N']
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
          (oN' : Manifold.Orientation (𝓡 3) N'),
          IsMappingClassRegluing o oM H₁ H₂ e φ oN' → oN.Diffeomorphic oN') ∧
    (∃ lam, Casson.IsCassonInvariant lam) ∧
    ∀ lam, Casson.IsCassonInvariant lam →
      ∃ L : separatingTwistSubgroup o →* Multiplicative ℤ,
        ∀ (φ : separatingTwistSubgroup o) (N : Type) [TopologicalSpace N] [T2Space N]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
          (oN : Manifold.Orientation (𝓡 3) N)
          (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N),
          IsMappingClassRegluing o oM H₁ H₂ e (φ : Mod o (∅ : Set S)) oN →
            Multiplicative.toAdd (L φ) = lam N oN hN := by
  obtain ⟨hle, h⟩ :=
    FiniteTypeFoundations.Regluing.regluing_clauses (o := o) (oM := oM) hH he he' hS
  refine ⟨hle, fun hg2 x₀ hx₀ =>
    ⟨FiniteTypeFoundations.JohnsonKernel.existsUnique_isJohnsonHomomorphism hS hg hx₀,
      fun τ hτ => FiniteTypeFoundations.JohnsonKernel.map_ker_eq_separatingTwistSubgroup hS hg2
        hx₀ hτ fun N hN htw θ hθ => ?_⟩, h⟩
  have := hN
  exact Subgroup.normalClosure_le_normal
    (FiniteTypeFoundations.JohnsonKernel.blockTwists_subset_of_handleTwist N htw)
    (FiniteTypeFoundations.JohnsonKernel.secondTrivial_le_normalClosure hg2 hθ)

end Surface

end

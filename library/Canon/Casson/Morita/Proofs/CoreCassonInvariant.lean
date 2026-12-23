/-
Morita's core of the Casson invariant: the proof.
-/
import Canon.Casson.Morita.Proofs.Core.BorderedHalf
import Canon.Casson.Morita.Proofs.Core.ClosedHalf
import Canon.Casson.Morita.Proofs.JohnsonKernel.KernelTheorem
import Canon.Casson.Morita.Statements

/-!
# Morita's core of the Casson invariant

The two halves of the theorem: a surface with one boundary circle, where the mapping classes are
the stabiliser of the surface word, and the closed surface, where they are its quotient by the
automorphisms inner modulo the word.

## Main results

* `Surface.morita_coreCassonInvariant_proved`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Surface

open FiniteTypeFoundations

/-- **Morita's core of the Casson invariant.**

Route: mapping classes of a surface with one boundary circle are the automorphisms of the free
group fixing the surface word (Dehn, Nielsen and Baer,
`FiniteTypeFoundations.MoritaCore.bijective_frameHom`), and Morita's crossed homomorphism is the
explicit one of the word model, which agrees with the contracted Johnson homomorphism
(`FiniteTypeFoundations.MoritaCore.bordered_core`). That Meyer's cocycle is four times a generator
of the second cohomology of the closed mapping class group (Harer, Meyer) is
`Surface.ClosedOriented.exists_generator_meyerCocycle`; the chain and lantern relations of genus
three (`FiniteTypeFoundations.MoritaCore.genusThree_core`) give the coefficient three of the
coboundary (`FiniteTypeFoundations.MoritaCore.exists_isCoreFun`). The function is unique as the
stabiliser has no rational homomorphism (`FiniteTypeFoundations.MoritaCore.IsCoreFun.unique`) and
integral as it is perfect from genus three on
(`FiniteTypeFoundations.MoritaCore.IsCoreFun.exists_int`). Johnson's theorem that the separating
twists generate the kernel is `FiniteTypeFoundations.JohnsonKernel.secondTrivial_le_normalClosure`,
from the injectivity of Johnson's value on the stabiliser modulo the twists of blocks and the inner
automorphisms; the invariant homomorphisms of the closed surface are fixed by the lantern relation
(`FiniteTypeFoundations.MoritaCore.invariant_blockTwist`).
Departures: the value of the core on the twists is computed from the relations of genus three and
an explicit element of the third term shows that it is not zero there, in place of Morita's
computation with homology spheres; the Casson invariant is not used. -/
theorem morita_coreCassonInvariant_proved (g : ℕ) (hg : 2 ≤ g) :
    (∀ (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S), IsOfType S g 1 0 →
      ∀ (x₀ : S) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S),
      (∃! Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q) ∧
      (∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), IsSymplecticBasis o b) ∧
      (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
      ∀ Q b τ, ∀ (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
        (hb : IsSymplecticBasis o (g := g) b), IsJohnsonHomomorphism o x₀ hx₀ τ →
        (∃ k : groupCohomology.cocycles₁
            (Rep.of ((HomeoMod.homologyAction o).comp (Mod.toHomeoMod o ∅))),
          ∀ φ : torelliGroup o, k (φ : Mod o (∅ : Set S)) =
            exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) ∧
        ∀ k : groupCohomology.cocycles₁
            (Rep.of ((HomeoMod.homologyAction o).comp (Mod.toHomeoMod o ∅))),
          (∀ φ : torelliGroup o, k (φ : Mod o (∅ : Set S)) =
            exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) →
          (fun p : Mod o (∅ : Set S) × Mod o (∅ : Set S) => Q (k p.1⁻¹) (k p.2)) ∈
            groupCohomology.cocycles₂ (Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ) ∧
          ∃ d : Mod o (∅ : Set S) → ℚ,
            (∀ φ ψ, d φ + d ψ - d (φ * ψ) = coreCocycle o hQ hb k (φ, ψ)) ∧
            (∀ d' : Mod o (∅ : Set S) → ℚ,
              (∀ φ ψ, d' φ + d' ψ - d' (φ * ψ) = coreCocycle o hQ hb k (φ, ψ)) → d' = d) ∧
            (∃ f : τ.ker.map (torelliGroup o).subtype →* Multiplicative ℤ,
              ∀ φ, d φ.1 = (Multiplicative.toAdd (f φ) : ℤ)) ∧
            johnsonFiltration o x₀ hx₀ 3 ≤ τ.ker.map (torelliGroup o).subtype ∧
            (∃ φ ∈ johnsonFiltration o x₀ hx₀ 3, d φ ≠ 0) ∧
            (∀ φ ∈ (torelliGroup o).lowerCentralSeries 2, d φ = 0) ∧
            (torelliGroup o).lowerCentralSeries 2 ≤ johnsonFiltration o x₀ hx₀ 3 ∧
            ((torelliGroup o).lowerCentralSeries 2).relIndex
              (johnsonFiltration o x₀ hx₀ 3) = 0) ∧
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
      [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S), IsOfType S g 0 0 →
      ∀ x₀ : S,
      (separatingTwistSubgroup o).Normal ∧
      (∃ f₀ : separatingTwistSubgroup o →* Multiplicative ℤ, f₀ ≠ 1 ∧
        (separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) = Subgroup.zpowers f₀) ∧
      ∃ d₁ ∈ (separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ),
        (∀ f ∈ (separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ),
          ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = d₁ ^ n) ∧
        (∃ C : ℤ, C ≠ 0 ∧ ∀ (h : ℕ) (c : Set S) (a : separatingTwistSubgroup o), h ≤ g →
          IsSeparatingCurveOfType c h (g - h) → IsPositiveDehnTwist o ∅ c a →
          Multiplicative.toAdd (d₁ a) = C * (h * (g - h) : ℕ)) ∧
        (∀ (f : separatingTwistSubgroup o →* Multiplicative ℤ) (C : ℚ),
          (∀ (h : ℕ) (c : Set S) (a : separatingTwistSubgroup o), h ≤ g →
            IsSeparatingCurveOfType c h (g - h) → IsPositiveDehnTwist o ∅ c a →
            ((Multiplicative.toAdd (f a) : ℤ) : ℚ) = C * (h * (g - h) : ℕ)) →
          ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = d₁ ^ n) ∧
        outerJohnsonFiltration o x₀ 3 ≤ separatingTwistSubgroup o ∧
        (∃ a : separatingTwistSubgroup o,
          (a : Mod o (∅ : Set S)) ∈ outerJohnsonFiltration o x₀ 3 ∧ d₁ a ≠ 1) ∧
        (∀ a : separatingTwistSubgroup o,
          (a : Mod o (∅ : Set S)) ∈ (torelliGroup o).lowerCentralSeries 2 → d₁ a = 1) ∧
        (torelliGroup o).lowerCentralSeries 2 ≤ outerJohnsonFiltration o x₀ 3 ∧
        ((torelliGroup o).lowerCentralSeries 2).relIndex (outerJohnsonFiltration o x₀ 3) = 0 :=
  ⟨fun _ _ _ _ _ _ hS _ hx₀ => MoritaCore.bordered_coreCassonInvariant hS hg hx₀,
    fun _ _ _ _ _ o hX x₀ => MoritaCore.closed_coreCassonInvariant hg
      (JohnsonKernel.secondTrivial_le_normalClosure hg) o hX x₀⟩

end Surface

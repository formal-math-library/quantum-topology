/-
The crossing formula and Goldman's Poisson bracket on the SL₂(ℂ) characters of a surface.
-/
import Canon.CharacterVariety.GoldmanBracket
import Canon.CharacterVariety.GoldmanBracket.Pointwise
import Canon.Goldman.AbsolutelyIrreducible
import Canon.Surface.Basic
import Mathlib.RingTheory.Smooth.Locus

/-!
# The crossing formula is Goldman's bracket

For a closed oriented surface of genus at least two, a Poisson structure on the invariant regular
functions of the representations in `SL₂(ℂ)` satisfies the crossing formula for trace functions
exactly when it is Goldman's Poisson bracket at every irreducible representation.
-/

open AlgebraicSet CharacterVariety FundamentalGroup Goldman groupCohomology Matrix
open LieAlgebra.SpecialLinear
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- **The crossing formula characterises Goldman's Poisson bracket.**  Let `S` be a closed oriented
surface of genus at least two and `c ≠ 0`.  The form `B(X, Y) = c tr (X Y)` on `sl₂(ℂ)` is
nondegenerate and invariant.  At an irreducible representation `ρ` of `π₁(S)` in `SL₂(ℂ)`:

* the variety of representations is smooth and its tangent vectors are the 1-cocycles, by their
  first variation; those tangent to the conjugation orbit are the coboundaries, and the tangent
  space of the orbit space, with the invariant functions as its regular functions, is `H¹`;
* exactly one form on `H¹` is Goldman's, it is nondegenerate, and an invariant function, whose
  derivative vanishes on coboundaries, has exactly one differential on `H¹` and one Hamiltonian
  vector;
* Goldman's bracket is a derivation, and for the trace functions of two curves in general position
  it is the sum over their crossings.

Trace functions generate the invariant ring and irreducible representations are Zariski dense.  A
Poisson structure on the invariant ring satisfies the crossing formula if and only if it is
Goldman's bracket at all irreducible representations, and there is exactly one such structure.

Catalogue: qt-thm-w-std-bridge-1-20-is-goldman-bracket
First proved or stated (we believe): Goldman (1986), Invariant functions on Lie groups and Hamiltonian flows of surface group representations. -/
theorem isGoldmanBracket_iff_isBracketAt {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (x : S) {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) {c : ℂ} (hc : c ≠ 0) :
    let B : LinearMap.BilinForm ℂ (sl (Fin 2) ℂ) := c • LieModule.traceForm ℂ _ (Fin 2 → ℂ)
    let R := coordinateRing (FundamentalGroup S x)
    B.Nondegenerate ∧ (∀ A X Y, B (adjoint A X) (adjoint A Y) = B X Y) ∧
    (∀ ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ,
      IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ) →
        (∃ _ : (vanishingIdeal R {ρ}).IsPrime, Algebra.IsSmoothAt ℂ (vanishingIdeal R {ρ})) ∧
        Function.Bijective (firstVariation ρ) ∧
        (∀ D, D.1 ∈ tangentSpace R (Set.range fun A => (MulAut.conj A).toMonoidHom.comp ρ) ρ ↔
          (firstVariation ρ D).1 ∈ coboundaries₁ (Rep.of (adjoint.comp ρ))) ∧
        (∃ Θ : H1 (Rep.of (adjoint.comp ρ)) ≃ₗ[ℂ] tangentSpace (invariantRing _) Set.univ ρ,
          ∀ D f (F : R), F.1 = f.1 → (Θ (H1π _ (firstVariation ρ D))).1 f = D.1 F) ∧
        (∃ Ω, (∀ Ω', IsGoldmanForm o x (A := Rep.of (adjoint.comp ρ)) B Ω' ↔ Ω' = Ω) ∧
          Ω.Nondegenerate ∧
          ∀ f, ∃ L, (∀ L', IsDifferential ρ f L' ↔ L' = L) ∧ ∃! H, ∀ y, Ω H y = L y) ∧
        (∀ f h k p q, IsBracketAt o x c ρ f k p → IsBracketAt o x c ρ h k q →
          IsBracketAt o x c ρ (f * h) k (f.1 ρ * q + h.1 ρ * p)) ∧
        ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, MeetsInGeneralPosition α β →
          ∀ γα γβ : FundamentalGroup S x,
            RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
            RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ →
            ∀ g : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x,
              (∀ st, RepresentsLoop (g st) (productLoop α β st.1.1 st.1.2 st.2)) →
              ∀ a b : invariantRing (FundamentalGroup S x),
                (∀ σ, a.1 σ = Matrix.trace (σ γα).1) → (∀ σ, b.1 σ = Matrix.trace (σ γβ).1) →
                IsBracketAt o x c ρ a b (c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
                  (Matrix.trace (ρ (g st)).1 -
                    1 / 2 * (Matrix.trace (ρ γα).1 * Matrix.trace (ρ γβ).1)))) ∧
    traceAlgebra SpecialLinearGroup.coeMonoidHom (FundamentalGroup S x) = invariantRing _ ∧
    @Dense _ (zariskiTopology R) {ρ | IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ)} ∧
    (∀ P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x)),
      IsGoldmanBracket o x c P ↔ ∀ a b ρ,
        IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ) →
          IsBracketAt o x c ρ a b ((P.bracket a b).1 ρ)) ∧
    ∃! P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x)), IsGoldmanBracket o x c P :=
  sorry

end ComparisonTheorems.GoldmanBracket

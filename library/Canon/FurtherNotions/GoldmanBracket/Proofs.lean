/-
Proof that the crossing formula characterises Goldman's Poisson bracket.
-/
import Canon.FurtherNotions.GoldmanBracket.Statements
import Canon.CharacterVariety.GoldmanBracket.Pointwise.Proofs.OrbitSpace
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.AbsolutelyIrreducible
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.FirstVariation
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.PoissonStructure
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Density
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.SmoothPoint

/-!
# The crossing formula is Goldman's bracket: proof

## Main results

* `ComparisonTheorems.GoldmanBracket.isGoldmanBracket_iff_isBracketAt_proved`.
-/

open AlgebraicSet CharacterVariety FundamentalGroup Goldman groupCohomology Matrix
open LieAlgebra.SpecialLinear
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- The crossing formula characterises Goldman's Poisson bracket.

Route: Goldman's product formula for trace functions, with the variation `c⁻¹ (A - ½ tr A)` of the
trace, is `exists_traceHamiltonian`: the crossing cocycle of the second curve, made trace-free, is
dual to the derivative of its trace function.  Smoothness at irreducible representations is
`isSmoothAt_vanishingIdeal`, and the tangent spaces are `firstVariation_surjective`,
`mem_tangentSpace_orbit_iff` and `exists_equiv_tangentSpace_invariantRing`.  Duality on the surface
is `exists_isGoldmanForm`.  Trace functions generate the invariant ring by
`traceAlgebra_eq_invariantRing`, and irreducible representations are dense by
`eq_zero_of_forall_irreducible`; with both, `isGoldmanBracket_iff_of_isBracketAt` compares the
brackets.  Departures: the product formula is proved for trace functions only, and the Poisson
structure with the crossing formula exists because the skein algebra induces it
(`existsUnique_isGoldmanBracket`). -/
theorem isGoldmanBracket_iff_isBracketAt_proved {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (x : S) {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) {c : ℂ} (hc : c ≠ 0) :
    let B : LinearMap.BilinForm ℂ (sl (Fin 2) ℂ) :=
      c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)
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
    ∃! P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x)), IsGoldmanBracket o x c P := by
  intro B R
  have hg1 : 1 ≤ g := one_le_two.trans hg
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  replace e := (MulEquiv.inv' (FundamentalGroup S x)).trans e
  have hI := fun ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ =>
    isAbsolutelyIrreducible_toGL_iff ρ
  have hV : ∀ ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ,
      IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ) →
        Function.Bijective (firstVariation ρ) := fun ρ hρ =>
    ⟨firstVariation_injective ρ, firstVariation_surjective e fun X hX =>
      exists_smul_one_of_commute ((hI ρ).1 hρ) hX⟩
  have hdense : ∀ f ∈ R, (∀ ρ ∈ {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ |
      IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ)}, f ρ = 0) → f = 0 :=
    fun f hf h => eq_zero_of_forall_irreducible_fundamentalGroup hS hg x hf fun ρ hρ =>
      h ρ ((hI ρ).2 hρ)
  exact ⟨nondegenerate_smul_traceForm hc, smul_traceForm_adjoint c, fun ρ hρ =>
    ⟨isSmoothAt_vanishingIdeal (surfaceRelator_eq_relator g ▸ e) hg ((hI ρ).1 hρ), hV ρ hρ,
      mem_tangentSpace_orbit_iff ((hI ρ).1 hρ),
      exists_equiv_tangentSpace_invariantRing ((hI ρ).1 hρ) (hV ρ hρ).2,
      exists_isGoldmanForm_isDifferential o hS hg1 hc (hV ρ hρ),
      fun f h k p q hp hq => isBracketAt_mul o hS hg1 hc hρ (hV ρ hρ) hp hq,
      fun α β hαβ γα γβ hα hβ e he a b ha hb =>
        isBracketAt_trace o hS hg1 hc hρ (hV ρ hρ) hαβ hα hβ he ha hb⟩,
    traceAlgebra_eq_invariantRing, dense_of_forall_eq_zero hdense,
    isGoldmanBracket_iff_of_isBracketAt o hS hg1 hc hdense (fun _ => id) hV,
    existsUnique_isGoldmanBracket o x c⟩

end ComparisonTheorems.GoldmanBracket

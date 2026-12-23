/-
The LMO functor exists.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Assembly
import Canon.FiniteTypeFoundations.LMOFunctor.Statements
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwistedCircleValue

/-!
# The LMO functor: proof

The values of the normalised invariant form the functor for every rational group-like associator,
and such associators exist.

## Main results

* `FiniteTypeFoundations.exists_lmoFunctor_proved`
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory
open scoped Manifold

/-- The LMO functor exists.

Route: associators: `exists_isAssociator_isGroupLike_rat`. Kirby's theorem:
`RelativeKirby.eqvGen_tangleMove_of_presents`, with the moves of Fenn and Rourke relative to the
ends and the integral of an encircled cable (`integratesTwistedCircle`) instead of handle slides.
The functoriality lemma: `isLMOValue_comp`, with integration by iteration
(`gaussianIntegralAlong_iterate`) and the signature (`CompositeKernel.signatureFactor_composite`).
Linking matrices: `readsLinking`; `T_g`: `TKernel.tGenus_mem_topSubstantial`,
`FiniteTypeFoundations.sPart_tGenus`. Tensor products: `map_tensorHom_of_isLMOValue`. Identities:
`isLMOValue_identity`; departure: an idempotent with trivial strut part is the identity by the
filtration (`TsA.eq_id_of_comp_self`), without group-likeness and the formula for the composition
by the star product.
The closed case: `closed_input`, with `integral_eq_of_homeomorph`: the Århus integral of the
capped manifold does not depend on the link, by the same moves. -/
theorem exists_lmoFunctor_proved :
    (∃ Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3),
      StrandChord.IsAssociator ℚ Φ ∧ StrandChord.IsGroupLike Φ) ∧
    ∀ Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3),
      StrandChord.IsAssociator ℚ Φ → StrandChord.IsGroupLike Φ →
      ∃ (F : LCobQ ⥤ TsACat ℚ)
        (hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit))
        (hT : ∀ a b : LCobQ, F.obj (LCobQ.tensor a b) = F.obj a ⊗ F.obj b),
        (∀ (w v : LCobQ) (M : w ⟶ v)
            (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
              (NonAssocWord.length (v : NonAssocWord Unit))),
          IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
            F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm) ∧
        (∀ (a a' b b' : LCobQ) (u : a ⟶ a') (v : b ⟶ b'),
          F.map (LCobQ.tensorHom u v) =
            eqToHom (hT a b) ≫ (F.map u ⊗ₘ F.map v) ≫ eqToHom (hT a' b').symm) ∧
        ∀ (M : @Quiver.Hom LCobQ _ (1 : NonAssocWord Unit) (1 : NonAssocWord Unit))
          (M₀ : Cobordism 0 0),
          Quot.mk _ M₀ = Subtype.val (M : LagrangianClass 0 0) →
          (∃ N, M₀.IsCappedBy N) ∧
          ∀ N : BordismB.ClosedOrientedManifold 3, M₀.IsCappedBy N →
            Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
            ∃ (z : topSubstantial ℚ 0 0) (y : Jacobi.Space.Completed ℚ),
              IsLMOValue Φ 1 1 (Subtype.val M) z ∧ z.1 = JacobiSeries.ofClosed _ y ∧
              ∀ x : Jacobi.Space.Completed ℂ, Aarhus.IsValue N x ↔
                x = Jacobi.Space.Completed.baseChange (algebraMap ℚ ℂ) y :=
  ⟨exists_isAssociator_isGroupLike_rat,
    fun _ hΦ hG => exists_lmoFunctor_of_integrates hΦ hG fun _ hε =>
      integratesTwistedCircle hΦ hG hε⟩

end FiniteTypeFoundations

end

/-
The normalised LMO invariant is a tensor-preserving functor.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Functor
import Canon.FurtherTheorems.LMOFunctor.Statements

/-!
# The normalised LMO invariant is a functor: proof

The functor that the LMO theorem of the library provides has the normalised invariants as its
values, so it is the one that is asked for.

## Main results

* `FurtherTheorems.LMOFunctor.exists_functor_isLMOValue_iff_proved`
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open CategoryTheory MonoidalCategory FiniteTypeFoundations

/-- **The normalised LMO invariant is a tensor-preserving functor.**

Route: composition (the functoriality lemma): `isLMOValue_comp`. Tensor products:
`map_tensorHom_of_isLMOValue`. Identities: `isLMOValue_identity`; departure: an idempotent with
trivial strut part is the identity by the filtration, so that no invariant need be group-like.
Associators: `exists_isAssociator_isGroupLike_rat`. All four are assembled in
`exists_lmoFunctor_proved`. -/
theorem exists_functor_isLMOValue_iff_proved :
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
        F.obj (1 : NonAssocWord Unit) = 𝟙_ (TsACat ℚ) ∧
        ∀ (a a' b b' : LCobQ) (u : a ⟶ a') (v : b ⟶ b'),
          F.map (LCobQ.tensorHom u v) =
            eqToHom (hT a b) ≫ (F.map u ⊗ₘ F.map v) ≫ eqToHom (hT a' b').symm := by
  refine ⟨exists_lmoFunctor_proved.1, fun Φ hΦ hG => ?_⟩
  obtain ⟨F, hF, hT, hval, htensor, -⟩ := exists_lmoFunctor_proved.2 Φ hΦ hG
  exact ⟨F, hF, hT, hval, hF (1 : NonAssocWord Unit), htensor⟩

end FurtherTheorems.LMOFunctor

end

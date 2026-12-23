/-
The statement that the normalised LMO invariant is a tensor-preserving functor, after
Cheptea–Habiro–Massuyeau, A functorial LMO invariant for Lagrangian cobordisms, Theorem 4.13.
-/
import Canon.FiniteTypeFoundations.Cobordism.Parenthesized
import Canon.FiniteTypeFoundations.JacobiCategory.Category
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Kontsevich.Combinatorial.Associator

/-!
# The normalised LMO invariant is a functor: statement
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open CategoryTheory MonoidalCategory FiniteTypeFoundations

/-- **The normalised LMO invariant is a tensor-preserving functor.**  For a Drinfeld associator with
rational coefficients, and such exist, the assignment of the normalised LMO invariant
`Z̃(M) = χ⁻¹ Z(M) ∘ T_g` to each Lagrangian q-cobordism `M` is a functor `F` from Lagrangian
q-cobordisms to top-substantial Jacobi diagrams: every morphism has exactly one invariant, which is
its image under `F`.  The functor sends a word to its length, the empty word to the unit object, and
tensor products of words and of morphisms to tensor products.

Catalogue: qt-thm-w-part-lmo-functor-homology-cylinders-1
Convention: the associator that the invariant depends on is rational and group-like. -/
theorem exists_functor_isLMOValue_iff :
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
            eqToHom (hT a b) ≫ (F.map u ⊗ₘ F.map v) ≫ eqToHom (hT a' b').symm :=
  sorry

end FurtherTheorems.LMOFunctor

end

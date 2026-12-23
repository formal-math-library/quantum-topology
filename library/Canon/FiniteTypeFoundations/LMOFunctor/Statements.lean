/-
The statement that the normalised LMO invariant is a tensor-preserving functor, after
Cheptea–Habiro–Massuyeau, A functorial LMO invariant for Lagrangian cobordisms, Theorem 4.13.
-/
import Canon.Aarhus.Integral
import Canon.FiniteTypeFoundations.Cobordism.Parenthesized
import Canon.FiniteTypeFoundations.JacobiCategory.Category
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.FiniteTypeFoundations.LMOFunctor.Closed
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Jacobi.BaseChange
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Manifold3.HomologySphere

/-!
# The LMO functor: statement
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory
open scoped Manifold

/-- **The LMO functor of Cheptea, Habiro and Massuyeau.**  Drinfeld associators with rational
coefficients exist, and for each of them the normalised LMO invariant `Z̃(M) = χ⁻¹ Z(M) ∘ T_g` is
a functor `Z̃` from Lagrangian q-cobordisms to top-substantial Jacobi diagrams: every morphism has
exactly one value, and (1) a word goes to its length, (2) tensor products go to tensor products,
(3) a morphism from `∅` to `∅` can be capped with a ball to a closed oriented manifold, every
such manifold is an integral homology sphere, and the value of the morphism is its LMO invariant
in the Århus normalisation.

Catalogue: qt-thm-w-the-lmo-functor-on-lagrangian-cobordisms-cheptea
Convention: the associator is rational and group-like; the Århus integral has complex coefficients, is 1 on the 3-sphere, and is compared through the extension of coefficients from the rational numbers.
First proved or stated (we believe): Cheptea–Habiro–Massuyeau (2007), A functorial LMO invariant for Lagrangian cobordisms; Drinfeld (1990), On quasitriangular quasi-Hopf algebras and on a group that is closely connected with Gal(Q̄/Q) [existence of a rational associator]. -/
theorem exists_lmoFunctor :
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
  sorry

end FiniteTypeFoundations

end

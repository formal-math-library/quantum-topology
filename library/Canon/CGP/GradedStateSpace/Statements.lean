/-
Monoidality of the graded theory of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.CGP.CobordismFunctor
import Canon.CGP.GradedStateSpace

/-!
# Monoidality of the graded vector spaces of decorated surfaces

The statement that the graded vector spaces `𝕍(Σ)` of decorated surfaces, with the maps of
decorated cobordisms, form a monoidal functor from the category of decorated cobordisms to
graded vector spaces, with the product `P^⊔` given by the pants and the unit `u_0` given by the
unit ball.
-/

open scoped TensorProduct
open BordismB CategoryTheory MonoidalCategory

namespace CGP

/-- **Monoidality of the graded theory** (Blanchet, Costantino, Geer, Patureau-Mirand,
Corollary 5.5, with Theorem 5.4).  At a level `r ≥ 2` which is odd or twice an odd number, the
graded vector spaces `𝕍(Σ)` are finite dimensional, and there are maps `𝕍(M)` of decorated
cobordisms, products `P^⊔ : 𝕍(Σ) ⊗ 𝕍(Σ') ≅ 𝕍(Σ ⊔ Σ')` and a unit `u_0 : ℂ ≅ 𝕍(∅)`, all
isomorphisms of graded vector spaces where stated, such that:

* `𝕍(M)` acts in the degree `m` by `V(M ⊔ Id)`;
* `P^⊔` is the sum of the maps `P^⊔_{(m,n)}`, and `u_0` is the unit map;
* `𝕍`, with the coherence maps `P^⊔` and `u_0`, is a monoidal functor from the category `Cob` of
  decorated cobordisms to the graded vector spaces: `𝕍` is a functor, `P^⊔` is natural, and the
  associativity condition and the left and right unit conditions hold;
* `P^⊔` carries `𝕍_k(Σ) ⊗ 𝕍_{k'}(Σ')` onto `𝕍_{(k,k')}(Σ ⊔ Σ')` for all multidegrees.

Catalogue: qt-cor-is-a-monoidal-functor-from-cob-to-graded-vector-spaces
First proved or stated (we believe): Blanchet, Costantino, Geer, Patureau-Mirand (2016), Non-semi-simple TQFTs, Reidemeister torsion and Kashaev's invariants. -/
theorem exists_monoidal_gradedStateSpace {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ∃ (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
        (GradedStateSpace S ⟶ GradedStateSpace T))
      (P : ∀ S T : DecoratedSurface r,
        GradedStateSpace S ⊗ GradedStateSpace T ≅ GradedStateSpace (S.sum T))
      (u₀ : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
        GradedStateSpace (DecoratedSurface.empty r)),
      (∀ S : DecoratedSurface r,
        GradedObject.isFiniteDimensional ℤ (ULift.{1} ℂ) (GradedStateSpace S)) ∧
      (∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T), IsGradedStateMap M (map M)) ∧
      (∀ S T : DecoratedSurface r, IsTensorMap S T (P S T).hom) ∧
      IsUnitMap u₀.hom ∧
      IsMonoidalCobordismFunctor GradedStateSpace map P u₀ ∧
      ∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
        (k' : Fin T.numComponentsB → ℤ) (d : ℤ) (h : ∑ i, k i + ∑ i, k' i = d)
        (h' : ∑ i, Fin.append k k' i = d),
        Submodule.span ℂ
            {z : StateSpace r ((S.sum T).sum (sphere r (-d))) |
              ∃ x ∈ gradedMultidegreePart S k (∑ i, k i) rfl,
              ∃ y ∈ gradedMultidegreePart T k' (∑ i, k' i) rfl,
                (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T)
                  (∑ i, k i) (∑ i, k' i) d h ≫ (P S T).hom d).hom (x ⊗ₜ[ULift.{1} ℂ] y) = z} =
          gradedMultidegreePart (S.sum T) (Fin.append k k') d h' :=
  sorry

end CGP

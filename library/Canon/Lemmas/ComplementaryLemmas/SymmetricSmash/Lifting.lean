import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Elements

/-!
# Trivial fibrations of symmetric spectra

Two classes of morphisms of symmetric spectra of simplicial sets: those whose levels are trivial
fibrations of simplicial sets, and those whose levels are trivial fibrations of simplicial sets
with an action of the symmetric group.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.levelTrivialFibrations`
* `ComplementaryLemmas.SymmetricSmash.equivariantTrivialFibrations`
-/

universe u

open CategoryTheory Simplicial
open SSet.SymmetricSpectrum

namespace ComplementaryLemmas.SymmetricSmash

/-- The morphisms whose levels are trivial fibrations: they lift against all monomorphisms of
simplicial sets. -/
def levelTrivialFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ p =>
  ∀ n, (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app n)

/-- The morphisms whose levels `n` lift equivariantly against all equivariant monomorphisms of
simplicial sets with an action of the permutations of `n` letters. -/
def equivariantTrivialFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} := fun Z Q p =>
  ∀ (n : ℕ) ⦃K L : SSet.{u}⦄ (ρ : Equiv.Perm (Fin n) →* Aut K) (τ : Equiv.Perm (Fin n) →* Aut L)
    (j : K ⟶ L) [Mono j] (f : K ⟶ Z.X n) (g : L ⟶ Q.X n),
    (∀ γ, (ρ γ).hom ≫ j = j ≫ (τ γ).hom) → (∀ γ, (ρ γ).hom ≫ f = f ≫ (Z.act n γ).hom) →
    (∀ γ, (τ γ).hom ≫ g = g ≫ (Q.act n γ).hom) → f ≫ p.app n = j ≫ g →
    ∃ h : L ⟶ Z.X n, (∀ γ, (τ γ).hom ≫ h = h ≫ (Z.act n γ).hom) ∧ j ≫ h = f ∧ h ≫ p.app n = g

end ComplementaryLemmas.SymmetricSmash

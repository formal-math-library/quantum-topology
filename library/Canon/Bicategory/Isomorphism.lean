/-
Isomorphisms of 2-categories.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Isomorphisms of 2-categories

Two 2-categories are isomorphic when there is a strict 2-functor between them that is bijective
on objects, on 1-morphisms and on 2-morphisms. For bicategories the strict 2-functors are
Mathlib's strict pseudofunctors, which preserve the identities and the composition of
1-morphisms as equalities.

* `CategoryTheory.StrictPseudofunctor.IsIsomorphism Φ`: the strict pseudofunctor `Φ` is an
  isomorphism.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- An isomorphism of 2-categories: a strict 2-functor `Φ`, here a strict pseudofunctor between
bicategories, that is bijective on the objects, bijective on the 1-morphisms between any two
objects, and bijective on the 2-morphisms between any two parallel 1-morphisms. These are the
strict 2-functors with an inverse strict 2-functor
(`CategoryTheory.StrictPseudofunctor.isIsomorphism_iff_exists_inverse`).

See more: standard textbooks -/
def IsIsomorphism (Φ : StrictPseudofunctor B C) : Prop :=
  Function.Bijective Φ.obj ∧
    (∀ a b : B, Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b))) ∧
    ∀ (a b : B) (f g : a ⟶ b), Function.Bijective (Φ.map₂ : (f ⟶ g) → (Φ.map f ⟶ Φ.map g))

end CategoryTheory.StrictPseudofunctor

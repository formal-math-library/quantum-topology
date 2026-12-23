/-
The one-object bicategory of abelian groups under the direct product: its object is simple.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.AbProductDeloop

/-!
# The object of the bicategory of abelian groups under the direct product is simple

In the bicategory with one object whose 1-morphisms are the abelian groups, composed by the
direct product, the identity 1-morphism is the zero group, which is a zero object of the
category of abelian groups.  The object is nevertheless not a zero object of the bicategory, as
its category of 1-endomorphisms is the category of all abelian groups, and it is simple: a
fully faithful 1-morphism into it is a zero group, hence an equivalence.  So in a bicategory
whose composition is not additive, an object whose identity 1-morphism is zero need not be a
zero object.

## Main results

* `CategoryTheory.AbProductDeloop.isZero_id_star`: the identity 1-morphism of the object is a
  zero object of the category of 1-endomorphisms.
* `CategoryTheory.AbProductDeloop.not_isZeroObject_star`: the object is not a zero object.
* `CategoryTheory.AbProductDeloop.isSimple_star`: the object is simple.
-/

namespace CategoryTheory.AbProductDeloop

open Bicategory Limits

attribute [local instance] preadditiveHom

/-- The identity 1-morphism of the object, the zero group, is a zero object of the category of
1-endomorphisms. -/
theorem isZero_id_star : IsZero (𝟙 star) :=
  AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit.{1})

/-- The object is not a zero object: the group of integers is a 1-endomorphism with two
distinct endomorphisms. -/
theorem not_isZeroObject_star : ¬IsZeroObject star := fun h => by
  have h1 : (𝟙 int : int ⟶ int) = 0 := h.hom_ext _ _
  have h2 := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f.hom (1 : ℤ)) h1
  simp at h2

/-- A fully faithful 1-morphism is a zero group: the product with it sends the identity of the
zero group, its only endomorphism, to the identity of the group, so this identity is the only
endomorphism of the group. -/
theorem isZero_of_isFullyFaithful (G : star ⟶ star) (hG : IsFullyFaithful G) :
    IsZero G := by
  obtain ⟨hfull, -⟩ := hG star
  obtain ⟨η, hη⟩ := hfull.map_surjective (X := 𝟙 star) (Y := 𝟙 star) 0
  obtain rfl : η = 𝟙 (𝟙 star) := isZero_id_star.eq_of_src _ _
  rw [Functor.map_id] at hη
  exact ((IsZero.iff_id_eq_zero _).2 hη).of_iso (λ_ G).symm

/-- The object is simple: it is not a zero object, and a fully faithful 1-morphism into it is a
zero group, which is isomorphic to the identity 1-morphism. -/
theorem isSimple_star : IsSimple star :=
  ⟨not_isZeroObject_star, fun A f hf => by
    cases A
    exact Or.inr ⟨Bicategory.Equivalence.id star,
      ⟨isZero_id_star.iso (isZero_of_isFullyFaithful f hf)⟩⟩⟩

end CategoryTheory.AbProductDeloop

/-
The 2-morphisms of a restricted pseudofunctor.
-/
import Canon.DefectTQFT.Bicategory.Restriction
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Lift
import Canon.Lemmas.TensorCat.SingleObjAction
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Restrictions agree on 2-morphisms

A restriction of a pseudofunctor to full sub-bicategories has its values on 2-morphisms too.  A
commutative monoid is a bicategory with one object and one 1-morphism, whose 2-morphisms are the
elements.  There agreement on objects and 1-morphisms says nothing, and one homomorphism restricts
another only if they are equal.

* `Checks.RestrictedTwoCells.map₂_heq`: the values on 2-morphisms.
* `Checks.RestrictedTwoCells.ofHom`: homomorphisms of commutative monoids as pseudofunctors.
* `Checks.RestrictedTwoCells.isRestriction_ofHom_iff`: which of these are restrictions.
-/

open CategoryTheory Bicategory DefectTQFT

namespace Checks.RestrictedTwoCells

section Values

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃ u₄

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {S : Type u₃} {T : Type u₄} {f : S → B} {g : T → C}
  {L : Pseudofunctor (InducedBicategory B f) (InducedBicategory C g)} {P : Pseudofunctor B C}

/-- The underlying 2-morphism of a value of a restriction is the value at the underlying
2-morphism. -/
theorem map₂_heq (h : IsRestriction L P) {x y : InducedBicategory B f} {p q : x ⟶ y}
    (α : p ⟶ q) : HEq (L.map₂ α).hom (P.map₂ α.hom) :=
  have key : ∀ G G' : Pseudofunctor (InducedBicategory B f) C, G = G' →
      HEq (G.map₂ α) (G'.map₂ α) := by
    rintro G G' rfl
    rfl
  key _ _ h

end Values

section OneMorphism

universe u v

variable {M : Type u} [CommMonoid M] {N : Type v} [CommMonoid N]

attribute [local instance] SingleObj.commMonoidalCategory

/-- The pseudofunctor of a homomorphism of commutative monoids, between the bicategories with one
1-morphism whose 2-morphisms are the elements. -/
def ofHom (φ : M →* N) :
    Pseudofunctor (MonoidalSingleObj (SingleObj M)) (MonoidalSingleObj (SingleObj N)) where
  obj _ := MonoidalSingleObj.star (SingleObj N)
  map _ := SingleObj.star N
  map₂ α := φ α
  map₂_id _ := φ.map_one
  map₂_comp α β := φ.map_mul β α
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ α := show φ α = 1 * φ α * 1 by rw [one_mul, mul_one]
  map₂_whisker_right α _ := show φ α = 1 * φ α * 1 by rw [one_mul, mul_one]
  map₂_associator _ _ _ := show φ 1 = 1 * 1 * 1 * 1 * 1 by simp only [map_one, mul_one]
  map₂_left_unitor _ := show φ 1 = 1 * 1 * 1 by simp only [map_one, mul_one]
  map₂_right_unitor _ := show φ 1 = 1 * 1 * 1 by simp only [map_one, mul_one]

/-- **The 2-morphisms count.**  All these pseudofunctors agree on the object and on the 1-morphism,
and the one of `φ` restricts that of `ψ` only if `φ` is `ψ`. -/
theorem isRestriction_ofHom_iff (φ ψ : M →* N) :
    IsRestriction (Walls.liftInduced (ofHom φ) id) (ofHom ψ) ↔ φ = ψ := by
  refine ⟨fun h => MonoidHom.ext fun a => ?_, ?_⟩
  · exact eq_of_heq (map₂_heq h (x := MonoidalSingleObj.star (SingleObj M))
      (y := MonoidalSingleObj.star (SingleObj M)) (p := InducedBicategory.mkHom (SingleObj.star M))
      (q := InducedBicategory.mkHom (SingleObj.star M)) (InducedBicategory.mkHom₂ a))
  · rintro rfl
    exact Walls.liftInduced_comp_forget _ _

end OneMorphism

end Checks.RestrictedTwoCells

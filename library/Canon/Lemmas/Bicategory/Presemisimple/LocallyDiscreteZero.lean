/-
Zero objects and equivalences of the locally discrete bicategory of a category.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Zero objects and equivalences of a locally discrete bicategory

The locally discrete bicategory of a category `C` has the objects and the morphisms of `C` as
objects and 1-morphisms, and the equalities of morphisms as 2-morphisms.  Its zero objects, the
objects whose category of 1-endomorphisms is equivalent to the category with one object and one
morphism, are the objects of `C` whose only endomorphism is the identity, and its equivalences
are the isomorphisms of `C`.

## Main results

* `CategoryTheory.LocallyDiscrete.isZeroObject_iff`: an object is a zero object exactly when
  its only endomorphism in `C` is the identity.
* `CategoryTheory.LocallyDiscrete.exists_equivalence_iff_isIso`: a 1-morphism is isomorphic to
  the 1-morphism of an adjoint equivalence exactly when it is an isomorphism of `C`.
-/

namespace CategoryTheory.LocallyDiscrete

universe v u

variable {C : Type u} [Category.{v} C]

/-- An object of the locally discrete bicategory of a category is a zero object exactly when its
only endomorphism in the category is the identity. -/
theorem isZeroObject_iff (X : LocallyDiscrete C) :
    Bicategory.IsZeroObject X ↔ ∀ g : X.as ⟶ X.as, g = 𝟙 X.as := by
  constructor
  · intro h g
    obtain ⟨i⟩ := h.nonempty_iso (Quiver.Hom.toLoc g : X ⟶ X) (𝟙 X)
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom i.hom)
  · intro h
    have key : ∀ f g : X ⟶ X, f = g := fun f g => Discrete.ext ((h f.as).trans (h g.as).symm)
    exact Bicategory.isZeroObject_of_forall_isZero fun f =>
      ⟨fun g => ⟨⟨⟨eqToHom (key f g)⟩, fun _ => Subsingleton.elim _ _⟩⟩,
        fun g => ⟨⟨⟨eqToHom (key g f)⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩

/-- A 1-morphism of the locally discrete bicategory of a category is isomorphic to the
1-morphism of an adjoint equivalence exactly when it is an isomorphism of the category. -/
theorem exists_equivalence_iff_isIso {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    (∃ e : Bicategory.Equivalence X Y, Nonempty (e.hom ≅ f)) ↔ IsIso f.as := by
  constructor
  · rintro ⟨e, ⟨i⟩⟩
    obtain rfl : e.hom = f := LocallyDiscrete.eq_of_hom i.hom
    exact ⟨e.inv.as, (congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.unit.hom)).symm,
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.counit.hom)⟩
  · intro h
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := f)
      (g := Quiver.Hom.toLoc (inv f.as))
      (eqToIso (Discrete.ext (IsIso.hom_inv_id f.as).symm))
      (eqToIso (Discrete.ext (IsIso.inv_hom_id f.as))), ⟨Iso.refl _⟩⟩

end CategoryTheory.LocallyDiscrete

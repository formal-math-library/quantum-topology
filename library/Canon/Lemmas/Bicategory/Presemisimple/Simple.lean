/-
Simple objects of a bicategory: invariance under equivalence, and the identity 1-morphism of a
simple object of an additive 2-category.
-/
import Canon.Lemmas.Bicategory.DirectSum.Whiskering
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject

/-!
# Zero objects and simple objects of a bicategory

An object of a bicategory is a zero object (`CategoryTheory.Bicategory.IsZeroObject`) when its
category of 1-endomorphisms is equivalent to the category with one object and one morphism, and
it is simple (`CategoryTheory.Bicategory.IsSimple`) when it is not a zero object and every fully
faithful 1-morphism into it is an equivalence or has a zero object as its source.  Both notions
are invariant under equivalence of objects.  In an additive 2-category the zero objects are the
objects whose identity 1-morphism is a zero 1-morphism, which gives the simple objects a second
description.

## Main results

* `CategoryTheory.Bicategory.IsEquivalence.nonempty_endEquivalence`: equivalent objects have
  equivalent categories of 1-endomorphisms.
* `CategoryTheory.Bicategory.isZeroObject_iff_of_equivalent`,
  `CategoryTheory.Bicategory.IsSimple.of_equivalent`: zero objects and simple objects are
  invariant under equivalence.
* `CategoryTheory.Bicategory.isSimple_iff_isEquivalence`: simplicity in terms of equivalences
  with a quasi-inverse.
* `CategoryTheory.Bicategory.IsLocallyAdditive.isZeroObject_iff_isZero_id`,
  `CategoryTheory.Bicategory.IsLocallyAdditive.isSimple_iff`: zero objects and simple objects of
  an additive 2-category in terms of identity 1-morphisms.
-/

namespace CategoryTheory.Bicategory

open Limits

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- An object of a bicategory that is not a zero object has a 1-endomorphism that is not a zero
object of the category of 1-endomorphisms. -/
theorem exists_not_isZero_of_not_isZeroObject {z : B} (h : ¬IsZeroObject z) :
    ∃ f : z ⟶ z, ¬IsZero f := by
  by_contra h'
  exact h (isZeroObject_of_forall_isZero fun f => by_contra fun hf => h' ⟨f, hf⟩)

/-- The source and the target of an equivalence have equivalent categories of 1-endomorphisms:
a 1-endomorphism `h` of the source of `f` goes to `g ≫ h ≫ f`, for `g` a quasi-inverse of
`f`. -/
theorem IsEquivalence.nonempty_endEquivalence {x y : B} {f : x ⟶ y} (h : IsEquivalence f) :
    Nonempty ((x ⟶ x) ≌ (y ⟶ y)) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let E₁ : (x ⟶ x) ≌ (x ⟶ y) := CategoryTheory.Equivalence.mk (postcomp x f) (postcomp x g)
    ((rightUnitorNatIso x x).symm ≪≫ (postcomposing x x x).mapIso η ≪≫
      (associatorNatIsoLeft x f g).symm)
    (associatorNatIsoLeft x g f ≪≫ (postcomposing x y y).mapIso ε ≪≫ rightUnitorNatIso x y)
  let E₂ : (x ⟶ y) ≌ (y ⟶ y) := CategoryTheory.Equivalence.mk (precomp y g) (precomp y f)
    ((leftUnitorNatIso x y).symm ≪≫ (precomposing x x y).mapIso η ≪≫
      associatorNatIsoRight f g y)
    ((associatorNatIsoRight g f y).symm ≪≫ (precomposing y y y).mapIso ε ≪≫
      leftUnitorNatIso y y)
  exact ⟨E₁.trans E₂⟩

/-- Equivalent objects of a bicategory are zero objects together. -/
theorem isZeroObject_iff_of_equivalent {x y : B} (h : Equivalent B x y) :
    IsZeroObject x ↔ IsZeroObject y := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨E⟩ := hf.nonempty_endEquivalence
  exact ⟨fun ⟨e⟩ => ⟨E.symm.trans e⟩, fun ⟨e⟩ => ⟨E.trans e⟩⟩

/-- An object of a bicategory is simple exactly when it is not a zero object and every fully
faithful 1-morphism into it has a zero object as its source or is an equivalence, in the sense
that it has a quasi-inverse. -/
theorem isSimple_iff_isEquivalence (X : B) :
    IsSimple X ↔ ¬IsZeroObject X ∧
      ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f → IsZeroObject A ∨ IsEquivalence f := by
  simp only [IsSimple, isEquivalence_iff_exists_equivalence]

/-- A zero object of a bicategory is not simple. -/
theorem IsZeroObject.not_isSimple {X : B} (h : IsZeroObject X) : ¬IsSimple X :=
  fun hX => hX.1 h

/-- An object equivalent to a simple object of a bicategory is simple. -/
theorem IsSimple.of_equivalent {X Y : B} (hX : IsSimple X) (h : Equivalent B X Y) :
    IsSimple Y := by
  rw [isSimple_iff_isEquivalence] at hX ⊢
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg, -, ⟨ε⟩⟩ := he.exists_inverse
  refine ⟨fun hY => hX.1 ((isZeroObject_iff_of_equivalent ⟨e, he⟩).2 hY), fun A f hf => ?_⟩
  rcases hX.2 A (f ≫ g) (hf.comp hg.isFullyFaithful) with hA | hfg
  · exact Or.inl hA
  · exact Or.inr ((hfg.comp he).of_iso (α_ f g e ≪≫ whiskerLeftIso f ε ≪≫ ρ_ f))

end General

section Additive

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [IsLocallyAdditive B]

/-- In an additive 2-category, an object is a zero object exactly when its identity 1-morphism
is a zero object of its category of 1-endomorphisms. -/
theorem IsLocallyAdditive.isZeroObject_iff_isZero_id (z : B) :
    IsZeroObject z ↔ IsZero (𝟙 z) :=
  ⟨fun h => h.isZero _, fun h => isZeroObject_of_forall_isZero fun f =>
    (isZero_comp_right_of_add IsLocallyAdditive.whiskerLeft_add f h).of_iso (ρ_ f).symm⟩

/-- In an additive 2-category, an object is simple exactly when its identity 1-morphism is not
a zero 1-morphism and every fully faithful 1-morphism into it has a source with zero identity
1-morphism or is isomorphic to the 1-morphism of an adjoint equivalence. -/
theorem IsLocallyAdditive.isSimple_iff (X : B) :
    IsSimple X ↔ ¬IsZero (𝟙 X) ∧ ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f →
      IsZero (𝟙 A) ∨ ∃ e : Bicategory.Equivalence A X, Nonempty (e.hom ≅ f) := by
  simp only [IsSimple, IsLocallyAdditive.isZeroObject_iff_isZero_id]

/-- The identity 1-morphism of a simple object of an additive 2-category is not a zero
1-morphism. -/
theorem IsSimple.not_isZero_id {X : B} (h : IsSimple X) : ¬IsZero (𝟙 X) :=
  ((IsLocallyAdditive.isSimple_iff X).1 h).1

end Additive

end CategoryTheory.Bicategory

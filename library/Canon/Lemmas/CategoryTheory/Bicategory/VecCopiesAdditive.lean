/-
Copies of the 2-category of finite-dimensional vector spaces: simple objects and semisimple
categories of 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.VecCopies

/-!
# Copies of the 2-category of vector spaces: simple objects, semisimple categories of 1-morphisms

For the bicategory `VecCopies k r` of copies of the one-object 2-category of finite-dimensional
vector spaces over a field `k`, glued along an equivalence relation `r`:

* `CategoryTheory.VecCopies.isLocallyAdditive`, `isLocallySemisimple`,
  `isLocallyFiniteSemisimple`: the categories of 1-morphisms are finite semisimple and whiskering
  is additive;
* `CategoryTheory.VecCopies.isSimple`: every object is simple;
* `CategoryTheory.VecCopies.simpleClassEquiv`: the simple objects up to equivalence are the
  classes of `r`.
-/

namespace CategoryTheory.VecCopies

open Bicategory Limits

variable {k : Type} [Field k] {I : Type} {r : Setoid I}

/-- Whiskering in `VecCopies k r` is additive and the categories of 1-morphisms have finite
biproducts. -/
theorem isLocallyAdditive : IsLocallyAdditive (VecCopies k r) where
  homBiproducts _ _ := inferInstance
  whiskerLeft_add f _ _ η θ := whiskerLeft_add f η θ
  add_whiskerRight η θ h := add_whiskerRight η θ h

/-- Each category of 1-morphisms of `VecCopies k r` is semisimple. -/
theorem isSemisimpleCategory (i j : VecCopies k r) : IsSemisimpleCategory (i ⟶ j) where
  isSemisimpleObject V := exists_bicone_simple V
  comp_ne_zero hf hg := comp_ne_zero hf hg

/-- The bicategory `VecCopies k r` is locally semisimple. -/
theorem isLocallySemisimple : IsLocallySemisimple (VecCopies k r) where
  toIsLocallyAdditive := isLocallyAdditive
  isSemisimpleCategory := isSemisimpleCategory

/-- The bicategory `VecCopies k r` is locally finite semisimple: between two objects there is at
most one simple 1-morphism up to isomorphism. -/
theorem isLocallyFiniteSemisimple : IsLocallyFiniteSemisimple (VecCopies k r) where
  toIsLocallySemisimple := isLocallySemisimple
  finite_simpleClasses _ _ := inferInstance

/-- Every object of `VecCopies k r` is simple: it is not a zero object, its identity 1-morphism
being the line, and every fully faithful 1-morphism into it is an equivalence. -/
theorem isSimple (i : VecCopies k r) : IsSimple i :=
  ⟨fun h => not_isZero_id i (h.isZero _),
    fun _ f hf => Or.inr (exists_equivalence_of_fullyFaithful f hf)⟩

/-- The simple objects of `VecCopies k r`, up to equivalence, are the classes of `r`. -/
noncomputable def simpleClassEquiv :
    Quot (fun X Y : {X : VecCopies k r // IsSimple X} => Nonempty (X.1 ≌ Y.1)) ≃ Quotient r where
  toFun := Quot.lift (fun X => Quotient.mk r X.1.as)
    fun _ _ ⟨e⟩ => Quotient.sound (rel_of_equivalence e)
  invFun := Quotient.lift (fun a => Quot.mk _ ⟨⟨a⟩, isSimple _⟩)
    fun _ _ h => Quot.sound ⟨equivalenceOfRel h⟩
  left_inv := by rintro ⟨X⟩; rfl
  right_inv := by rintro ⟨a⟩; rfl

end CategoryTheory.VecCopies

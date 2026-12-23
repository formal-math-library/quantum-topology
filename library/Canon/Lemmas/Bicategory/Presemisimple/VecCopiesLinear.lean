/-
The copies of the 2-category of vector spaces as a linear 2-category.
-/
import Canon.CategoryTheory.Bicategory.Linear.LocallySemisimple
import Canon.CategoryTheory.Bicategory.Linear.SimpleObject
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.VecCopies

/-!
# The copies of the 2-category of vector spaces are locally semisimple with simple objects

For a field `k` and an equivalence relation `r` on a type `I`, the bicategory
`CategoryTheory.VecCopies k r` has the elements of `I` as objects and, as 1-morphisms from `i` to
`j`, the finite-dimensional vector spaces that are zero unless `i` and `j` are related, composed
by the tensor product.  For `I` a point it is the one-object 2-category of finite-dimensional
vector spaces.  This file states its basic properties in terms of the notions about linear
2-categories.

## Main results

* `CategoryTheory.VecCopies.locallyLinear`, `CategoryTheory.VecCopies.locallySemisimple`: it is
  a locally semisimple linear 2-category.
* `CategoryTheory.VecCopies.exists_adjunction`: each of its 1-morphisms has a right adjoint and
  a left adjoint.
* `CategoryTheory.VecCopies.isSimpleObject`: each of its objects is simple.
-/

namespace CategoryTheory.VecCopies

open Limits Bicategory

variable {k : Type} [Field k] {I : Type}

/-- The copies of the 2-category of vector spaces form a linear 2-category. -/
theorem locallyLinear (r : Setoid I) : LocallyLinear k (VecCopies k r) where
  homFinite _ _ := ⟨fun V W => inferInstanceAs (FiniteDimensional k (V.obj ⟶ W.obj))⟩
  whiskerLeft_add f _ _ η θ := whiskerLeft_add f η θ
  whiskerLeft_smul f _ _ c η := whiskerLeft_smul f c η
  add_whiskerRight η θ h := add_whiskerRight η θ h
  smul_whiskerRight c η h := smul_whiskerRight c η h

variable {r : Setoid I}

/-- Each category of 1-morphisms of the copies of the 2-category of vector spaces is
semisimple. -/
theorem isSemisimpleCategory_hom (i j : VecCopies k r) : IsSemisimpleCategory (i ⟶ j) where
  isSemisimpleObject := exists_bicone_simple
  comp_ne_zero := comp_ne_zero

attribute [local instance] locallyLinear

variable (k r) in
/-- The copies of the 2-category of vector spaces form a locally semisimple 2-category. -/
theorem locallySemisimple : LocallySemisimple k (VecCopies k r) :=
  isSemisimpleCategory_hom

variable (k r) in
/-- Each category of 1-morphisms of the copies of the 2-category of vector spaces has a zero
object. -/
theorem locallyPointed : LocallyPointed (VecCopies k r) :=
  ⟨fun _ _ => inferInstance⟩

/-- Each 1-morphism of the copies of the 2-category of vector spaces has a right adjoint and a
left adjoint, given by the dual vector space. -/
theorem exists_adjunction {i j : VecCopies k r} (V : i ⟶ j) :
    (∃ g : j ⟶ i, Nonempty (V ⊣ g)) ∧ ∃ g : j ⟶ i, Nonempty (g ⊣ V) :=
  have := isLeftAdjoint V
  have := isRightAdjoint V
  ⟨⟨_, ⟨Bicategory.Adjunction.ofIsLeftAdjoint V⟩⟩, ⟨_, ⟨Bicategory.Adjunction.ofIsRightAdjoint V⟩⟩⟩

/-- No object of the copies of the 2-category of vector spaces is a zero object. -/
theorem not_isZeroObject (i : VecCopies k r) : ¬IsZeroObject i := fun h =>
  not_isZero_id i ((isZeroObject_iff_isZero_id k i).1 h)

attribute [local instance] locallyPointed

/-- Every object of the copies of the 2-category of vector spaces is simple: a fully faithful
1-morphism into it is an equivalence. -/
theorem isSimpleObject (i : VecCopies k r) : IsSimpleObject k i :=
  ⟨not_isZeroObject i, fun _ V hV =>
    Or.inr ((isEquivalence_iff_exists_equivalence V).2 (exists_equivalence_of_fullyFaithful V hV))⟩

end CategoryTheory.VecCopies

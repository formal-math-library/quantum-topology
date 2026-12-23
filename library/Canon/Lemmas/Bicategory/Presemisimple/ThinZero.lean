/-
Locally discrete bicategories of thin categories consist of zero objects.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroCategory
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.LocallyDiscreteLinear
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Zero objects of the locally discrete bicategory of a thin category

The locally discrete bicategory of a thin category is a linear 2-category whose spaces of
2-morphisms are zero (`CategoryTheory.LocallyDiscrete.locallyLinear`).  Each of its 1-morphisms
is a zero object of its category of 1-morphisms, and each of its objects is a zero object.  For
the category with one object and one morphism this is the linear 2-category with one object,
one 1-morphism and one 2-morphism.

## Main results

* `CategoryTheory.LocallyDiscrete.locallyPointed`: the categories of 1-morphisms have zero
  objects when any two objects of the thin category are joined by a morphism.
* `CategoryTheory.LocallyDiscrete.isZeroObject`: every object is a zero object.
* `CategoryTheory.LocallyDiscrete.isSemisimpleCategory_hom`: a nonempty category of 1-morphisms
  is semisimple.
* `CategoryTheory.LocallyDiscrete.nonempty_adjunction`: any two 1-morphisms in opposite
  directions are adjoint.
* `CategoryTheory.LocallyDiscrete.isEmpty_hom_bool`: for the discrete category on two objects,
  there is no 1-morphism between the two objects.
-/

namespace CategoryTheory.LocallyDiscrete

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Quiver.IsThin C]

attribute [local instance] unique2Hom preadditiveHom linearHom

/-- In the locally discrete bicategory of a thin category every 1-morphism is a zero object of
its category of 1-morphisms. -/
theorem isZero_hom {a b : LocallyDiscrete C} (f : a ⟶ b) : IsZero f :=
  ⟨fun _ => ⟨inferInstance⟩, fun _ => ⟨inferInstance⟩⟩

/-- The locally discrete bicategory of a thin category with a morphism between any two objects
has a zero object in each category of 1-morphisms. -/
theorem locallyPointed (h : ∀ a b : C, Nonempty (a ⟶ b)) :
    Bicategory.LocallyPointed (LocallyDiscrete C) :=
  ⟨fun a b => ⟨⟨⟨(h a.as b.as).some⟩, isZero_hom _⟩⟩⟩

/-- Every object of the locally discrete bicategory of a thin category is a zero object. -/
theorem isZeroObject (a : LocallyDiscrete C) : Bicategory.IsZeroObject a :=
  Bicategory.isZeroObject_of_forall_isZero fun f => isZero_hom f

/-- The locally discrete bicategory of the category with one object and one morphism has a zero
object in its category of 1-morphisms. -/
theorem locallyPointed_punit : Bicategory.LocallyPointed (LocallyDiscrete (Discrete PUnit.{1})) :=
  locallyPointed fun _ _ => ⟨eqToHom (Subsingleton.elim _ _)⟩

/-- In the locally discrete bicategory of a thin category, any two 1-morphisms in opposite
directions are adjoint: all the 2-morphisms needed exist and all equations between 2-morphisms
hold. -/
theorem nonempty_adjunction {a b : LocallyDiscrete C} (f : a ⟶ b) (g : b ⟶ a) :
    Nonempty (Bicategory.Adjunction f g) :=
  ⟨{  unit := default
      counit := default
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }⟩

/-- In the locally discrete bicategory of the category with one object and one morphism, every
1-morphism has a right adjoint and a left adjoint. -/
theorem exists_adjunction_punit {a b : LocallyDiscrete (Discrete PUnit.{1})} (f : a ⟶ b) :
    (∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ∧
      ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f) :=
  ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, nonempty_adjunction _ _⟩,
    ⟨⟨eqToHom (Subsingleton.elim _ _)⟩, nonempty_adjunction _ _⟩⟩

/-- A nonempty category of 1-morphisms of the locally discrete bicategory of a thin category is
semisimple: all of its objects are zero objects. -/
theorem isSemisimpleCategory_hom (a b : LocallyDiscrete C) (h : Nonempty (a ⟶ b)) :
    IsSemisimpleCategory (a ⟶ b) :=
  isSemisimpleCategory_of_forall_isZero isZero_hom

/-- The zero groups of 2-morphisms of the locally discrete bicategory of the category with one
object and one morphism. -/
abbrev preadditiveHomPUnit (a b : LocallyDiscrete (Discrete PUnit.{1})) : Preadditive (a ⟶ b) :=
  preadditiveHom a b

attribute [local instance] preadditiveHomPUnit in
/-- The zero vector spaces of 2-morphisms of the locally discrete bicategory of the category
with one object and one morphism. -/
abbrev linearHomPUnit (k : Type w) [Field k] (a b : LocallyDiscrete (Discrete PUnit.{1})) :
    Linear k (a ⟶ b) :=
  linearHom k a b

attribute [local instance] preadditiveHomPUnit linearHomPUnit in
/-- The locally discrete bicategory of the category with one object and one morphism is a linear
2-category over any field. -/
theorem locallyLinear_punit (k : Type w) [Field k] :
    Bicategory.LocallyLinear k (LocallyDiscrete (Discrete PUnit.{1})) :=
  locallyLinear k

/-- The zero groups of 2-morphisms of the locally discrete bicategory of the discrete category
on two objects. -/
abbrev preadditiveHomBool (a b : LocallyDiscrete (Discrete Bool)) : Preadditive (a ⟶ b) :=
  preadditiveHom a b

attribute [local instance] preadditiveHomBool in
/-- The zero vector spaces of 2-morphisms of the locally discrete bicategory of the discrete
category on two objects. -/
abbrev linearHomBool (k : Type w) [Field k] (a b : LocallyDiscrete (Discrete Bool)) :
    Linear k (a ⟶ b) :=
  linearHom k a b

attribute [local instance] preadditiveHomBool linearHomBool in
/-- The locally discrete bicategory of the discrete category on two objects is a linear
2-category over any field. -/
theorem locallyLinear_bool (k : Type w) [Field k] :
    Bicategory.LocallyLinear k (LocallyDiscrete (Discrete Bool)) :=
  locallyLinear k

/-- In the locally discrete bicategory of the discrete category on two objects, there is no
1-morphism from one object to the other. -/
theorem isEmpty_hom_bool :
    IsEmpty ((⟨⟨false⟩⟩ : LocallyDiscrete (Discrete Bool)) ⟶ ⟨⟨true⟩⟩) :=
  ⟨fun f => absurd (Discrete.eq_of_hom f.as) (by decide)⟩

end CategoryTheory.LocallyDiscrete

import Canon.DerivedGeometry.ClassicalStack
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The left fibration of a functor to sets

Functors to spaces are given by left fibrations. For a functor to sets this is the category of its
elements, with the projection to the source. For functors on algebras it is the prestack of the
elements.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.elementsFibration F`: the left fibration of a functor `F` to
  sets.
* `DerivedGeometry.ClassicalPrestack.elementsFibrationFunctor k`: that of a functor on algebras, as
  a functor.
-/

universe v u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

/-- The left fibration of a functor `F` from a category `C` to sets, by the Grothendieck
construction: the nerve of the category of pairs of an object `c` and an element of `F c`, with its
projection to the nerve of `C`.

See more: lurie-htt p.74
Convention: functors to sets, that is, to groupoids with no arrows but identities; a category over `C` is given by its nerve. -/
def elementsFibration {C : Type (max v u)} [Category.{u} C] (F : C ⥤ Type u) : Over (nerve C) :=
  Over.mk (nerveMap (CategoryOfElements.π F))

/-- The left fibrations of the functors from commutative `k`-algebras to sets, as a functor: a
natural map acts on the elements.

See more: standard textbooks -/
def elementsFibrationFunctor (k : Type u) [CommRing k] :
    (CommAlgCat.{u} k ⥤ Type u) ⥤ Over (nerve (CommAlgCat.{u} k)) where
  obj F := elementsFibration.{u + 1} F
  map α := Over.homMk (pointsMap (ofFunctorMap α)) rfl
  map_id _ := rfl
  map_comp _ _ := rfl

end DerivedGeometry.ClassicalPrestack

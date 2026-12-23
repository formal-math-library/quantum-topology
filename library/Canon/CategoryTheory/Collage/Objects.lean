import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Opposite

/-!
# The objects of the collage of a profunctor

For categories `M`, `N` and `P : Mᵒᵖ ⥤ N ⥤ Type v`, the objects of the collage are those of `M`
and those of `N`.  Its morphisms are in `Canon.CategoryTheory.Collage`.
-/

universe v u u'

namespace CategoryTheory

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N]

/-- The objects of the collage of a profunctor: those of the first category and those of the second,
each once.  Only the objects are defined here.  The morphisms, among them the elements of the
profunctor, and their composition are the instance `CategoryTheory.Collage.category` on this type.

See more: lurie-htt p.114
Convention: the objects alone; the morphisms and their composition are a definition of their own, `CategoryTheory.Collage.category`. -/
inductive Collage (P : Mᵒᵖ ⥤ N ⥤ Type v) : Type (max u u')
  /-- An object of the first category. -/
  | left (a : M)
  /-- An object of the second category. -/
  | right (b : N)

end CategoryTheory

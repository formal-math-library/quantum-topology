import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Self-adjoint objects

An object of a fusion category is called self-adjoint when it is isomorphic to its dual object.
The definition makes sense for every object of a monoidal category that has a dual, and it is
stated in that setting.

## Main definition

* `CategoryTheory.IsSelfAdjointObject x`: the object `x` is isomorphic to its dual `xᘁ`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- An object `x` of a monoidal category is self-adjoint when it is isomorphic to its dual
object: there is an isomorphism between `x` and `xᘁ`.

See more: freed-teleman-gapped-boundary-3d p.47
See more: freed-teleman-gapped-boundary-3d p.47
Convention: stated for an object with a right dual in any monoidal category, which covers every object of a fusion category; the dual object is Mathlib's right dual `xᘁ`, and the property does not depend on which dual of `x` is taken, nor on the side. -/
def IsSelfAdjointObject {C : Type u} [Category.{v} C] [MonoidalCategory C] (x : C)
    [HasRightDual x] : Prop :=
  Nonempty (x ≅ xᘁ)

end CategoryTheory

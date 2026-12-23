import Mathlib.Algebra.GroupWithZero.Associated

/-- Elements `x, y` of a (possibly noncommutative) monoid are left associate if `x = w y` for a
unit `w`. Mathlib's `Associated x y` is the right-handed `x * u = y`.
See more: Hazewinkel, *Formal groups and applications*, §20.3.11, remark.
Catalogue: ht-def-left-associate-elements. -/
def LeftAssociated {R : Type*} [Monoid R] (x y : R) : Prop :=
  ∃ w : Rˣ, x = w * y

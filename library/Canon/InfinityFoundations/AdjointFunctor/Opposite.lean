import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The opposite infinity-category

The objects of the opposite of an infinity-category are those of the infinity-category itself, and
its morphisms run the other way.

## Main definitions

* `RefinedNotions.oppositeInfinityCategory C`: the opposite of `C`.
-/

universe u

namespace RefinedNotions

/-- The **opposite** of an infinity-category `C`.  It has the simplices of `C`, each with its
vertices in the reverse order, so that a morphism from `x` to `y` in it is one from `y` to `x` in
`C`.  This is Mathlib's `SSet.op`, which is defined for every simplicial set, and the opposite is an
infinity-category exactly when `C` is.

See more: lurie-htt p.44 -/
abbrev oppositeInfinityCategory (C : SSet.{u}) : SSet.{u} := C.op

end RefinedNotions

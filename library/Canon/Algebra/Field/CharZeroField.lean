/-
Base fields of characteristic zero.
-/
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs

/-!
# Base fields of characteristic zero

A `CharZeroField` is a field of characteristic zero, bundled with its underlying type, to be used
as a base field `K`: the field of coefficients of homology and cohomology groups, and the ground
field of algebras and linear categories.
-/

universe u

/-- A base field `K`: a type with a field structure whose characteristic is zero, that is, in
which the natural map from the natural numbers is injective.

See more: costello-tcft-calabi-yau p.17
See more: costello-tcft-calabi-yau p.4 -/
structure CharZeroField where
  /-- The underlying type of the field. -/
  carrier : Type u
  /-- The field structure. -/
  [field : Field carrier]
  /-- The characteristic of the field is zero. -/
  [charZero : CharZero carrier]

namespace CharZeroField

/-- The field structure of a base field. -/
instance instField (K : CharZeroField) : Field K.carrier :=
  K.field

/-- A base field has characteristic zero. -/
instance instCharZero (K : CharZeroField) : CharZero K.carrier :=
  K.charZero

end CharZeroField

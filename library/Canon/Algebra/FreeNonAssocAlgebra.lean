/-
The free non-associative algebra on a set.
-/
import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra

/-!
# The free (non-associative) algebra on a set

An algebra over a ring `A`, in the sense used here, is an `A`-module with an `A`-bilinear
multiplication; associativity, commutativity and an identity element are not asked for.  The free
algebra `Al_X` on a set `X` over `A` is the free `A`-module on the free magma `M_X` on `X`, with
the multiplication that extends bilinearly the multiplication of `M_X`.

## Main definition

* `FreeNonAssocAlgebra A X`: the free algebra `Al_X` on `X` over `A`.
-/

/-- The free algebra `Al_X` on the set `X` over the ring `A`, where an algebra over `A` is an
`A`-module with an `A`-bilinear multiplication that need not be associative, commutative or
unital.  It is the free `A`-module on the free magma `M_X` on `X`: its elements are the finite
formal sums of elements of `M_X` with coefficients in `A`, and its multiplication is the
`A`-bilinear map that extends the multiplication of `M_X`.  This is Mathlib's
`FreeNonUnitalNonAssocAlgebra A X`, the magma algebra of `FreeMagma X` over `A`, under another
name; the elements of `X` lie in it through `FreeNonUnitalNonAssocAlgebra.of`, and its universal
property is `FreeNonUnitalNonAssocAlgebra.lift`.  The ring `A` may be any semiring.

See more: hazewinkel-formal-groups p.54 -/
abbrev FreeNonAssocAlgebra (A X : Type*) [Semiring A] : Type _ :=
  FreeNonUnitalNonAssocAlgebra A X

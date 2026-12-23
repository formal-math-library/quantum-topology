import Canon.Braid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The HOMFLY skein algebra of braids

For a commutative ring `R`, scalars `t x : R` with `t` invertible and a number `k` of strands,
`Homfly.SkeinAlgebra R t x k` is the group algebra of the braid group on `k` strands over `R`
modulo the HOMFLY skein relation `t • σ_i - t⁻¹ • σ_i⁻¹ = x • 1` for every Artin generator.  Its
elements are linear combinations of braids, with all strands running the same way, and the product
is the product of braids.  The inverse `t⁻¹` is written `Ring.inverse t`; over a field it is the
inverse of the field.

## Main definitions

* `Homfly.skeinRel R t x k`: the skein relation on the group algebra of the braid group.
* `Homfly.SkeinAlgebra R t x k`: the quotient algebra.
* `Homfly.SkeinAlgebra.ofBraid t x`: the class of a braid.
-/

noncomputable section

namespace Homfly

/-- The HOMFLY skein relation on formal linear combinations of braids on `k` strands: for each
Artin generator `σ i` it relates `t • σ_i - t⁻¹ • σ_i⁻¹` to `x • 1`, with `t⁻¹` the inverse
`Ring.inverse t` of `t` in the coefficient ring.  Here `σ i` is a positive crossing, its inverse
the negative crossing, and the trivial braid `1` the smoothing of either. -/
def skeinRel (R : Type*) [CommRing R] (t x : R) (k : ℕ) :
    MonoidAlgebra R (Braid.BraidGroup k) → MonoidAlgebra R (Braid.BraidGroup k) → Prop :=
  fun u v => ∃ i : Fin (k - 1),
    u = t • MonoidAlgebra.of R (Braid.BraidGroup k) (Braid.BraidGroup.σ i) -
        Ring.inverse t • MonoidAlgebra.of R (Braid.BraidGroup k) (Braid.BraidGroup.σ i)⁻¹ ∧
    v = x • MonoidAlgebra.of R (Braid.BraidGroup k) 1

end Homfly

/-- The HOMFLY skein algebra on `k` strands, all running the same way, over a commutative
coefficient ring `R` and with parameters `t x : R`, `t` invertible, in its presentation by braids:
the quotient of the group algebra of the braid group `B_k` over `R` by the two-sided ideal that
imposes the skein relation `t • σ_i - t⁻¹ • σ_i⁻¹ = x • 1` on every Artin generator `σ i`, with
`t⁻¹ = Ring.inverse t`.  Its elements are linear combinations of classes of braids and its product
is the product of braids.  For the ring of integer Laurent polynomials in three variables
`x₀, v, z` as `R`, `t = x₀⁻¹` and `x = z`, it is the algebra `H_n` of the source over its
coefficient ring; the variable `v` does not enter the relations.  Fields, such as the complex
numbers with numerical parameters, are further instances.

The sources identify this quotient with the skein of oriented tangles on `k` strands, in which
closed curves may occur, a theorem of Morton and Traczyk.  It is proved over every commutative ring
with invertible parameters in `Homfly.SkeinAlgebraSanity.exists_algEquiv_tangles`, and for the ring
of integer Laurent polynomials in `Homfly.SkeinAlgebraSanity.laurent_exists_algEquiv_tangles`.

Convention: the skein algebra is taken in the cited presentation by braids, over any commutative ring, with Jones's parameters: the cited relation `x⁻¹ σ_i - x σ_i⁻¹ = z` is ours with `t = x⁻¹` and our `x = z`; `σ i` is the positive crossing; for `t` not invertible, outside the sources' range, `t⁻¹` is `0`.

See more: aiston-morton-idempotents-hecke p.4
See more: aiston-morton-idempotents-hecke p.5 -/
def Homfly.SkeinAlgebra (R : Type*) [CommRing R] (t x : R) (k : ℕ) : Type _ :=
  RingQuot (Homfly.skeinRel R t x k)
deriving Ring, Algebra R

namespace Homfly

namespace SkeinAlgebra

variable {R : Type*} [CommRing R] (t x : R) {k : ℕ}

/-- The class of a braid in the skein algebra, as a homomorphism of monoids from the braid group
to the multiplicative monoid of the skein algebra. -/
def ofBraid : Braid.BraidGroup k →* SkeinAlgebra R t x k :=
  (RingQuot.mkAlgHom R (skeinRel R t x k)).toMonoidHom.comp
    (MonoidAlgebra.of R (Braid.BraidGroup k))

end SkeinAlgebra

end Homfly

end

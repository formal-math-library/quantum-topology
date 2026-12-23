import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.FreeAlgebra

/-!
# The grading of a free Lie algebra by the degree of Lie monomials

The free Lie algebra on a set `X` of generators is spanned by the Lie monomials, the iterated
brackets of generators. The monomials in `n` generators span its homogeneous part of degree
`n`; the free Lie algebra is the direct sum of these parts, and the bracket adds degrees.

## Main definitions

* `FreeLieAlgebra.monomial R X m`: the Lie monomial with the bracketing pattern `m`.
* `FreeLieAlgebra.gradedPart R X n`: the homogeneous part of degree `n`.
* `FreeLieAlgebra.toFreeAlgebra R X`: the map to the noncommutative polynomials that reads
  the bracket as the commutator.

Lemmas are in `Canon.Lemmas.Algebra.Lie.FreeGraded`.
-/

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The Lie monomial with a given bracketing pattern, an element of the free magma on the
generators: a generator `x` gives the generator `x` of the free Lie algebra, and a product
`a * b` of two patterns gives the bracket of their monomials. -/
noncomputable def monomial : FreeMagma X → FreeLieAlgebra R X
  | .of x => of R x
  | .mul a b => ⁅monomial a, monomial b⁆

/-- The homogeneous part of degree `n` of the free Lie algebra on `X`: the span of the Lie
monomials of degree `n`, the iterated brackets of `n` generators in any bracketing (generators
may repeat). Over every commutative ring the free Lie algebra is the direct sum of these parts
(`FreeLieAlgebra.isInternal_gradedPart_of_commRing`). The degree of a monomial is also called its
bracket length; the part of degree one is spanned by the generators and the part of degree `n + 1`
by the brackets of monomials whose degrees add up to `n + 1`. Over a field of characteristic zero it
is the space of the homogeneous primitive noncommutative polynomials of degree `n`
(`Checks.FreeLie.mem_map_gradedPart_iff`).

See more: cdm-vassiliev-book p.487
Convention: coefficients lie in any commutative ring `R` and generators are indexed by any type `X`, where the source takes a field and `x_1, …, x_n`; the free Lie algebra is Mathlib's `FreeLieAlgebra R X`, and the part of degree zero is zero. -/
noncomputable def gradedPart (n : ℕ) : Submodule R (FreeLieAlgebra R X) :=
  Submodule.span R (monomial R X '' {m | m.length = n})

attribute [local instance] LieRing.ofAssociativeRing in
/-- The map of Lie algebras from the free Lie algebra on `X` to the noncommutative polynomials
in the variables `X`, with the commutator `a * b - b * a` as bracket, that sends each generator
to the corresponding variable. -/
noncomputable def toFreeAlgebra : FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X :=
  lift R (FreeAlgebra.ι R)

end FreeLieAlgebra

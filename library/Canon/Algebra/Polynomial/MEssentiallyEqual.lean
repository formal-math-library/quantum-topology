import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.Complex.Basic

noncomputable section

open Polynomial

namespace Polynomial

/-- **M-essentially equal polynomials.** For `f g : ℂ[X][X]`, a model of `ℂ[M, L]` with `M` the
inner variable (`C X`) and `L` the outer variable (`X`): `f` is M-essentially equal to `g` when
`f ≠ 0`, `g ≠ 0`, and `f`, `g` are associated in `ℂ(M)[L]`. Here coefficients are pushed along
`algebraMap ℂ[X] (RatFunc ℂ)`. So `f = u · g` for some non-zero `u ∈ ℂ(M)`: the quotient `f/g`
does not depend on `L`.

The coefficient field is `ℂ`, as in the sources: the relation is declared over no other field.
Departures from the sources: the precise form of the definition; and the model `ℂ[M][L]`,
which is not the Laurent ring of the library's A-polynomial. The relation is not invariant
under powers of `L`. At `(0, 0)`, `0` is M-essentially equal to nothing, since the non-zero
clauses are kept. Not claimed: agreement with the printed relation; anything about the AJ
conjecture.
See more: le-tran-aj-conjecture, §2, prose (definition of f ^{M}= g), pdf p. 6.
See more: le-colored-jones-a-polynomial, §0.2, prose (definition of f ^{M}= g), pdf p. 3.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
def IsMEssentiallyEqual (f g : ℂ[X][X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧
    Associated (f.map (algebraMap ℂ[X] (RatFunc ℂ))) (g.map (algebraMap ℂ[X] (RatFunc ℂ)))

end Polynomial

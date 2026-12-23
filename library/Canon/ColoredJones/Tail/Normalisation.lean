/-
The decorated bracket of a diagram, and normalisations by an extreme monomial.
-/
import Canon.LinkPoly.MultiBracket
import Canon.LinkPoly.QDegree
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Coloured Jones polynomials normalised at one end

The unnormalised coloured Jones polynomial is, up to a sign and a power of the bracket variable
`A`, the bracket of the parallels of a diagram decorated with Jones–Wenzl idempotents.  Dividing
such a polynomial by an extreme monomial removes the sign and the power: in `A` one divides by
the term of highest exponent, which is the lowest power of `q = A ^ (-4)`.

## Main definitions

* `LinkPoly.decoratedBracket D N`: the bracket of the `N`-parallel decorated with the idempotent.
* `LinkPoly.topNormalised f`: `f` divided by the sign and the monomial of its highest term, as a
  power series in `A⁻¹`.
* `LinkPoly.IsLowestNormalisation f J`: `J` is `f` divided by its monomial of lowest degree in `q`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Kauffman bracket `⟨D^N⟩` of a diagram decorated with the `N`-th Jones–Wenzl idempotent:
the blackboard `N`-parallel of `D` with the idempotent inserted on the `N` strands of every
component.  The idempotent closed up along a component is the combination `S_N(z)` of parallel
copies, `z ^ m` standing for `m` of them and `S_0 = 1`, `S_1 = z`, `S_{j+1} = z * S_j - S_{j-1}`
(`TemperleyLiebB.annularClosure_jonesWenzl`), so the bracket is the Kauffman multi-bracket of
`D` with `S_N` on every component.

See more: armond-head-tail-conjecture p.7
Convention: the idempotent inserted on a component is replaced by its closure in an annulus, the Chebyshev polynomial `S_N` in parallel copies, which makes sense over `ℤ[A, A⁻¹]`; framing is blackboard, no writhe factor; the empty diagram gives 1. -/
noncomputable def decoratedBracket (D : PD) (N : ℕ) : ℤ[T;T⁻¹] :=
  multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)

/-- The largest exponent that occurs in a Laurent polynomial, and `0` for the zero polynomial. -/
noncomputable def topExponent (f : ℤ[T;T⁻¹]) : ℤ :=
  WithBot.unbotD 0 f.coeff.support.max

/-- A Laurent polynomial `f = ∑ a_i A ^ i`, such as the bracket `J̃(A)` of a decorated diagram,
divided by the sign and the monomial of its highest term, as a power series in the variable
`A⁻¹`: with `M` the greatest exponent with `a_M ≠ 0` and `ε` the sign of `a_M`, the coefficient
of `A ^ (-j)` is `ε * a_{M - j}`.  This is the one series that `f` becomes on multiplication by
`± A ^ s` that is a power series in `A⁻¹` with positive constant term; so `f` and `± A ^ k * f`
have the same normalisation, and agreement of two of these below `j` is the source's agreement of
first `j` coefficients in the variable `A⁻¹`.  With `q = A ^ (-4)`, the coefficient of `q ^ i` is
the one of `A ^ (-4 * i)`.

See more: armond-head-tail-conjecture p.7
See more: armond-head-tail-conjecture p.2
See more: armond-head-tail-conjecture p.8
Convention: the variable of the series is `A⁻¹`, as p. 8 compares first coefficients of brackets; with `q = A ^ (-4)` the first `N + 1` in `q` are the first `4 (N + 1)` here; the sign of the top term is divided out instead of agreement up to sign; `0` goes to `0`. -/
noncomputable def topNormalised (f : ℤ[T;T⁻¹]) : PowerSeries ℤ :=
  PowerSeries.mk fun j => Int.sign (f.coeff (topExponent f)) * f.coeff (topExponent f - j)

/-- The polynomial `J` in `q` is the rational function `f` of the bracket variable `A` divided by
its monomial of lowest degree in `q = A ^ (-4)`, sign included: `J` has constant coefficient `1`
and `f = ± A ^ m * J(A ^ (-4))` for some integer `m`.  In particular the lowest coefficient of
`f` is `±1`.

See more: garoufalidis-le-nahm-sums p.5
Convention: `q = A ^ (-4)`, so the lowest power of `q` is the highest power of `A`, the end of the all-`A` state; `f` is read in `ℚ(A)` to cover quotients by the value on the unknot. -/
def IsLowestNormalisation (f : RatFunc ℚ) (J : Polynomial ℤ) : Prop :=
  J.coeff 0 = 1 ∧ ∃ (ε : ℤˣ) (m : ℤ),
    f = ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ m * J.eval₂ (Int.castRingHom (RatFunc ℚ)) (RatFunc.X ^ (-4 : ℤ))

end LinkPoly

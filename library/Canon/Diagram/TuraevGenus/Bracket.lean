/-
The Kauffman bracket that is one on a circle.
-/
import Canon.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kauffman bracket with value one on a circle

The Kauffman bracket of a non-empty link diagram is often normalised to be `1` on a circle without
crossings.  In closed form it is then the sum over the states of `A ^ (a - b) * δ ^ (c - 1)`,
where `a` and `b` count the crossings with the `A`- and the `B`-smoothing, `c` is the number of
circles and `δ = -A ^ 2 - A ^ (-2)`.

## Main definitions

* `LinkPoly.unitCircleBracket`: the bracket with value `1` on a circle.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Kauffman bracket `⟨D⟩` normalised by `⟨○⟩ = 1`, a Laurent polynomial in `A` with integer
coefficients: the sum over all states of `A ^ (a - b) * δ ^ (c - 1)`, where the state gives the
`A`-smoothing to `a` and the `B`-smoothing to `b` crossings and has `c` circles, and
`δ = -A ^ 2 - A ^ (-2)`.  It is `1` on a circle, a disjoint circle multiplies it by `δ`, and at a
crossing it is `A` times the bracket of the `A`-smoothing plus `A⁻¹` times that of the
`B`-smoothing.  Multiplied by `δ` it is `LinkPoly.kauffmanBracket`.

See more: dfkls-jones-polynomial-graphs p.9
Convention: for a non-empty diagram every state has a circle, so `c - 1` is a natural number; the empty diagram, outside the source's domain, gets the value 1. -/
noncomputable def unitCircleBracket (D : PD) : ℤ[T;T⁻¹] :=
  ∑ s : D.State,
    T (((Finset.univ.filter fun c => s c = false).card : ℤ) -
        ((Finset.univ.filter fun c => s c = true).card : ℤ)) *
      (-T 2 - T (-2)) ^ (D.numCircles s - 1)

end LinkPoly

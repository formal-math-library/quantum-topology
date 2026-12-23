/-
The group algebra of the weight lattice of type A as a quotient of Laurent polynomials.
-/
import Canon.DAHA.TypeA.Operators
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Laurent polynomials on the weight lattice

The weight lattice `P` of `A_n` is the quotient of `ℤ^N`, `N = n + 1`, by the diagonal `(1, …, 1)`,
so its group algebra is a quotient of the Laurent polynomials in `N` variables.

## Main definitions

* `DAHA.TypeA.weightIdeal`: the multiples of `X_1 ⋯ X_N - 1`.
* `DAHA.TypeA.WeightLaurent`: the quotient ring `K[X_b, b ∈ P]`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- The ideal of the multiples of `X_1 ⋯ X_N - 1`. -/
def weightIdeal : Ideal (Laurent K n) :=
  LinearMap.range (LinearMap.mulLeft (Laurent K n) (mon (fun _ => 1) - 1))

variable (K n) in
/-- The ring `K[X_b, b ∈ P]` of the weight lattice `P` of `A_n`: the quotient of the ring of
Laurent polynomials by the ideal of `X_1 ⋯ X_N - 1`, so that `X_a X_b = X_(a + b)` for weights
`a`, `b` and `X_(ω_1)` is the class of `X_1`.

See more: cherednik-jones-polynomials-torus p.7
See more: standard textbooks
Convention: P is taken as the quotient of ℤ^N by (1, …, 1), N = n + 1, so K[P] is the ring K[ℤ^N] divided by the ideal of X_1 ⋯ X_N - 1; X_b is the class of the monomial of any lift of b. -/
abbrev WeightLaurent : Type _ := Laurent K n ⧸ weightIdeal K n

end DAHA.TypeA

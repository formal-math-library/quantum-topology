import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The partition function of `U(N)` Chern–Simons theory on the three-sphere

In terms of `q = exp gₛ`, the partition function of `U(N)` Chern–Simons theory on `S³` is, up to
a phase, the Weyl denominator of `U(N)` evaluated at the Weyl vector times a power of the coupling:
`(gₛ / 2π) ^ (N / 2) ∏_{j=1}^{N-1} (2 sinh (j gₛ / 2)) ^ (N - j)`. It is a finite expression in
`gₛ`, so it makes sense at real couplings `gₛ > 0`, where it is positive, as well as at the
couplings `gₛ = 2πi / (k + N)` of integer level `k`.

## Main definitions

* `ChernSimons.unitaryThreeSphereContinuation N gₛ`: the expression at a complex coupling.
* `ChernSimons.unitaryThreeSpherePartition N gₛ`: its real value at a real coupling.
-/

open scoped Real

noncomputable section

namespace ChernSimons

/-- The partition function of `U(N)` Chern–Simons theory on the three-sphere, without its phase,
as a function of a complex coupling `gₛ`:
`(gₛ / 2π) ^ (N / 2) · ∏_{j=1}^{N-1} (2 sinh (j gₛ / 2)) ^ (N - j)`.

See more: standard textbooks
Convention: `q = exp gₛ`, the unitary group `U(N)` rather than `SU(N)`, and the principal branch of the power `(gₛ / 2π) ^ (N / 2)`; at `N = 0` the value is `1`. -/
def unitaryThreeSphereContinuation (N : ℕ) (gs : ℂ) : ℂ :=
  (gs / (2 * π)) ^ ((N : ℂ) / 2) *
    ∏ j ∈ Finset.Icc 1 (N - 1), (2 * Complex.sinh (j * gs / 2)) ^ (N - j)

/-- The partition function `Z_N(gₛ)` of `U(N)` Chern–Simons theory on the three-sphere at a real
coupling `gₛ > 0`: the positive real number
`(gₛ / 2π) ^ (N / 2) · ∏_{j=1}^{N-1} (2 sinh (j gₛ / 2)) ^ (N - j)`.

See more: standard textbooks
Convention: only `gₛ > 0` is meant, where the continued expression is real; at other real `gₛ` the value is the real part of that expression. -/
def unitaryThreeSpherePartition (N : ℕ) (gs : ℝ) : ℝ :=
  (unitaryThreeSphereContinuation N gs).re

end ChernSimons

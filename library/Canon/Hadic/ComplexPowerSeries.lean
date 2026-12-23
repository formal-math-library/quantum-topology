/-
The ring of formal power series in one variable with complex coefficients.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The ring `ℂ[[h]]`

The ring `ℂ[[h]]` of formal power series `a₀ + a₁ h + a₂ h² + ⋯` with complex coefficients is
Mathlib's `PowerSeries ℂ`, with `PowerSeries.X` for the variable `h`, `PowerSeries.coeff n` for
the coefficient `aₙ` and `PowerSeries.mk` for the series of a given sequence of coefficients.

## Main definitions

* `Hadic.ComplexPowerSeries`: the ring `ℂ[[h]]`.
-/

namespace Hadic

/-- The ring `ℂ[[h]]` of formal power series in one variable `h` over the complex numbers. Its
elements are the formal sums `a₀ + a₁ h + a₂ h² + ⋯`, one for each sequence `(aₙ)` of complex
numbers, with no condition on the number of non-zero coefficients; sums are taken coefficient by
coefficient, and the `n`-th coefficient of a product is the sum of the `aᵢ bⱼ` over `i + j = n`.
This is Mathlib's `PowerSeries ℂ`, with its structure of commutative ring and of algebra over
`ℂ`; the variable `h` is `PowerSeries.X`.

See more: habiro-le-unified-simple-lie p.12
See more: habiro-le-unified-simple-lie p.12 -/
abbrev ComplexPowerSeries : Type :=
  PowerSeries ℂ

end Hadic

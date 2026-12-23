/-
The parameters of Turaev's framed skein quantisation.
-/
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The parameters of Turaev's quantisation

The framed HOMFLYPT skein algebra that quantises the Goldman algebra of `GL_N` has ground ring
`ℚ⟦h⟧`, skein parameter `h`, the twist `v = e^(Nh/2)` and the value `δ = (v - v⁻¹)/h` of the
small circle, which is `N` at `h = 0`.

## Main definitions

* `Homfly.turaevTwist N`: the twist `v = e^(Nh/2)`.
* `Homfly.turaevCircleValue N`: the circle value `δ = (v - v⁻¹)/h`.
-/

open PowerSeries

noncomputable section

namespace Homfly

/-- The twist `v = e^(Nh/2)` of Turaev's quantisation, the series `∑ (N/2)^m h^m / m!` over `ℚ`.

See more: standard textbooks -/
def turaevTwist (N : ℕ) : PowerSeries ℚ :=
  rescale ((N : ℚ) / 2) (exp ℚ)

/-- The value `δ = (v - v⁻¹)/h` of a small circle in Turaev's quantisation, for `v = e^(Nh/2)`
and `v⁻¹ = e^(-Nh/2)`: the series whose product with `h` is `v - v⁻¹`.

See more: standard textbooks
Convention: division by `h` of a series without constant term lowers every exponent by one. -/
def turaevCircleValue (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => coeff (m + 1) (turaevTwist N - rescale (-((N : ℚ) / 2)) (exp ℚ))

end Homfly

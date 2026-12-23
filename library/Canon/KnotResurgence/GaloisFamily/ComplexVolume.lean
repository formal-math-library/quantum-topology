/-
The complex volume of a critical point, with its lift.
-/
import Canon.KnotResurgence.Stokes
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The complex volume of a critical point, with its lift

At a critical point `σ` the state integral has the expansions `q̃^μ Φ_σ(τ)`, one for each integer
`μ`, and their exponents are the critical values of the complex Chern–Simons function at `σ`.  So
the complex volume of `σ` is a number modulo `4 π²`, and the Stokes matrices depend on the
representative that `Φ_σ` is written with.

## Main definitions

* `FurtherNotions.complexVolume`: the complex volumes of a family of expansions, with their lifts.
-/

noncomputable section

open scoped Real

namespace FurtherNotions

/-- The **complex volume `V(σ)` of a critical point, with its lift**: the exponents of the
expansions `Φ_σ` and `q̃^μ Φ_σ` at `σ` are the numbers `V(σ) + 4 π² μ`, and `V(σ)` is the one of
them with real part in `(-2 π², 2 π²]`.

See more: ggm-resurgent-structure-quantum p.3 ; ggm-resurgent-structure-quantum p.6
Convention: `i` times the source's `V`, so the imaginary part is the volume; the source names no range for its lifts, `(-2 π², 2 π²]` is the usual one for a number modulo `4 π²`; `F` is any family of exponential series. -/
def complexVolume {J : Type*} (F : Resurgence.ExponentialFamily J) (σ : J) : ℂ :=
  toIocMod (show (0 : ℝ) < 4 * π ^ 2 by positivity) (-(2 * π ^ 2)) (F.action σ).re +
    (F.action σ).im * Complex.I

end FurtherNotions

end

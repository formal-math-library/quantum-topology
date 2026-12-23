/-
The functions of Andersen and Kashaev for the knots `4₁` and `5₂`.
-/
import Canon.StateIntegral.ComplexDilogarithm

/-!
# The state integrals of the first two hyperbolic knots

Andersen and Kashaev compute the partition functions of the Teichmüller TQFT for the figure-eight
knot and for the knot `5₂` from one function `χ(x)` for each knot, an integral of quantum
dilogarithms `Φ_b`.  The parameters are the `b` with `0 < re b` and `b + b⁻¹` real, and `χ` depends
on `b` only through `ℏ = (b + b⁻¹) ^ (-2)`.

## Main definitions

* `FurtherTheorems.AndersenKashaev.chiFigureEight b x`: the function `χ(x)` of the figure-eight knot.
* `FurtherTheorems.AndersenKashaev.chiFiveTwo b x`: the function `χ(x)` of the knot `5₂`.
-/

noncomputable section

open Complex
open scoped Real

namespace FurtherTheorems.AndersenKashaev

/-- The **function `χ(x)` of the figure-eight knot** at the parameter `b`, for real `x`: the
integral of `Φ_b(x - y) / Φ_b(y) · exp (2πi x (2y - x))` over `y` in `ℝ - i0`, the real line moved
down a little.

See more: andersen-kashaev-tqft-quantum-teichmuller p.26
Convention: `ℝ - i0` is the line `Im y = -Q/4`, where `Q = b + b⁻¹`; all lines with `-Q/2 < Im y < 0` give the same integral. Parameters are `b` with `0 < re b` and `Q` real; for other `b` the same formula is kept. -/
def chiFigureEight (b : ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, let y : ℂ := t - (b + b⁻¹) / 4 * I
    faddeevPhiC b (x - y) / faddeevPhiC b y * exp (2 * π * I * x * (2 * y - x))

/-- The **function `χ(x)` of the knot `5₂`** at the parameter `b`, for real `x`: `exp (-πi/3)` times
the integral of `exp (πi (z - x) (z + x)) / (Φ_b(z + x) Φ_b(z - x) Φ_b(z))` over `z` in `ℝ - i0`, the
real line moved down a little.

See more: andersen-kashaev-tqft-quantum-teichmuller p.28
Convention: `ℝ - i0` is the line `Im z = -Q/4`, where `Q = b + b⁻¹`; all lines with `-Q/2 < Im z < 0` give the same integral. Parameters are `b` with `0 < re b` and `Q` real; for other `b` the same formula is kept. -/
def chiFiveTwo (b : ℂ) (x : ℝ) : ℂ :=
  exp (-(π * I / 3)) * ∫ t : ℝ, let z : ℂ := t - (b + b⁻¹) / 4 * I
    exp (π * I * (z - x) * (z + x)) /
      (faddeevPhiC b (z + x) * faddeevPhiC b (z - x) * faddeevPhiC b z)

end FurtherTheorems.AndersenKashaev

end

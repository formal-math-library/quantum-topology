/-
The formal Gaussian integral in the sl(2) invariant of Seifert fibred homology spheres.
-/
import Mathlib.Algebra.Ring.Rat
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Series in the sl(2) invariant of Seifert fibred spaces

The sl(2) reduction of the LMO invariant of a Seifert fibred space over the sphere is a product of
elementary series and of a formal Gaussian integral of the ratio of hyperbolic sines of the orders
of the exceptional fibres.

## Main definitions

* `ChernSimons.sinhRatioSeries p`: the series `G(x) = ∏ pᵢ sinh (√x / pᵢ) / (x sinh (√x) ^ (n - 2))`.
* `ChernSimons.gaussianBracket e G`: the formal Gaussian integral
  `∑ g_m (2m + 1)! ℏ^m / (m! (4e)^m)` of a series `G = ∑ g_m x^m`.
* `ChernSimons.halfSinhQuotient`: the series `(ℏ/2) / sinh (ℏ/2)`.
-/

open PowerSeries

noncomputable section

namespace ChernSimons

/-- The series `sinh (√x) / √x = ∑ x^m / (2m + 1)!`. -/
def sinhSqrtSeries : PowerSeries ℚ :=
  PowerSeries.mk fun m => 1 / ((2 * m + 1).factorial : ℚ)

/-- The series `G(x) = (∏ᵢ pᵢ sinh (√x / pᵢ)) / (x (sinh √x) ^ (n - 2))` of a tuple
`p` of `n` fibre orders. With `S(x) = sinh (√x) / √x` it is
`∏ᵢ S(x / pᵢ²) · S(x)² · (S(x)⁻¹)^n`, a power series with constant term `1`.

See more: bar-natan-lawrence-rational-surgery-formula p.13
Convention: the `pᵢ` are meant non-zero; for `pᵢ = 0` division by zero makes that factor `1`. -/
def sinhRatioSeries {n : ℕ} (p : Fin n → ℕ) : PowerSeries ℚ :=
  (∏ i, PowerSeries.rescale (((p i : ℚ) ^ 2)⁻¹) sinhSqrtSeries) *
    sinhSqrtSeries ^ 2 * (sinhSqrtSeries⁻¹) ^ n

/-- The formal Gaussian integral of a series `G = ∑ g_m x^m` with parameter `e`: the series
`∑ g_m (2m + 1)! ℏ^m / (m! (4e)^m)`, the values `⟨exp (s / 2e), (ℏ s / 2)^m⟩` put for `x^m`.

See more: bar-natan-lawrence-rational-surgery-formula p.13
Convention: `e ≠ 0` is meant; at `e = 0` division by zero leaves the constant term alone. -/
def gaussianBracket (e : ℚ) (G : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    PowerSeries.coeff m G * ((2 * m + 1).factorial : ℚ) / ((m.factorial : ℚ) * (4 * e) ^ m)

/-- The series `(ℏ/2) / sinh (ℏ/2)`: the inverse of `∑ ℏ^(2j) / (4^j (2j + 1)!)`.

See more: bar-natan-lawrence-rational-surgery-formula p.13 -/
def halfSinhQuotient : PowerSeries ℚ :=
  (PowerSeries.mk fun m => if Even m then (1 / 2 : ℚ) ^ m / ((m + 1).factorial : ℚ) else 0)⁻¹

end ChernSimons

end

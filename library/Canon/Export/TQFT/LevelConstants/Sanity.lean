/-
Tests for the Kirby colour and the constants of level p.
-/
import Canon.Export.TQFT.LevelConstants
import Canon.WRT.KirbyColor
import Canon.WRT.Pair.Sanity

/-!
# Tests for the constants of level `p`

* At `p = 2r` the colour is the Kirby colour `WRT.kirbyColor A r`; at `p = 3, 4` it is `1`, at
  `p = 5` and `p = 6` it is `1 + ⟨e_2⟩ e_2` and `1 + ⟨e_1⟩ e_1`.
* The square of `η` has the value `-(A² - A⁻²)² / p`; at `p = 4`, `A² = i` it is `1`.
* The normalisation `η² ⟨ω_p⟩_{U₀} = 1` at `p = 5`; `κ` is `η (1 - A³)` at `p = 6`, and `η` and
  `κ` do not vanish at even level.
-/

noncomputable section

namespace Export.LevelConstantsSanity

open Polynomial

/-- At even level the colour is the Kirby colour `ω_r`. -/
theorem levelKirbyColour_two_mul (r : ℕ) (A : ℂˣ) :
    levelKirbyColour (2 * r) A = WRT.kirbyColor A r := by
  simp [levelKirbyColour, WRT.kirbyColor, WRT.twistedColor, WRT.levelColours]

/-- At level `3` the colour is `e_0 = 1`. -/
theorem levelKirbyColour_three (A : ℂˣ) : levelKirbyColour 3 A = 1 := by
  have h : WRT.levelColours 3 = {0} := by decide
  simp [levelKirbyColour, WRT.twistedColor, h]

/-- At level `5` the colour is `1 + ⟨e_2⟩ e_2`, only even colours occurring. -/
theorem levelKirbyColour_five (A : ℂˣ) :
    levelKirbyColour 5 A =
      1 + C ((-(A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹) ^ 2 - 1) * (X ^ 2 - 1) := by
  have h : WRT.levelColours 5 = {0, 2} := by decide
  simp [levelKirbyColour, WRT.twistedColor, h, Chebyshev.S_two]

/-- At level `6` the colour is `1 + ⟨e_1⟩ e_1`. -/
theorem levelKirbyColour_six (A : ℂˣ) :
    levelKirbyColour 6 A = 1 + C (-(A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹) * X := by
  have h : WRT.levelColours 6 = {0, 1} := by decide
  simp [levelKirbyColour, WRT.twistedColor, h]

/-- The square of `η`. -/
theorem natCast_mul_levelEta_sq (p : ℕ) (A : ℂˣ) (hp : 1 ≤ p) :
    (p : ℂ) * levelEta p A ^ 2 = -((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 :=
  WRT.PairSanity.eta_values.1 p A hp

/-- At level `4` and `A² = i` the constant `η` is `1`, which fixes the sign of the square root. -/
theorem levelEta_four (A : ℂˣ) (hA : (A : ℂ) ^ 2 = Complex.I) : levelEta 4 A = 1 :=
  WRT.PairSanity.eta_values.2.1 A hA

/-- At level `6` the constant `κ` is `η (1 - A³)`. -/
theorem levelKappa_six (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) 12) :
    levelKappa 6 A = levelEta 6 A * (1 - (A : ℂ) ^ 3) :=
  WRT.PairSanity.kappa_six A hA

/-- At even level the constants do not vanish. -/
theorem levelEta_ne_zero_and_levelKappa_ne_zero (r : ℕ) (A : ℂˣ) (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    levelEta (2 * r) A ≠ 0 ∧ levelKappa (2 * r) A ≠ 0 :=
  ⟨(WRT.PairSanity.eta_sq_mul_colouredStabilizer r A hr hA).1,
    (WRT.PairSanity.eta_sq_mul_colouredStabilizer r A hr hA).2.1⟩

/-- The normalisation at level `5`: `η²` times the value of the `0`-framed unknot coloured by
`ω_5` is `1`. -/
theorem levelEta_sq_mul_eval_levelKirbyColour_five (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) 10) :
    levelEta 5 A ^ 2 *
      (levelKirbyColour 5 A).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) = 1 :=
  (WRT.PairSanity.eta_sq_mul_colouredStabilizer_five A hA).2.2.2.1

end Export.LevelConstantsSanity

end

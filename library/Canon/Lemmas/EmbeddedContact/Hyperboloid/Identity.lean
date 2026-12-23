/-
The algebra behind the maximum principle for curves in the hyperboloid symplectisation.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# An algebraic identity for curves of the hyperboloid form

For functions `η`, `ξ` and `a` of two variables that satisfy the equations of a holomorphic curve,
the letters below stand for their values and derivatives at one point.  With `q = 1 + η² - ξ²` the
Laplacian of `F = η (1 + q)` is `η` times something nonnegative plus a combination of the first
derivatives of `F` whose coefficients are continuous.

## Main results

* `EmbeddedContact.Hyperboloid.mul_le_mul_laplacian_potential`.
-/

noncomputable section

namespace EmbeddedContact.Hyperboloid.Identity

/-- The function `η (1 + q)`. -/
def potential (h x : ℝ) : ℝ := h * (2 + h ^ 2 - x ^ 2)

/-- A derivative of the potential, from those of `η` and `ξ`. -/
def potentialDeriv (h x h' x' : ℝ) : ℝ := (2 + 3 * h ^ 2 - x ^ 2) * h' - 2 * h * x * x'

/-- The second derivative of the potential in one direction. -/
def potentialDeriv₂ (h x h' x' h'' x'' : ℝ) : ℝ :=
  (2 + 3 * h ^ 2 - x ^ 2) * h'' - 2 * h * x * x'' + 6 * h * h' ^ 2 - 4 * x * h' * x' -
    2 * h * x' ^ 2

/-- The number `1 + q`. -/
def total (h x : ℝ) : ℝ := 2 + h ^ 2 - x ^ 2

/-- The number `1 + q + 6 η² q`. -/
def slope (h x : ℝ) : ℝ := total h x + 6 * h ^ 2 * (1 + h ^ 2 - x ^ 2)

/-- The denominator. -/
def denom (h x : ℝ) : ℝ := slope h x ^ 2 + 4 * h ^ 2 * x ^ 2

/-- The coefficient of `B · U`. -/
def coeffBU (h x : ℝ) : ℝ :=
  h * x * (1 + h ^ 2 - x ^ 2) * (12 + 4 / (1 + 2 * h ^ 2))

/-- The coefficient of `B · V`. -/
def coeffBV (h x : ℝ) : ℝ :=
  -2 * (x ^ 2 - h ^ 2) ^ 2 - 4 * h ^ 2 * total h x +
    8 * h ^ 2 * x ^ 2 * (1 + h ^ 2 - x ^ 2) / (1 + 2 * h ^ 2)

/-- The coefficient of `|U|²`. -/
def coeffUU (h x : ℝ) : ℝ :=
  h * (-2 - 12 * h ^ 2 + (1 + h ^ 2 - x ^ 2) * (18 + 60 * h ^ 2))

/-- The remainder in the coefficient of the square of the contact part. -/
def rest (h x : ℝ) : ℝ :=
  let q := 1 + h ^ 2 - x ^ 2
  2 * q ^ 2 + 12 * q - 6 + h ^ 2 * (-12 * q ^ 2 + 40 * q - 16) -
    4 * q * (1 + q - 4 * h ^ 2 + 10 * h ^ 2 * q - 4 * h ^ 4) / (1 + 2 * h ^ 2)

/-- The coefficient of the square of the contact part. -/
def contactCoeff (h x : ℝ) : ℝ :=
  let q := 1 + h ^ 2 - x ^ 2
  4 * q ^ 2 - 2 * q + 2 + 4 * h ^ 2 * (6 * q ^ 2 - 3 * q + 1)

/-- The coefficient of the first derivative in one direction: the Reeb components are `b` in this
direction and `c` in the orthogonal one, the derivative itself is `g`. -/
def driftCoeff (h x b c g : ℝ) : ℝ :=
  (coeffBU h x * (slope h x * b - 2 * h * x * c) +
      coeffBV h x * (-2 * h * x * b - slope h x * c) +
      coeffUU h x * (g - 2 * x * total h x * b)) / denom h x +
    h * rest h x / (total h x * denom h x) * (2 * x * total h x * b - g)

theorem total_pos {h x : ℝ} (hx : x ^ 2 ≤ 1 + h ^ 2) : 0 < total h x := by
  unfold total
  linarith

theorem slope_pos {h x : ℝ} (hx : x ^ 2 ≤ 1 + h ^ 2) : 0 < slope h x := by
  unfold slope
  nlinarith [total_pos hx, sq_nonneg h, mul_nonneg (sq_nonneg h) (sub_nonneg.2 hx)]

theorem denom_pos {h x : ℝ} (hx : x ^ 2 ≤ 1 + h ^ 2) : 0 < denom h x := by
  unfold denom
  have := slope_pos hx
  positivity

theorem contactCoeff_add_rest_nonneg {h x : ℝ} (hx : x ^ 2 ≤ 1 + h ^ 2) :
    0 ≤ contactCoeff h x * total h x + (1 + h ^ 2 - x ^ 2) * rest h x := by
  set q := 1 + h ^ 2 - x ^ 2 with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 + h ^ 2 := by nlinarith [sq_nonneg x]
  have e : (1 + 2 * h ^ 2) * (contactCoeff h x * total h x + q * rest h x) =
      2 * q ^ 3 + 10 * q ^ 2 - 6 * q + 2 + h ^ 2 * (-16 * q ^ 3 + 96 * q ^ 2 - 36 * q + 8) +
        h ^ 4 * (24 * q ^ 3 + 120 * q ^ 2 - 48 * q + 8) := by
    have hK : (1 + 2 * h ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [contactCoeff, rest, total, ← hq]
    rw [show (2 + h ^ 2 - x ^ 2 : ℝ) = 1 + q by rw [hq]; ring]
    field_simp
    ring
  have h1 : q ^ 2 * h ^ 2 * q ≤ q ^ 2 * h ^ 2 * (1 + h ^ 2) :=
    mul_le_mul_of_nonneg_left hq1 (by positivity)
  have a1 : 0 ≤ 2 * q ^ 3 + 10 * q ^ 2 - 6 * q + 2 := by
    nlinarith [pow_nonneg hq0 3, sq_nonneg (q - 3 / 10)]
  have a2 : 0 ≤ h ^ 2 * (80 * q ^ 2 - 36 * q + 8) :=
    mul_nonneg (sq_nonneg h) (by nlinarith [sq_nonneg (q - 9 / 40)])
  have a3 : 0 ≤ h ^ 4 * (24 * q ^ 3 + 104 * q ^ 2 - 48 * q + 8) :=
    mul_nonneg (by positivity) (by nlinarith [pow_nonneg hq0 3, sq_nonneg (q - 3 / 13)])
  refine nonneg_of_mul_nonneg_right (a := 1 + 2 * h ^ 2) ?_ (by positivity)
  rw [e]
  linarith [h1, a1, a2, a3]

/-- The relation between the coefficients that makes the remainder a multiple of `ξ²`. -/
theorem coeff_relation (h x : ℝ) :
    4 * h ^ 3 * x ^ 2 - x * slope h x * coeffBU h x + 2 * h * x ^ 2 * coeffBV h x +
      x ^ 2 * total h x * coeffUU h x = x ^ 2 * h * rest h x := by
  have hK : (1 + 2 * h ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [slope, coeffBU, coeffBV, coeffUU, rest, total]
  field_simp
  ring

/-- The Laplacian of the potential as a nonnegative part and a drift. -/
theorem decomposition {h x b c T1 T2 S gx gy σ : ℝ} (hle : x ^ 2 ≤ 1 + h ^ 2)
    (hT : T1 ^ 2 + T2 ^ 2 = (1 + h ^ 2 - x ^ 2) * S)
    (g₁ : gx = x * total h x * b + slope h x * T2 - 2 * h * x * T1)
    (g₂ : gy = x * total h x * c + slope h x * T1 + 2 * h * x * T2) :
    h * total h x * (b ^ 2 + c ^ 2) + coeffBU h x * (b * T2 + c * T1) +
        coeffBV h x * (b * T1 - c * T2) + coeffUU h x * (T1 ^ 2 + T2 ^ 2) + h * σ * S =
      h * (S * (σ * total h x + (1 + h ^ 2 - x ^ 2) * rest h x) / total h x +
          total h x * slope h x ^ 2 * (b ^ 2 + c ^ 2) / denom h x) +
        (driftCoeff h x b c gx * gx + driftCoeff h x c (-b) gy * gy) := by
  have hD : denom h x ≠ 0 := (denom_pos hle).ne'
  have hQ := (total_pos hle).ne'
  have hrel := coeff_relation h x
  have hDeq : denom h x = slope h x ^ 2 + 4 * h ^ 2 * x ^ 2 := rfl
  simp only [driftCoeff]
  subst g₁ g₂
  generalize denom h x = D at hD hDeq ⊢
  generalize coeffBU h x = cU at hrel ⊢
  generalize coeffBV h x = cV at hrel ⊢
  generalize coeffUU h x = cW at hrel ⊢
  generalize rest h x = R at hrel ⊢
  generalize total h x = Q at hQ hrel ⊢
  generalize slope h x = E at hDeq hrel ⊢
  field_simp
  subst hDeq
  linear_combination (h * R * (E ^ 2 + 4 * h ^ 2 * x ^ 2)) * hT +
    (b ^ 2 + c ^ 2) * Q ^ 2 * hrel

/-- The Laplacian of `η`. -/
theorem laplacian_height {h x hx hy xx xy b c T1 T2 S hxx hxy hyy xxy bx by' cx cy : ℝ}
    (e₁ : hx = b * x + (1 + 2 * h ^ 2) * T2) (e₂ : hy = c * x + (1 + 2 * h ^ 2) * T1)
    (e₃ : xx = b * h + T1 + 2 * h * x * T2) (e₄ : xy = c * h - T2 + 2 * h * x * T1)
    (hA : cx - by' = 2 * (1 + 2 * h ^ 2) * S) (hsymm : cy + bx = 0)
    (d₁y : 4 * h * hy * xx + (1 + 2 * h ^ 2) * xxy =
      by' * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        b * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hy - 4 * h * x * xy) + hyy - cy * x - c * xy +
        2 * (hy * x + h * xy) * hx + 2 * h * x * hxy)
    (d₂x : 4 * h * hx * xy + (1 + 2 * h ^ 2) * xxy =
      cx * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        c * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hx - 4 * h * x * xx) - hxx + bx * x + b * xx +
        2 * (hx * x + h * xx) * hy + 2 * h * x * hxy) :
    hxx + hyy = h * (b ^ 2 + c ^ 2) + 4 * h * x * (b * T2 + c * T1) +
      2 * (x ^ 2 - h ^ 2) * (b * T1 - c * T2) + 6 * h * (1 + 2 * h ^ 2) * (T1 ^ 2 + T2 ^ 2) +
      2 * (1 + 2 * h ^ 2) * h * S * (1 + 2 * h ^ 2 - 2 * x ^ 2) := by
  subst e₁ e₂ e₃ e₄
  linear_combination d₂x - d₁y + x * hsymm + (h + 2 * h ^ 3 - 2 * h * x ^ 2) * hA

/-- The Laplacian of `ξ`. -/
theorem laplacian_level {h x hx hy xx xy b c T1 T2 S hxx hxy hyy xxx xyy bx by' cx cy : ℝ}
    (e₁ : hx = b * x + (1 + 2 * h ^ 2) * T2) (e₂ : hy = c * x + (1 + 2 * h ^ 2) * T1)
    (e₃ : xx = b * h + T1 + 2 * h * x * T2) (e₄ : xy = c * h - T2 + 2 * h * x * T1)
    (hA : cx - by' = 2 * (1 + 2 * h ^ 2) * S) (hsymm : cy + bx = 0)
    (d₁x : 4 * h * hx * xx + (1 + 2 * h ^ 2) * xxx =
      bx * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        b * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hx - 4 * h * x * xx) + hxy - cx * x - c * xx +
        2 * (hx * x + h * xx) * hx + 2 * h * x * hxx)
    (d₂y : 4 * h * hy * xy + (1 + 2 * h ^ 2) * xyy =
      cy * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        c * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hy - 4 * h * x * xy) - hxy + by' * x + b * xy +
        2 * (hy * x + h * xy) * hy + 2 * h * x * hyy)
    (hh : hxx + hyy = h * (b ^ 2 + c ^ 2) + 4 * h * x * (b * T2 + c * T1) +
      2 * (x ^ 2 - h ^ 2) * (b * T1 - c * T2) + 6 * h * (1 + 2 * h ^ 2) * (T1 ^ 2 + T2 ^ 2) +
      2 * (1 + 2 * h ^ 2) * h * S * (1 + 2 * h ^ 2 - 2 * x ^ 2)) :
    xxx + xyy = x * (b ^ 2 + c ^ 2) + 2 * x * (1 + 6 * h ^ 2) * (T1 ^ 2 + T2 ^ 2) +
      ((6 * h ^ 2 + 8 * h ^ 4 + 2 * x ^ 2) * (b * T2 + c * T1) +
          2 * h * x * (-2 * (1 + h ^ 2 - x ^ 2)) * (b * T1 - c * T2)) / (1 + 2 * h ^ 2) +
      (-2 * x + 4 * h ^ 2 * x * (1 + 2 * h ^ 2 - 2 * x ^ 2)) * S := by
  have hK : (1 + 2 * h ^ 2 : ℝ) ≠ 0 := by positivity
  subst e₁ e₂ e₃ e₄
  field_simp
  linear_combination d₁x + d₂y + (h + 2 * h ^ 3 - 2 * h * x ^ 2) * hsymm - x * hA +
    2 * h * x * hh

/-- The Laplacian of the potential in the contact and the Reeb parts. -/
theorem laplacian_potential {h x hx hy xx xy b c T1 T2 S hxx hyy xxx xyy : ℝ}
    (e₁ : hx = b * x + (1 + 2 * h ^ 2) * T2) (e₂ : hy = c * x + (1 + 2 * h ^ 2) * T1)
    (e₃ : xx = b * h + T1 + 2 * h * x * T2) (e₄ : xy = c * h - T2 + 2 * h * x * T1)
    (hh : hxx + hyy = h * (b ^ 2 + c ^ 2) + 4 * h * x * (b * T2 + c * T1) +
      2 * (x ^ 2 - h ^ 2) * (b * T1 - c * T2) + 6 * h * (1 + 2 * h ^ 2) * (T1 ^ 2 + T2 ^ 2) +
      2 * (1 + 2 * h ^ 2) * h * S * (1 + 2 * h ^ 2 - 2 * x ^ 2))
    (hxi : xxx + xyy = x * (b ^ 2 + c ^ 2) + 2 * x * (1 + 6 * h ^ 2) * (T1 ^ 2 + T2 ^ 2) +
      ((6 * h ^ 2 + 8 * h ^ 4 + 2 * x ^ 2) * (b * T2 + c * T1) +
          2 * h * x * (-2 * (1 + h ^ 2 - x ^ 2)) * (b * T1 - c * T2)) / (1 + 2 * h ^ 2) +
      (-2 * x + 4 * h ^ 2 * x * (1 + 2 * h ^ 2 - 2 * x ^ 2)) * S) :
    potentialDeriv₂ h x hx xx hxx xxx + potentialDeriv₂ h x hy xy hyy xyy =
      h * total h x * (b ^ 2 + c ^ 2) + coeffBU h x * (b * T2 + c * T1) +
        coeffBV h x * (b * T1 - c * T2) + coeffUU h x * (T1 ^ 2 + T2 ^ 2) +
        h * contactCoeff h x * S := by
  have hK : (1 + 2 * h ^ 2 : ℝ) ≠ 0 := by positivity
  obtain rfl : hyy = _ := eq_sub_of_add_eq' hh
  obtain rfl : xyy = _ := eq_sub_of_add_eq' hxi
  subst e₁ e₂ e₃ e₄
  simp only [potentialDeriv₂, coeffBU, coeffBV, coeffUU, contactCoeff, total]
  field_simp
  ring

/-- **The inequality.**  The letters are the values of `η`, `ξ`, their first and second
derivatives, the derivatives of `a` and the square of the contact part, with the equations
differentiated once. -/
theorem mul_le_mul_laplacian_potential {h x hx hy xx xy b c T1 T2 S hxx hxy hyy xxx xxy xyy bx by'
    cx cy : ℝ} (hle : x ^ 2 ≤ 1 + h ^ 2) (hS : 0 ≤ S)
    (hT : T1 ^ 2 + T2 ^ 2 = (1 + h ^ 2 - x ^ 2) * S)
    (e₁ : hx = b * x + (1 + 2 * h ^ 2) * T2) (e₂ : hy = c * x + (1 + 2 * h ^ 2) * T1)
    (e₃ : xx = b * h + T1 + 2 * h * x * T2) (e₄ : xy = c * h - T2 + 2 * h * x * T1)
    (hA : cx - by' = 2 * (1 + 2 * h ^ 2) * S) (hsymm : cy + bx = 0)
    (d₁y : 4 * h * hy * xx + (1 + 2 * h ^ 2) * xxy =
      by' * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        b * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hy - 4 * h * x * xy) + hyy - cy * x - c * xy +
        2 * (hy * x + h * xy) * hx + 2 * h * x * hxy)
    (d₂x : 4 * h * hx * xy + (1 + 2 * h ^ 2) * xxy =
      cx * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        c * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hx - 4 * h * x * xx) - hxx + bx * x + b * xx +
        2 * (hx * x + h * xx) * hy + 2 * h * x * hxy)
    (d₁x : 4 * h * hx * xx + (1 + 2 * h ^ 2) * xxx =
      bx * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        b * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hx - 4 * h * x * xx) + hxy - cx * x - c * xx +
        2 * (hx * x + h * xx) * hx + 2 * h * x * hxx)
    (d₂y : 4 * h * hy * xy + (1 + 2 * h ^ 2) * xyy =
      cy * (h + 2 * h ^ 3 - 2 * h * x ^ 2) +
        c * ((1 + 6 * h ^ 2 - 2 * x ^ 2) * hy - 4 * h * x * xy) - hxy + by' * x + b * xy +
        2 * (hy * x + h * xy) * hy + 2 * h * x * hyy) :
    potential h x *
        (driftCoeff h x b c (potentialDeriv h x hx xx) * potentialDeriv h x hx xx +
          driftCoeff h x c (-b) (potentialDeriv h x hy xy) * potentialDeriv h x hy xy) ≤
      potential h x *
        (potentialDeriv₂ h x hx xx hxx xxx + potentialDeriv₂ h x hy xy hyy xyy) := by
  have hh := laplacian_height e₁ e₂ e₃ e₄ hA hsymm d₁y d₂x
  have hxi := laplacian_level e₁ e₂ e₃ e₄ hA hsymm d₁x d₂y hh
  have g₁ : potentialDeriv h x hx xx = x * total h x * b + slope h x * T2 - 2 * h * x * T1 := by
    simp only [potentialDeriv, total, slope, e₁, e₃]
    ring
  have g₂ : potentialDeriv h x hy xy =
      x * total h x * c + slope h x * T1 + 2 * h * x * T2 := by
    simp only [potentialDeriv, total, slope, e₂, e₄]
    ring
  rw [laplacian_potential e₁ e₂ e₃ e₄ hh hxi,
    decomposition (σ := contactCoeff h x) hle hT g₁ g₂, mul_add (potential h x) (h * _)]
  refine le_add_of_nonneg_left ?_
  rw [show potential h x = h * total h x from rfl]
  have h1 : 0 ≤ S * (contactCoeff h x * total h x + (1 + h ^ 2 - x ^ 2) * rest h x) / total h x :=
    div_nonneg (mul_nonneg hS (contactCoeff_add_rest_nonneg hle)) (total_pos hle).le
  have h2 : 0 ≤ total h x * slope h x ^ 2 * (b ^ 2 + c ^ 2) / denom h x :=
    div_nonneg (mul_nonneg (mul_nonneg (total_pos hle).le (sq_nonneg _)) (by positivity))
      (denom_pos hle).le
  exact (mul_nonneg (mul_nonneg (mul_self_nonneg h) (total_pos hle).le)
    (add_nonneg h1 h2)).trans_eq (by ring)

end EmbeddedContact.Hyperboloid.Identity

end

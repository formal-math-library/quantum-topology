/-
The curl, gradient and divergence system twisted by the cross product, on the torus.
-/
import Canon.Lemmas.Analysis.TorusFourierDeriv
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The curl, gradient and divergence system twisted by the cross product

On functions with values in `ℝ³` or `ℂ³`, replace each partial derivative `∂ⱼ` by
`∂ⱼ + s eⱼ ×`, the cross product with the `j`-th coordinate vector, in the system
`curl a - grad b = μ a`, `div a = μ b` for three functions `a₀`, `a₁`, `a₂` and a function `b`.
This is the eigenvalue equation of the odd signature operator of the `SU(2)`-connection
`s (E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2` on the flat three-torus, in the coordinates of `su(2)` in
which the brackets with the `Eⱼ / 2` are cross products.

## Main results

* `UnitAddTorus.cross_symbol_eq_zero`: the equations of a mode, with purely imaginary `z` in
  place of the derivatives (`z = 2 π i n` for the Fourier mode `n`), have only the solution zero
  when `(|μ| + 2 |s|) ^ 2 < |z| ^ 2`.
* `UnitAddTorus.eq_of_cross_curl_sub_grad_eq_mul`: on the torus the solutions with
  `(|μ| + 2 |s|) ^ 2 < 4 π ^ 2` are constant.
* `UnitAddTorus.eq_of_periodic_cross_curl_sub_grad_eq_mul`,
  `UnitAddTorus.eq_of_periodic_cross_curl_sub_grad_eq_smul`: the same for periodic functions on
  `ℝ³`, with values in `ℂ³` and in a normed space with three coordinates in which the twisting
  operators are the cross products.
-/

open MeasureTheory Matrix

namespace UnitAddTorus

/-- The algebra behind `cross_symbol_eq_zero`, in a commutative ring: the equations of a mode
and their conjugates give the equality of the squared norms of the two sides. -/
private theorem cross_symbol_ring {R : Type*} [CommRing R] (μ s z0 z1 z2 : R)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 b0 b1 b2 : R)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 d0 d1 d2 : R)
    (h00 : (z1 * a20 - z2 * a10 - z0 * b0) + s * (a22 + a11) = μ * a00)
    (h01 : (z1 * a21 - z2 * a11 - z0 * b1) + s * (-a10 + b2) = μ * a01)
    (h02 : (z1 * a22 - z2 * a12 - z0 * b2) + s * (-a20 - b1) = μ * a02)
    (h10 : (z2 * a00 - z0 * a20 - z1 * b0) + s * (-a01 - b2) = μ * a10)
    (h11 : (z2 * a01 - z0 * a21 - z1 * b1) + s * (a00 + a22) = μ * a11)
    (h12 : (z2 * a02 - z0 * a22 - z1 * b2) + s * (-a21 + b0) = μ * a12)
    (h20 : (z0 * a10 - z1 * a00 - z2 * b0) + s * (-a02 + b1) = μ * a20)
    (h21 : (z0 * a11 - z1 * a01 - z2 * b1) + s * (-a12 - b0) = μ * a21)
    (h22 : (z0 * a12 - z1 * a02 - z2 * b2) + s * (a11 + a00) = μ * a22)
    (hb0 : (z0 * a00 + z1 * a10 + z2 * a20) + s * (a12 - a21) = μ * b0)
    (hb1 : (z0 * a01 + z1 * a11 + z2 * a21) + s * (-a02 + a20) = μ * b1)
    (hb2 : (z0 * a02 + z1 * a12 + z2 * a22) + s * (a01 - a10) = μ * b2)
    (g00 : -z1 * c20 - -z2 * c10 - -z0 * d0 + s * (c22 + c11) = μ * c00)
    (g01 : -z1 * c21 - -z2 * c11 - -z0 * d1 + s * (-c10 + d2) = μ * c01)
    (g02 : -z1 * c22 - -z2 * c12 - -z0 * d2 + s * (-c20 - d1) = μ * c02)
    (g10 : -z2 * c00 - -z0 * c20 - -z1 * d0 + s * (-c01 - d2) = μ * c10)
    (g11 : -z2 * c01 - -z0 * c21 - -z1 * d1 + s * (c00 + c22) = μ * c11)
    (g12 : -z2 * c02 - -z0 * c22 - -z1 * d2 + s * (-c21 + d0) = μ * c12)
    (g20 : -z0 * c10 - -z1 * c00 - -z2 * d0 + s * (-c02 + d1) = μ * c20)
    (g21 : -z0 * c11 - -z1 * c01 - -z2 * d1 + s * (-c12 - d0) = μ * c21)
    (g22 : -z0 * c12 - -z1 * c02 - -z2 * d2 + s * (c11 + c00) = μ * c22)
    (gb0 : -z0 * c00 + -z1 * c10 + -z2 * c20 + s * (c12 - c21) = μ * d0)
    (gb1 : -z0 * c01 + -z1 * c11 + -z2 * c21 + s * (-c02 + c20) = μ * d1)
    (gb2 : -z0 * c02 + -z1 * c12 + -z2 * c22 + s * (c01 - c10) = μ * d2) :
    -(z0 ^ 2 + z1 ^ 2 + z2 ^ 2) * (a00 * c00 + a01 * c01 + a02 * c02 + a10 * c10 + a11 * c11 + a12
      * c12 + a20 * c20 + a21 * c21 + a22 * c22 + b0 * d0 + b1 * d1 + b2 * d2) = (μ ^ 2 + 2 * s ^
      2) * (a00 * c00 + a01 * c01 + a02 * c02 + a10 * c10 + a11 * c11 + a12 * c12 + a20 * c20 +
      a21 * c21 + a22 * c22 + b0 * d0 + b1 * d1 + b2 * d2) + (s ^ 2 - 2 * μ * s) * (c00 * (a22 +
      a11) + c01 * (-a10 + b2) + c02 * (-a20 - b1) + c10 * (-a01 - b2) + c11 * (a00 + a22) + c12 *
      (-a21 + b0) + c20 * (-a02 + b1) + c21 * (-a12 - b0) + c22 * (a11 + a00) + d0 * (a12 - a21) +
      d1 * (-a02 + a20) + d2 * (a01 - a10)) := by
  linear_combination (-(z1 * c20 - z2 * c10 - z0 * d0)) * h00 + (-(z1 * c21 - z2 * c11 - z0 * d1))
    * h01 + (-(z1 * c22 - z2 * c12 - z0 * d2)) * h02 + (-(z2 * c00 - z0 * c20 - z1 * d0)) * h10 +
    (-(z2 * c01 - z0 * c21 - z1 * d1)) * h11 + (-(z2 * c02 - z0 * c22 - z1 * d2)) * h12 + (-(z0 *
    c10 - z1 * c00 - z2 * d0)) * h20 + (-(z0 * c11 - z1 * c01 - z2 * d1)) * h21 + (-(z0 * c12 - z1
    * c02 - z2 * d2)) * h22 + (-(z0 * c00 + z1 * c10 + z2 * c20)) * hb0 + (-(z0 * c01 + z1 * c11 +
    z2 * c21)) * hb1 + (-(z0 * c02 + z1 * c12 + z2 * c22)) * hb2 + (μ * a00 - s * (a22 + a11)) *
    g00 + (μ * a01 - s * (-a10 + b2)) * g01 + (μ * a02 - s * (-a20 - b1)) * g02 + (μ * a10 - s *
    (-a01 - b2)) * g10 + (μ * a11 - s * (a00 + a22)) * g11 + (μ * a12 - s * (-a21 + b0)) * g12 +
    (μ * a20 - s * (-a02 + b1)) * g20 + (μ * a21 - s * (-a12 - b0)) * g21 + (μ * a22 - s * (a11 +
    a00)) * g22 + (μ * b0 - s * (a12 - a21)) * gb0 + (μ * b1 - s * (-a02 + a20)) * gb1 + (μ * b2 -
    s * (a01 - a10)) * gb2

/-- The operator `L + 1` of the cross-twisted system is three times a projection. -/
private theorem cross_symbol_sq_add {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 b0 b1 b2 : R)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 d0 d1 d2 : R) :
    (a22 + a11 + a00) * (c22 + c11 + c00) + (-a10 + b2 + a01) * (-c10 + d2 + c01) + (-a20 - b1 +
      a02) * (-c20 - d1 + c02) + (-a01 - b2 + a10) * (-c01 - d2 + c10) + (a00 + a22 + a11) * (c00
      + c22 + c11) + (-a21 + b0 + a12) * (-c21 + d0 + c12) + (-a02 + b1 + a20) * (-c02 + d1 + c20)
      + (-a12 - b0 + a21) * (-c12 - d0 + c21) + (a11 + a00 + a22) * (c11 + c00 + c22) + (a12 - a21
      + b0) * (c12 - c21 + d0) + (-a02 + a20 + b1) * (-c02 + c20 + d1) + (a01 - a10 + b2) * (c01 -
      c10 + d2) = 3 * ((a00 * c00 + a01 * c01 + a02 * c02 + a10 * c10 + a11 * c11 + a12 * c12 +
      a20 * c20 + a21 * c21 + a22 * c22 + b0 * d0 + b1 * d1 + b2 * d2) + (c00 * (a22 + a11) + c01
      * (-a10 + b2) + c02 * (-a20 - b1) + c10 * (-a01 - b2) + c11 * (a00 + a22) + c12 * (-a21 +
      b0) + c20 * (-a02 + b1) + c21 * (-a12 - b0) + c22 * (a11 + a00) + d0 * (a12 - a21) + d1 *
      (-a02 + a20) + d2 * (a01 - a10))) := by
  ring

/-- The operator `2 - L` of the cross-twisted system is three times a projection. -/
private theorem cross_symbol_sq_sub {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 b0 b1 b2 : R)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 d0 d1 d2 : R) :
    (2 * a00 - (a22 + a11)) * (2 * c00 - (c22 + c11)) + (2 * a01 - (-a10 + b2)) * (2 * c01 - (-c10
      + d2)) + (2 * a02 - (-a20 - b1)) * (2 * c02 - (-c20 - d1)) + (2 * a10 - (-a01 - b2)) * (2 *
      c10 - (-c01 - d2)) + (2 * a11 - (a00 + a22)) * (2 * c11 - (c00 + c22)) + (2 * a12 - (-a21 +
      b0)) * (2 * c12 - (-c21 + d0)) + (2 * a20 - (-a02 + b1)) * (2 * c20 - (-c02 + d1)) + (2 *
      a21 - (-a12 - b0)) * (2 * c21 - (-c12 - d0)) + (2 * a22 - (a11 + a00)) * (2 * c22 - (c11 +
      c00)) + (2 * b0 - (a12 - a21)) * (2 * d0 - (c12 - c21)) + (2 * b1 - (-a02 + a20)) * (2 * d1
      - (-c02 + c20)) + (2 * b2 - (a01 - a10)) * (2 * d2 - (c01 - c10)) = 3 * (2 * (a00 * c00 +
      a01 * c01 + a02 * c02 + a10 * c10 + a11 * c11 + a12 * c12 + a20 * c20 + a21 * c21 + a22 *
      c22 + b0 * d0 + b1 * d1 + b2 * d2) - (c00 * (a22 + a11) + c01 * (-a10 + b2) + c02 * (-a20 -
      b1) + c10 * (-a01 - b2) + c11 * (a00 + a22) + c12 * (-a21 + b0) + c20 * (-a02 + b1) + c21 *
      (-a12 - b0) + c22 * (a11 + a00) + d0 * (a12 - a21) + d1 * (-a02 + a20) + d2 * (a01 - a10)))
      := by
  ring

/-- The last step of `cross_symbol_eq_zero`: the squared norm `N` of a mode vanishes. -/
private theorem eq_zero_of_cross_bounds {μ s d N R1 R2 : ℝ} (hμs : (|μ| + 2 * |s|) ^ 2 < d)
    (hN : 0 ≤ N) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2)
    (E1 : 3 * d * N = 3 * (μ ^ 2 + 2 * s ^ 2) * N + (s ^ 2 - 2 * μ * s) * (R1 - 3 * N))
    (E2 : 3 * d * N = 3 * (μ ^ 2 + 2 * s ^ 2) * N + (s ^ 2 - 2 * μ * s) * (6 * N - R2)) :
    N = 0 := by
  by_contra hne
  have hpos : 0 < N := lt_of_le_of_ne hN (Ne.symm hne)
  have key : μ * s ≤ |μ| * |s| := by
    rw [← abs_mul]
    exact le_abs_self _
  have key' : -(|μ| * |s|) ≤ μ * s := by
    rw [← abs_mul]
    exact neg_abs_le _
  have e : (|μ| + 2 * |s|) ^ 2 = μ ^ 2 + 4 * (|μ| * |s|) + 4 * s ^ 2 := by
    rw [add_sq, mul_pow, sq_abs, sq_abs]
    ring
  have hb : d * N ≤ (|μ| + 2 * |s|) ^ 2 * N := by
    rcases le_or_gt (s ^ 2 - 2 * μ * s) 0 with h | h
    · have h0 := mul_nonpos_of_nonpos_of_nonneg h hR1
      have h1 : d * N ≤ (μ + s) ^ 2 * N := by nlinarith
      have h2 : (μ + s) ^ 2 ≤ (|μ| + 2 * |s|) ^ 2 := by
        rw [e]
        nlinarith [sq_nonneg s, mul_nonneg (abs_nonneg μ) (abs_nonneg s)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hN)
    · have h0 := mul_nonneg h.le hR2
      have h1 : d * N ≤ (μ - 2 * s) ^ 2 * N := by nlinarith
      have h2 : (μ - 2 * s) ^ 2 ≤ (|μ| + 2 * |s|) ^ 2 := by
        rw [e]
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hN)
  exact absurd (mul_lt_mul_of_pos_right hμs hpos) (not_lt.mpr hb)

/-- **A mode of the cross-twisted system.**  Let `z₀`, `z₁`, `z₂` be purely imaginary numbers with
`|z| ^ 2 = d`, and let the twelve complex numbers `a i m` and `b m` satisfy the equations of the
curl, gradient and divergence system in which `∂ⱼ` is replaced by `zⱼ + s eⱼ ×`, for the
eigenvalue `μ`.  If `(|μ| + 2 |s|) ^ 2 < d` they all vanish: the part with the `zⱼ` multiplies
the norm by `√d`, and the part with the cross products, an operator with the eigenvalues `2` and
`-1`, moves `μ` by at most `2 |s|`. -/
theorem cross_symbol_eq_zero {μ s d : ℝ} {z0 z1 z2 : ℂ}
    (hz0 : (starRingEnd ℂ) z0 = -z0) (hz1 : (starRingEnd ℂ) z1 = -z1)
    (hz2 : (starRingEnd ℂ) z2 = -z2) (hd : -(z0 ^ 2 + z1 ^ 2 + z2 ^ 2) = (d : ℂ))
    (hμs : (|μ| + 2 * |s|) ^ 2 < d)
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 b0 b1 b2 : ℂ}
    (h00 : (z1 * a20 - z2 * a10 - z0 * b0) + s * (a22 + a11) = μ * a00)
    (h01 : (z1 * a21 - z2 * a11 - z0 * b1) + s * (-a10 + b2) = μ * a01)
    (h02 : (z1 * a22 - z2 * a12 - z0 * b2) + s * (-a20 - b1) = μ * a02)
    (h10 : (z2 * a00 - z0 * a20 - z1 * b0) + s * (-a01 - b2) = μ * a10)
    (h11 : (z2 * a01 - z0 * a21 - z1 * b1) + s * (a00 + a22) = μ * a11)
    (h12 : (z2 * a02 - z0 * a22 - z1 * b2) + s * (-a21 + b0) = μ * a12)
    (h20 : (z0 * a10 - z1 * a00 - z2 * b0) + s * (-a02 + b1) = μ * a20)
    (h21 : (z0 * a11 - z1 * a01 - z2 * b1) + s * (-a12 - b0) = μ * a21)
    (h22 : (z0 * a12 - z1 * a02 - z2 * b2) + s * (a11 + a00) = μ * a22)
    (hb0 : (z0 * a00 + z1 * a10 + z2 * a20) + s * (a12 - a21) = μ * b0)
    (hb1 : (z0 * a01 + z1 * a11 + z2 * a21) + s * (-a02 + a20) = μ * b1)
    (hb2 : (z0 * a02 + z1 * a12 + z2 * a22) + s * (a01 - a10) = μ * b2) :
    a00 = 0 ∧ a01 = 0 ∧ a02 = 0 ∧ a10 = 0 ∧ a11 = 0 ∧ a12 = 0 ∧ a20 = 0 ∧ a21 = 0 ∧ a22 = 0 ∧
      b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
  have g00 := congrArg (starRingEnd ℂ) h00
  have g01 := congrArg (starRingEnd ℂ) h01
  have g02 := congrArg (starRingEnd ℂ) h02
  have g10 := congrArg (starRingEnd ℂ) h10
  have g11 := congrArg (starRingEnd ℂ) h11
  have g12 := congrArg (starRingEnd ℂ) h12
  have g20 := congrArg (starRingEnd ℂ) h20
  have g21 := congrArg (starRingEnd ℂ) h21
  have g22 := congrArg (starRingEnd ℂ) h22
  have gb0 := congrArg (starRingEnd ℂ) hb0
  have gb1 := congrArg (starRingEnd ℂ) hb1
  have gb2 := congrArg (starRingEnd ℂ) hb2
  simp only [map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, hz0, hz1, hz2]
    at g00 g01 g02 g10 g11 g12 g20 g21 g22 gb0 gb1 gb2
  have K := cross_symbol_ring (μ : ℂ) (s : ℂ) z0 z1 z2 a00 a01 a02 a10 a11 a12 a20 a21 a22 b0 b1
    b2 ((starRingEnd ℂ) a00) ((starRingEnd ℂ) a01) ((starRingEnd ℂ) a02) ((starRingEnd ℂ) a10)
    ((starRingEnd ℂ) a11) ((starRingEnd ℂ) a12) ((starRingEnd ℂ) a20) ((starRingEnd ℂ) a21)
    ((starRingEnd ℂ) a22) ((starRingEnd ℂ) b0) ((starRingEnd ℂ) b1) ((starRingEnd ℂ) b2) h00 h01
    h02 h10 h11 h12 h20 h21 h22 hb0 hb1 hb2 g00 g01 g02 g10 g11 g12 g20 g21 g22 gb0 gb1 gb2
  have I3 := cross_symbol_sq_add a00 a01 a02 a10 a11 a12 a20 a21 a22 b0 b1 b2 ((starRingEnd ℂ)
    a00) ((starRingEnd ℂ) a01) ((starRingEnd ℂ) a02) ((starRingEnd ℂ) a10) ((starRingEnd ℂ) a11)
    ((starRingEnd ℂ) a12) ((starRingEnd ℂ) a20) ((starRingEnd ℂ) a21) ((starRingEnd ℂ) a22)
    ((starRingEnd ℂ) b0) ((starRingEnd ℂ) b1) ((starRingEnd ℂ) b2)
  have I4 := cross_symbol_sq_sub a00 a01 a02 a10 a11 a12 a20 a21 a22 b0 b1 b2 ((starRingEnd ℂ)
    a00) ((starRingEnd ℂ) a01) ((starRingEnd ℂ) a02) ((starRingEnd ℂ) a10) ((starRingEnd ℂ) a11)
    ((starRingEnd ℂ) a12) ((starRingEnd ℂ) a20) ((starRingEnd ℂ) a21) ((starRingEnd ℂ) a22)
    ((starRingEnd ℂ) b0) ((starRingEnd ℂ) b1) ((starRingEnd ℂ) b2)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Complex.normSq a00 + Complex.normSq a01 + Complex.normSq a02 +
    Complex.normSq a10 + Complex.normSq a11 + Complex.normSq a12 + Complex.normSq a20 +
    Complex.normSq a21 + Complex.normSq a22 + Complex.normSq b0 + Complex.normSq b1 +
    Complex.normSq b2 := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ, R1 = Complex.normSq (a22 + a11 + a00) + Complex.normSq (-a10 + b2 +
    a01) + Complex.normSq (-a20 - b1 + a02) + Complex.normSq (-a01 - b2 + a10) + Complex.normSq
    (a00 + a22 + a11) + Complex.normSq (-a21 + b0 + a12) + Complex.normSq (-a02 + b1 + a20) +
    Complex.normSq (-a12 - b0 + a21) + Complex.normSq (a11 + a00 + a22) + Complex.normSq (a12 -
    a21 + b0) + Complex.normSq (-a02 + a20 + b1) + Complex.normSq (a01 - a10 + b2) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℝ, R2 = Complex.normSq (2 * a00 - (a22 + a11)) + Complex.normSq (2 *
    a01 - (-a10 + b2)) + Complex.normSq (2 * a02 - (-a20 - b1)) + Complex.normSq (2 * a10 - (-a01
    - b2)) + Complex.normSq (2 * a11 - (a00 + a22)) + Complex.normSq (2 * a12 - (-a21 + b0)) +
    Complex.normSq (2 * a20 - (-a02 + b1)) + Complex.normSq (2 * a21 - (-a12 - b0)) +
    Complex.normSq (2 * a22 - (a11 + a00)) + Complex.normSq (2 * b0 - (a12 - a21)) +
    Complex.normSq (2 * b1 - (-a02 + a20)) + Complex.normSq (2 * b2 - (a01 - a10)) := ⟨_, rfl⟩
  have eN : a00 * (starRingEnd ℂ) a00 + a01 * (starRingEnd ℂ) a01 + a02 * (starRingEnd ℂ) a02 +
    a10 * (starRingEnd ℂ) a10 + a11 * (starRingEnd ℂ) a11 + a12 * (starRingEnd ℂ) a12 + a20 *
    (starRingEnd ℂ) a20 + a21 * (starRingEnd ℂ) a21 + a22 * (starRingEnd ℂ) a22 + b0 *
    (starRingEnd ℂ) b0 + b1 * (starRingEnd ℂ) b1 + b2 * (starRingEnd ℂ) b2 = (N : ℂ) := by
    rw [hN]
    simp only [Complex.ofReal_add, ← Complex.mul_conj]
  have e1 : (a22 + a11 + a00) * ((starRingEnd ℂ) a22 + (starRingEnd ℂ) a11 + (starRingEnd ℂ) a00)
    + (-a10 + b2 + a01) * (-(starRingEnd ℂ) a10 + (starRingEnd ℂ) b2 + (starRingEnd ℂ) a01) +
    (-a20 - b1 + a02) * (-(starRingEnd ℂ) a20 - (starRingEnd ℂ) b1 + (starRingEnd ℂ) a02) + (-a01
    - b2 + a10) * (-(starRingEnd ℂ) a01 - (starRingEnd ℂ) b2 + (starRingEnd ℂ) a10) + (a00 + a22 +
    a11) * ((starRingEnd ℂ) a00 + (starRingEnd ℂ) a22 + (starRingEnd ℂ) a11) + (-a21 + b0 + a12) *
    (-(starRingEnd ℂ) a21 + (starRingEnd ℂ) b0 + (starRingEnd ℂ) a12) + (-a02 + b1 + a20) *
    (-(starRingEnd ℂ) a02 + (starRingEnd ℂ) b1 + (starRingEnd ℂ) a20) + (-a12 - b0 + a21) *
    (-(starRingEnd ℂ) a12 - (starRingEnd ℂ) b0 + (starRingEnd ℂ) a21) + (a11 + a00 + a22) *
    ((starRingEnd ℂ) a11 + (starRingEnd ℂ) a00 + (starRingEnd ℂ) a22) + (a12 - a21 + b0) *
    ((starRingEnd ℂ) a12 - (starRingEnd ℂ) a21 + (starRingEnd ℂ) b0) + (-a02 + a20 + b1) *
    (-(starRingEnd ℂ) a02 + (starRingEnd ℂ) a20 + (starRingEnd ℂ) b1) + (a01 - a10 + b2) *
    ((starRingEnd ℂ) a01 - (starRingEnd ℂ) a10 + (starRingEnd ℂ) b2) = (R1 : ℂ) := by
    rw [hR1]
    simp only [Complex.ofReal_add, ← Complex.mul_conj, map_add, map_sub, map_neg]
  have e2 : (2 * a00 - (a22 + a11)) * (2 * (starRingEnd ℂ) a00 - ((starRingEnd ℂ) a22 +
    (starRingEnd ℂ) a11)) + (2 * a01 - (-a10 + b2)) * (2 * (starRingEnd ℂ) a01 - (-(starRingEnd ℂ)
    a10 + (starRingEnd ℂ) b2)) + (2 * a02 - (-a20 - b1)) * (2 * (starRingEnd ℂ) a02 -
    (-(starRingEnd ℂ) a20 - (starRingEnd ℂ) b1)) + (2 * a10 - (-a01 - b2)) * (2 * (starRingEnd ℂ)
    a10 - (-(starRingEnd ℂ) a01 - (starRingEnd ℂ) b2)) + (2 * a11 - (a00 + a22)) * (2 *
    (starRingEnd ℂ) a11 - ((starRingEnd ℂ) a00 + (starRingEnd ℂ) a22)) + (2 * a12 - (-a21 + b0)) *
    (2 * (starRingEnd ℂ) a12 - (-(starRingEnd ℂ) a21 + (starRingEnd ℂ) b0)) + (2 * a20 - (-a02 +
    b1)) * (2 * (starRingEnd ℂ) a20 - (-(starRingEnd ℂ) a02 + (starRingEnd ℂ) b1)) + (2 * a21 -
    (-a12 - b0)) * (2 * (starRingEnd ℂ) a21 - (-(starRingEnd ℂ) a12 - (starRingEnd ℂ) b0)) + (2 *
    a22 - (a11 + a00)) * (2 * (starRingEnd ℂ) a22 - ((starRingEnd ℂ) a11 + (starRingEnd ℂ) a00)) +
    (2 * b0 - (a12 - a21)) * (2 * (starRingEnd ℂ) b0 - ((starRingEnd ℂ) a12 - (starRingEnd ℂ)
    a21)) + (2 * b1 - (-a02 + a20)) * (2 * (starRingEnd ℂ) b1 - (-(starRingEnd ℂ) a02 +
    (starRingEnd ℂ) a20)) + (2 * b2 - (a01 - a10)) * (2 * (starRingEnd ℂ) b2 - ((starRingEnd ℂ)
    a01 - (starRingEnd ℂ) a10)) = (R2 : ℂ) := by
    rw [hR2]
    simp only [Complex.ofReal_add, ← Complex.mul_conj, map_add, map_sub, map_neg, map_mul,
      map_ofNat]
  rw [eN, hd] at K
  rw [eN, e1] at I3
  rw [eN, e2] at I4
  have E1 : 3 * d * N = 3 * (μ ^ 2 + 2 * s ^ 2) * N + (s ^ 2 - 2 * μ * s) * (R1 - 3 * N) := by
    have h : (3 * d * N : ℂ) =
        3 * (μ ^ 2 + 2 * s ^ 2) * N + (s ^ 2 - 2 * μ * s) * (R1 - 3 * N) := by
      linear_combination 3 * K - ((s : ℂ) ^ 2 - 2 * μ * s) * I3
    exact_mod_cast h
  have E2 : 3 * d * N = 3 * (μ ^ 2 + 2 * s ^ 2) * N + (s ^ 2 - 2 * μ * s) * (6 * N - R2) := by
    have h : (3 * d * N : ℂ) =
        3 * (μ ^ 2 + 2 * s ^ 2) * N + (s ^ 2 - 2 * μ * s) * (6 * N - R2) := by
      linear_combination 3 * K + ((s : ℂ) ^ 2 - 2 * μ * s) * I4
    exact_mod_cast h
  have hR1n : 0 ≤ R1 := by
    rw [hR1]
    linarith [Complex.normSq_nonneg (a22 + a11 + a00), Complex.normSq_nonneg (-a10 + b2 + a01),
      Complex.normSq_nonneg (-a20 - b1 + a02), Complex.normSq_nonneg (-a01 - b2 + a10),
      Complex.normSq_nonneg (a00 + a22 + a11), Complex.normSq_nonneg (-a21 + b0 + a12),
      Complex.normSq_nonneg (-a02 + b1 + a20), Complex.normSq_nonneg (-a12 - b0 + a21),
      Complex.normSq_nonneg (a11 + a00 + a22), Complex.normSq_nonneg (a12 - a21 + b0),
      Complex.normSq_nonneg (-a02 + a20 + b1), Complex.normSq_nonneg (a01 - a10 + b2)]
  have hR2n : 0 ≤ R2 := by
    rw [hR2]
    linarith [Complex.normSq_nonneg (2 * a00 - (a22 + a11)), Complex.normSq_nonneg (2 * a01 -
      (-a10 + b2)), Complex.normSq_nonneg (2 * a02 - (-a20 - b1)), Complex.normSq_nonneg (2 * a10
      - (-a01 - b2)), Complex.normSq_nonneg (2 * a11 - (a00 + a22)), Complex.normSq_nonneg (2 *
      a12 - (-a21 + b0)), Complex.normSq_nonneg (2 * a20 - (-a02 + b1)), Complex.normSq_nonneg (2
      * a21 - (-a12 - b0)), Complex.normSq_nonneg (2 * a22 - (a11 + a00)), Complex.normSq_nonneg
      (2 * b0 - (a12 - a21)), Complex.normSq_nonneg (2 * b1 - (-a02 + a20)), Complex.normSq_nonneg
      (2 * b2 - (a01 - a10))]
  have hNn : 0 ≤ N := by
    rw [hN]
    linarith [Complex.normSq_nonneg a00, Complex.normSq_nonneg a01, Complex.normSq_nonneg a02,
      Complex.normSq_nonneg a10, Complex.normSq_nonneg a11, Complex.normSq_nonneg a12,
      Complex.normSq_nonneg a20, Complex.normSq_nonneg a21, Complex.normSq_nonneg a22,
      Complex.normSq_nonneg b0, Complex.normSq_nonneg b1, Complex.normSq_nonneg b2]
  have hN0 : N = 0 := eq_zero_of_cross_bounds hμs hNn hR1n hR2n E1 E2
  have hz : ∀ w : ℂ, Complex.normSq w ≤ N → w = 0 := fun w hw => Complex.normSq_eq_zero.mp
    (le_antisymm (hw.trans hN0.le) (Complex.normSq_nonneg w))
  have na00 := Complex.normSq_nonneg a00
  have na01 := Complex.normSq_nonneg a01
  have na02 := Complex.normSq_nonneg a02
  have na10 := Complex.normSq_nonneg a10
  have na11 := Complex.normSq_nonneg a11
  have na12 := Complex.normSq_nonneg a12
  have na20 := Complex.normSq_nonneg a20
  have na21 := Complex.normSq_nonneg a21
  have na22 := Complex.normSq_nonneg a22
  have nb0 := Complex.normSq_nonneg b0
  have nb1 := Complex.normSq_nonneg b1
  have nb2 := Complex.normSq_nonneg b2
  rw [hN] at hz
  exact ⟨hz _ (by linarith), hz _ (by linarith), hz _ (by linarith), hz _ (by linarith),
    hz _ (by linarith), hz _ (by linarith), hz _ (by linarith), hz _ (by linarith),
    hz _ (by linarith), hz _ (by linarith), hz _ (by linarith), hz _ (by linarith)⟩

section Cross

/-- The value at a point of a cross product with a coordinate vector of continuous functions. -/
private theorem cross_single_apply (j m : Fin 3) (f : Fin 3 → C(UnitAddTorus (Fin 3), ℂ))
    (y : UnitAddTorus (Fin 3)) :
    ((Pi.single j 1 ⨯₃ f) m) y = (Pi.single j 1 ⨯₃ fun m' => f m' y) m := by
  fin_cases j <;> fin_cases m <;> simp [cross_apply]

/-- The Fourier coefficient of a cross product with a coordinate vector. -/
private theorem mFourierCoeffLinear_cross_single (n : Fin 3 → ℤ) (j m : Fin 3)
    (f : Fin 3 → C(UnitAddTorus (Fin 3), ℂ)) :
    mFourierCoeffLinear n ((Pi.single j 1 ⨯₃ f) m) =
      (Pi.single j 1 ⨯₃ fun m' => mFourierCoeffLinear n (f m')) m := by
  fin_cases j <;> fin_cases m <;> simp [cross_apply]

/-- **Small eigenvalues of the curl, gradient and divergence system twisted by the cross
product, on the torus.**  Let `a i` (`i = 0, 1, 2`) and `b` be functions on the three-dimensional
torus with values in `ℂ³`, with continuous components `a i m` and `b m` and continuous partial
derivatives `da i m j = ∂ⱼ (a i m)` and `db m j = ∂ⱼ (b m)`.  Write `∇ⱼ = ∂ⱼ + s eⱼ ×` for the
derivatives twisted by `s` times the cross product with the `j`-th coordinate vector, and suppose
that `curl a - grad b = μ a` and `div a = μ b` with all the derivatives twisted.  If
`(|μ| + 2 |s|) ^ 2 < 4 π ^ 2`, then all the components are constant: for `n ≠ 0` the part
`2 π i n` of the symbol multiplies the norm of the Fourier coefficients of index `n` by
`2 π |n|`, and the cross products move `μ` by at most `2 |s|`. -/
theorem eq_of_cross_curl_sub_grad_eq_mul {μ s : ℝ}
    (hμs : (|μ| + 2 * |s|) ^ 2 < 4 * Real.pi ^ 2)
    (a : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ)) (b : Fin 3 → C(UnitAddTorus (Fin 3), ℂ))
    (da : Fin 3 → Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ))
    (db : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ))
    (hda : ∀ (i m j : Fin 3) (y : UnitAddTorus (Fin 3)),
      HasDerivAt (fun t : ℝ => a i m (y + Pi.single j (t : UnitAddCircle))) (da i m j y) 0)
    (hdb : ∀ (m j : Fin 3) (y : UnitAddTorus (Fin 3)),
      HasDerivAt (fun t : ℝ => b m (y + Pi.single j (t : UnitAddCircle))) (db m j y) 0)
    (h1 : ∀ (i m : Fin 3) (y : UnitAddTorus (Fin 3)),
      (da (i + 2) m (i + 1) y + s * (Pi.single (i + 1) 1 ⨯₃ fun m' => a (i + 2) m' y) m) -
        (da (i + 1) m (i + 2) y + s * (Pi.single (i + 2) 1 ⨯₃ fun m' => a (i + 1) m' y) m) -
        (db m i y + s * (Pi.single i 1 ⨯₃ fun m' => b m' y) m) = μ * a i m y)
    (h2 : ∀ (m : Fin 3) (y : UnitAddTorus (Fin 3)),
      ∑ i, (da i m i y + s * (Pi.single i 1 ⨯₃ fun m' => a i m' y) m) = μ * b m y) :
    (∀ (i m : Fin 3) (y y' : UnitAddTorus (Fin 3)), a i m y = a i m y') ∧
      ∀ (m : Fin 3) (y y' : UnitAddTorus (Fin 3)), b m y = b m y' := by
  -- all Fourier coefficients of non-zero index vanish
  have key : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      (∀ i m, mFourierCoeffLinear n (a i m) = 0) ∧ ∀ m, mFourierCoeffLinear n (b m) = 0 := by
    intro n hn
    have hA : ∀ i m j, mFourierCoeffLinear n (da i m j) =
        (2 * Real.pi * Complex.I * n j) * mFourierCoeffLinear n (a i m) := fun i m j =>
      mFourierCoeff_of_hasDerivAt (a i m) (da i m j) j (hda i m j) n
    have hB : ∀ m j, mFourierCoeffLinear n (db m j) =
        (2 * Real.pi * Complex.I * n j) * mFourierCoeffLinear n (b m) := fun m j =>
      mFourierCoeff_of_hasDerivAt (b m) (db m j) j (hdb m j) n
    obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℂ, ∀ j, z j = 2 * Real.pi * Complex.I * n j :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨A, hAdef⟩ : ∃ A : Fin 3 → Fin 3 → ℂ, ∀ i m, A i m = mFourierCoeffLinear n (a i m) :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B : Fin 3 → ℂ, ∀ m, B m = mFourierCoeffLinear n (b m) :=
      ⟨_, fun _ => rfl⟩
    have hAfun : ∀ i, (fun m' => mFourierCoeffLinear n (a i m')) = A i := fun i =>
      funext fun m' => (hAdef i m').symm
    have hBfun : (fun m' => mFourierCoeffLinear n (b m')) = B := funext fun m' => (hBdef m').symm
    have e : ∀ i m : Fin 3,
        z (i + 1) * A (i + 2) m - z (i + 2) * A (i + 1) m - z i * B m +
          s * ((Pi.single (i + 1) 1 ⨯₃ A (i + 2)) m - (Pi.single (i + 2) 1 ⨯₃ A (i + 1)) m -
            (Pi.single i 1 ⨯₃ B) m) = μ * A i m := by
      intro i m
      have h := congrArg (mFourierCoeffLinear n)
        (ContinuousMap.ext (fun y => by
            simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
              cross_single_apply, smul_eq_mul]
            exact h1 i m y) :
          (da (i + 2) m (i + 1) + (s : ℂ) • (Pi.single (i + 1) 1 ⨯₃ a (i + 2)) m) -
            (da (i + 1) m (i + 2) + (s : ℂ) • (Pi.single (i + 2) 1 ⨯₃ a (i + 1)) m) -
            (db m i + (s : ℂ) • (Pi.single i 1 ⨯₃ b) m) = (μ : ℂ) • a i m)
      rw [map_sub, map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hA, hA, hB, mFourierCoeffLinear_cross_single, mFourierCoeffLinear_cross_single,
        mFourierCoeffLinear_cross_single, hAfun, hAfun, hBfun, ← hAdef, ← hAdef, ← hAdef,
        ← hBdef, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
      rw [hz, hz, hz]
      linear_combination h
    have e3 : ∀ m : Fin 3,
        z 0 * A 0 m + z 1 * A 1 m + z 2 * A 2 m +
          s * ((Pi.single 0 1 ⨯₃ A 0) m + (Pi.single 1 1 ⨯₃ A 1) m + (Pi.single 2 1 ⨯₃ A 2) m) =
        μ * B m := by
      intro m
      have h := congrArg (mFourierCoeffLinear n)
        (ContinuousMap.ext (fun y => by
            have := h2 m y
            rw [Fin.sum_univ_three] at this
            simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
              cross_single_apply, smul_eq_mul]
            exact this) :
          (da 0 m 0 + (s : ℂ) • (Pi.single 0 1 ⨯₃ a 0) m) +
            (da 1 m 1 + (s : ℂ) • (Pi.single 1 1 ⨯₃ a 1) m) +
            (da 2 m 2 + (s : ℂ) • (Pi.single 2 1 ⨯₃ a 2) m) = (μ : ℂ) • b m)
      rw [map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hA, hA, hA, mFourierCoeffLinear_cross_single, mFourierCoeffLinear_cross_single,
        mFourierCoeffLinear_cross_single, hAfun, hAfun, hAfun, ← hAdef, ← hAdef, ← hAdef,
        ← hBdef, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
      rw [hz, hz, hz]
      linear_combination h
    -- the symbol `2 π i n` is purely imaginary, of squared norm `4 π ^ 2 |n| ^ 2`
    have hzc : ∀ j, (starRingEnd ℂ) (z j) = -z j := fun j => by
      rw [hz]
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      ring
    obtain ⟨d, hd⟩ : ∃ d : ℝ,
        d = 4 * Real.pi ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) := ⟨_, rfl⟩
    have hzd : -(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = (d : ℂ) := by
      rw [hz, hz, hz, hd]
      push_cast
      linear_combination
        (-(4 * (Real.pi : ℂ) ^ 2 * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2))) * Complex.I_sq
    have hn1 : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by
      have hZ : (1 : ℤ) ≤ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        by_contra hcon
        have h0 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 0 := by
          have := sq_nonneg (n 0)
          have := sq_nonneg (n 1)
          have := sq_nonneg (n 2)
          omega
        refine hn (funext fun j => ?_)
        have h00 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
        have h01 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
        have h02 : n 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
        fin_cases j
        · exact h00
        · exact h01
        · exact h02
      exact_mod_cast hZ
    have hμd : (|μ| + 2 * |s|) ^ 2 < d := by
      rw [hd]
      nlinarith [sq_nonneg Real.pi]
    have e00 := e 0 0
    have e01 := e 0 1
    have e02 := e 0 2
    have e10 := e 1 0
    have e11 := e 1 1
    have e12 := e 1 2
    have e20 := e 2 0
    have e21 := e 2 1
    have e22 := e 2 2
    have f0 := e3 0
    have f1 := e3 1
    have f2 := e3 2
    simp [cross_apply] at e00 e01 e02 e10 e11 e12 e20 e21 e22 f0 f1 f2
    have := cross_symbol_eq_zero (hzc 0) (hzc 1) (hzc 2) hzd hμd
      (a00 := A 0 0) (a01 := A 0 1) (a02 := A 0 2) (a10 := A 1 0) (a11 := A 1 1) (a12 := A 1 2)
      (a20 := A 2 0) (a21 := A 2 1) (a22 := A 2 2) (b0 := B 0) (b1 := B 1) (b2 := B 2)
      (by linear_combination e00) (by linear_combination e01) (by linear_combination e02)
      (by linear_combination e10) (by linear_combination e11) (by linear_combination e12)
      (by linear_combination e20) (by linear_combination e21) (by linear_combination e22)
      (by linear_combination f0) (by linear_combination f1) (by linear_combination f2)
    obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22, l0, l1, l2⟩ := this
    refine ⟨fun i m => ?_, fun m => ?_⟩
    · rw [← hAdef]
      fin_cases i <;> fin_cases m <;> assumption
    · rw [← hBdef]
      fin_cases m <;> assumption
  have hca := fun i m => eq_const_of_mFourierCoeff_eq_zero (a i m) fun n hn => (key n hn).1 i m
  have hcb := fun m => eq_const_of_mFourierCoeff_eq_zero (b m) fun n hn => (key n hn).2 m
  exact ⟨fun i m y y' => (hca i m y).trans (hca i m y').symm,
    fun m y y' => (hcb m y).trans (hcb m y').symm⟩

end Cross

section CrossPeriodic

/-- **Small eigenvalues of the curl, gradient and divergence system twisted by the cross
product, for periodic functions.**  Let `a i` (`i = 0, 1, 2`) and `b` be functions on `ℝ³` with
values in `ℂ³` whose components `a i m` and `b m` are continuously differentiable and periodic of
period one in every coordinate, such that `curl a - grad b = μ a` and `div a = μ b` with the
derivatives `∂ⱼ` replaced by `∂ⱼ + s eⱼ ×`.  If `(|μ| + 2 |s|) ^ 2 < 4 π ^ 2`, then all the
components are constant. -/
theorem eq_of_periodic_cross_curl_sub_grad_eq_mul {μ s : ℝ}
    (hμs : (|μ| + 2 * |s|) ^ 2 < 4 * Real.pi ^ 2)
    {a : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ} {b : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ}
    (ha : ∀ i m, ContDiff ℝ 1 (a i m)) (hb : ∀ m, ContDiff ℝ 1 (b m))
    (hpa : ∀ (i m j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i m (x + EuclideanSpace.single j 1) = a i m x)
    (hpb : ∀ (m j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      b m (x + EuclideanSpace.single j 1) = b m x)
    (h1 : ∀ (i m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ (a (i + 2) m) x (EuclideanSpace.single (i + 1) 1) +
          s * (Pi.single (i + 1) 1 ⨯₃ fun m' => a (i + 2) m' x) m) -
        (fderiv ℝ (a (i + 1) m) x (EuclideanSpace.single (i + 2) 1) +
          s * (Pi.single (i + 2) 1 ⨯₃ fun m' => a (i + 1) m' x) m) -
        (fderiv ℝ (b m) x (EuclideanSpace.single i 1) +
          s * (Pi.single i 1 ⨯₃ fun m' => b m' x) m) = μ * a i m x)
    (h2 : ∀ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ i, (fderiv ℝ (a i m) x (EuclideanSpace.single i 1) +
        s * (Pi.single i 1 ⨯₃ fun m' => a i m' x) m) = μ * b m x) :
    (∀ (i m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), a i m x = a i m 0) ∧
      ∀ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b m x = b m 0 := by
  -- the partial derivatives are periodic and continuous
  have hpda : ∀ (i m j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (a i m) (x + EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (a i m) x (EuclideanSpace.single j 1) := fun i m j k x =>
    fderiv_apply_add_single (hpa i m) _ k x
  have hpdb : ∀ (m j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (b m) (x + EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (b m) x (EuclideanSpace.single j 1) := fun m j k x =>
    fderiv_apply_add_single (hpb m) _ k x
  have hcda : ∀ i m j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (a i m) x (EuclideanSpace.single j 1) := fun i m j =>
    ((ha i m).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcdb : ∀ m j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (b m) x (EuclideanSpace.single j 1) := fun m j =>
    ((hb m).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the induced functions on the torus
  let a' : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun i m =>
    ⟨descend (a i m), continuous_descend (hpa i m) (ha i m).continuous⟩
  let b' : Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun m =>
    ⟨descend (b m), continuous_descend (hpb m) (hb m).continuous⟩
  let da' : Fin 3 → Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun i m j =>
    ⟨descend fun x => fderiv ℝ (a i m) x (EuclideanSpace.single j 1),
      continuous_descend (hpda i m j) (hcda i m j)⟩
  let db' : Fin 3 → Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun m j =>
    ⟨descend fun x => fderiv ℝ (b m) x (EuclideanSpace.single j 1),
      continuous_descend (hpdb m j) (hcdb m j)⟩
  have ea : ∀ i m x, a' i m (ofEuclidean x) = a i m x := fun i m x =>
    descend_ofEuclidean (hpa i m) x
  have eb : ∀ m x, b' m (ofEuclidean x) = b m x := fun m x => descend_ofEuclidean (hpb m) x
  have eda : ∀ i m j x, da' i m j (ofEuclidean x) =
      fderiv ℝ (a i m) x (EuclideanSpace.single j 1) := fun i m j x =>
    descend_ofEuclidean (u := fun z => fderiv ℝ (a i m) z (EuclideanSpace.single j 1))
      (hpda i m j) x
  have edb : ∀ m j x, db' m j (ofEuclidean x) =
      fderiv ℝ (b m) x (EuclideanSpace.single j 1) := fun m j x =>
    descend_ofEuclidean (u := fun z => fderiv ℝ (b m) z (EuclideanSpace.single j 1))
      (hpdb m j) x
  have key := eq_of_cross_curl_sub_grad_eq_mul hμs a' b' da' db'
    (fun i m j y => hasDerivAt_descend ((ha i m).differentiable one_ne_zero) (hpa i m) j y)
    (fun m j y => hasDerivAt_descend ((hb m).differentiable one_ne_zero) (hpb m) j y)
    (fun i m y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_ofEuclidean.surjective y
      simp only [eda, edb, ea, eb]
      exact h1 i m x)
    (fun m y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_ofEuclidean.surjective y
      simp only [eda, ea, eb]
      exact h2 m x)
  refine ⟨fun i m x => ?_, fun m x => ?_⟩
  · rw [← ea i m x, ← ea i m 0]
    exact key.1 i m _ _
  · rw [← eb m x, ← eb m 0]
    exact key.2 m _ _

/-- The cross product with a coordinate vector commutes with the inclusion of the real numbers
into the complex numbers. -/
private theorem ofReal_cross_single (j m : Fin 3) (v : Fin 3 → ℝ) :
    (((Pi.single j 1 ⨯₃ v) m : ℝ) : ℂ) = (Pi.single j 1 ⨯₃ fun m' => (v m' : ℂ)) m := by
  fin_cases j <;> fin_cases m <;> simp [cross_apply]

/-- **Small eigenvalues of a curl, gradient and divergence system twisted by the adjoint action
of `so(3)`, with values in a normed space.**  Let `a₀`, `a₁`, `a₂` and `b` be continuously
differentiable functions on `ℝ³` with values in a real normed space, periodic of period one in
every coordinate, such that `curl a - grad b = μ a` and `div a = μ b` with the derivatives `∂ⱼ`
replaced by `∂ⱼ + Tⱼ`, for continuous linear maps `T₀`, `T₁`, `T₂`.  Let `φ₀`, `φ₁`, `φ₂` be
continuous linear forms which carry `Tⱼ` to `s` times the cross product with the `j`-th
coordinate vector of `ℝ³`: `φ (Tⱼ v) = s eⱼ × φ v`.  If `(|μ| + 2 |s|) ^ 2 < 4 π ^ 2`, then
`φ ∘ a₀`, `φ ∘ a₁`, `φ ∘ a₂` and `φ ∘ b` are constant. -/
theorem eq_of_periodic_cross_curl_sub_grad_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ s : ℝ} (hμs : (|μ| + 2 * |s|) ^ 2 < 4 * Real.pi ^ 2)
    (T : Fin 3 → F →L[ℝ] F) (φ : Fin 3 → F →L[ℝ] ℝ)
    (hφ : ∀ (j m : Fin 3) (v : F), φ m (T j v) = s * (Pi.single j 1 ⨯₃ fun m' => φ m' v) m)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → F} {b : EuclideanSpace ℝ (Fin 3) → F}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i (x + EuclideanSpace.single j 1) = a i x)
    (hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b (x + EuclideanSpace.single j 1) = b x)
    (h1 : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ (a (i + 2)) x (EuclideanSpace.single (i + 1) 1) + T (i + 1) (a (i + 2) x)) -
        (fderiv ℝ (a (i + 1)) x (EuclideanSpace.single (i + 2) 1) + T (i + 2) (a (i + 1) x)) -
        (fderiv ℝ b x (EuclideanSpace.single i 1) + T i (b x)) = μ • a i x)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i, (fderiv ℝ (a i) x (EuclideanSpace.single i 1) + T i (a i x)) = μ • b x) :
    (∀ (i m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), φ m (a i x) = φ m (a i 0)) ∧
      ∀ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), φ m (b x) = φ m (b 0) := by
  -- the coordinates as complex linear forms
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin 3 → F →L[ℝ] ℂ, ∀ m v, ψ m v = ((φ m v : ℝ) : ℂ) :=
    ⟨fun m => Complex.ofRealCLM.comp (φ m), fun _ _ => rfl⟩
  have hψT : ∀ (j m : Fin 3) (v : F),
      ψ m (T j v) = s * (Pi.single j 1 ⨯₃ fun m' => ψ m' v) m := by
    intro j m v
    rw [hψ, hφ, Complex.ofReal_mul, ofReal_cross_single]
    simp only [hψ]
  have hfd : ∀ (m : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → F), ContDiff ℝ 1 u →
      ∀ x v : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (fun z => ψ m (u z)) x v = ψ m (fderiv ℝ u x v) := by
    intro m u hu x v
    have h := ((ψ m).hasFDerivAt.comp x ((hu.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun z => ψ m (u z)) x = (ψ m).comp (fderiv ℝ u x) := h
    rw [h']
    rfl
  have key := eq_of_periodic_cross_curl_sub_grad_eq_mul hμs
    (a := fun i m z => ψ m (a i z)) (b := fun m z => ψ m (b z))
    (fun i m => (ψ m).contDiff.comp (ha i)) (fun m => (ψ m).contDiff.comp hb)
    (fun i m j x => by rw [hpa i j x]) (fun m j x => by rw [hpb j x])
    (fun i m x => by
      rw [hfd _ _ (ha _), hfd _ _ (ha _), hfd _ _ hb, ← hψT, ← hψT, ← hψT, ← map_add, ← map_add,
        ← map_add, ← map_sub, ← map_sub, h1 i x, map_smul, Complex.real_smul])
    (fun m x => by
      have h3 : ∑ i, (fderiv ℝ (fun z => ψ m (a i z)) x (EuclideanSpace.single i 1) +
            s * (Pi.single i 1 ⨯₃ fun m' => ψ m' (a i x)) m) =
          ψ m (∑ i, (fderiv ℝ (a i) x (EuclideanSpace.single i 1) + T i (a i x))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hfd _ _ (ha i) x _, ← hψT, ← map_add]
      rw [h3, h2 x, map_smul, Complex.real_smul])
  refine ⟨fun i m x => ?_, fun m x => ?_⟩
  · exact Complex.ofReal_injective ((hψ m _).symm.trans ((key.1 i m x).trans (hψ m _)))
  · exact Complex.ofReal_injective ((hψ m _).symm.trans ((key.2 m x).trans (hψ m _)))

end CrossPeriodic

end UnitAddTorus

/-
Tests for Kashaev's R-matrix at a chosen root of unity.
-/
import Canon.Kashaev.RMatrix.Sanity
import Canon.Kashaev.RMatrixAt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for `Kashaev.rMatrixAt`

* the indicator `θ`: its values around `0` and `N`;
* the reading as an operator on `ℂ^N ⊗ ℂ^N`: `e_a ⊗ e_b` goes to `∑ K(a, b; c, d) e_c ⊗ e_d`;
* for `s = exp (πi / N)` the matrix is `Kashaev.rMatrix N`;
* the matrix depends on `s` through `q = s²` only, and complex conjugation of `s` conjugates
  all entries;
* `N = 2`, where `q = -1`: all sixteen entries, for both choices `s = ± i`, the inverse matrix
  and the Yang–Baxter equation;
* `N = 3`: two entries, valid for both primitive cube roots of unity `q`, that tell `(q)_n`
  from `(q⁻¹)_n` and fix the exponent of `q`;
* for every `N` and every `s` with `q = s²` of exact order `N`: the entries that vanish are
  those outside the four ranges of indices `d ≥ b > a ≥ c`, `b > a ≥ c ≥ d`, `c ≥ d ≥ b > a`,
  `a ≥ c ≥ d ≥ b`; the coefficients do not change under a common shift of the four indices;
* outside the source's domain: for `N = 2` and `s = 1` every denominator vanishes and the
  matrix is zero.
-/

namespace Kashaev

open Complex

/-- The indicator `θ` is `1` exactly on `0, …, N - 1`. -/
theorem theta_eq_one_iff (N : ℕ) (n : ℤ) : theta N n = 1 ↔ 0 ≤ n ∧ n < N := by
  unfold theta
  split_ifs with h <;> simp [h]

/-- The indicator `θ` is `0` exactly off `0, …, N - 1`. -/
theorem theta_eq_zero_iff (N : ℕ) (n : ℤ) : theta N n = 0 ↔ n < 0 ∨ (N : ℤ) ≤ n := by
  unfold theta
  split_ifs with h
  · simp only [one_ne_zero, false_iff]
    omega
  · simp only [true_iff]
    omega

/-- The values of `θ` for `N = 3` at `-1, 0, 2, 3`. -/
theorem theta_three :
    theta 3 (-1) = 0 ∧ theta 3 0 = 1 ∧ theta 3 2 = 1 ∧ theta 3 3 = 0 := by
  simp [theta]

/-- The coefficient `K(a, b; c, d)` is the entry of the matrix in row `(c, d)` and column
`(a, b)`. -/
theorem rMatrixAt_apply (N : ℕ) (s : ℂ) (a b c d : Fin N) :
    rMatrixAt N s (c, d) (a, b) = coeffAt N s a b c d :=
  rfl

/-- The operator on `ℂ^N ⊗ ℂ^N` with matrix `Kashaev.rMatrixAt N s` in the basis `e_a ⊗ e_b`
sends `e_a ⊗ e_b` to the sum over `c` and `d` of `K(a, b; c, d) e_c ⊗ e_d`. -/
theorem toLin_rMatrixAt_tmul (N : ℕ) (s : ℂ) (a b : Fin N) :
    Matrix.toLin ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
        ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) (rMatrixAt N s)
        (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1) =
      ∑ c : Fin N, ∑ d : Fin N,
        coeffAt N s a b c d • (Pi.single c (1 : ℂ) ⊗ₜ[ℂ] Pi.single d (1 : ℂ)) := by
  have h := Matrix.toLin_self ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
    ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) (rMatrixAt N s) (a, b)
  simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply] at h
  rw [h, Fintype.sum_prod_type]
  simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, rMatrixAt]

/-- For the standard number `s = exp (πi / N)` the matrix is `Kashaev.rMatrix N`. -/
theorem rMatrixAt_s (N : ℕ) : rMatrixAt N (s N) = rMatrix N := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [rMatrixAt, coeffAt, theta, rMatrix, rEntry]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The matrix depends on `s` through `q = s²` only. -/
theorem rMatrixAt_congr (N : ℕ) {s t : ℂ} (h : s ^ 2 = t ^ 2) : rMatrixAt N s = rMatrixAt N t := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [rMatrixAt, coeffAt, h]

/-- The two square roots `s` and `-s` of `q` give the same matrix. -/
theorem rMatrixAt_neg (N : ℕ) (s : ℂ) : rMatrixAt N (-s) = rMatrixAt N s :=
  rMatrixAt_congr N (neg_sq s)

/-- Complex conjugation of `s` conjugates every entry of the matrix: the matrix for the
root of unity `q̄` is the complex conjugate of the matrix for `q`. -/
theorem rMatrixAt_conj (N : ℕ) (s : ℂ) :
    rMatrixAt N (starRingEnd ℂ s) = (rMatrixAt N s).map (starRingEnd ℂ) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  have hth : ∀ n : ℤ, starRingEnd ℂ (theta N n) = theta N n := by
    intro n
    unfold theta
    split_ifs <;> simp
  simp only [rMatrixAt, coeffAt, pochhammer, Matrix.map_apply, map_div₀, map_mul, map_natCast,
    map_zpow₀, map_pow, map_prod, map_sub, map_one, map_inv₀, hth]

/-- Kashaev's R-matrix for `N = 2`, for either of the two numbers `s = ± i` with `s² = -1`:
the coefficient `K(a, b; c, d)` is the entry `a b c d` of the table.  In words, `R_K` sends
`e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`, `e₁ ⊗ e₁` to `-e₀ ⊗ e₀`, `e₀ ⊗ e₀ - e₀ ⊗ e₁ - e₁ ⊗ e₁`,
`-e₀ ⊗ e₀ - e₁ ⊗ e₀ + e₁ ⊗ e₁` and `-e₁ ⊗ e₁`. -/
theorem rMatrixAt_two_apply (s : ℂ) (hs : s ^ 2 = -1) (a b c d : Fin 2) :
    rMatrixAt 2 s (c, d) (a, b) =
      ![![![![-1, 0], ![0, 0]], ![![1, -1], ![0, -1]]],
        ![![![-1, 0], ![-1, 1]], ![![0, 0], ![0, -1]]]] a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rMatrixAt, coeffAt, theta, res, pochhammer, hs] <;> norm_num

/-- For `N = 2` the coefficient `K(0, 0; 0, 0)` is `2 q / (q)_1 = -1`. -/
theorem rMatrixAt_two_apply_zero : rMatrixAt 2 I (0, 0) (0, 0) = -1 :=
  rMatrixAt_two_apply I I_sq 0 0 0 0

/-- For `N = 2` the coefficient `K(0, 1; 0, 0)` is `1` while `K(0, 0; 0, 1)` is `0`: the lower
indices label the columns. -/
theorem rMatrixAt_two_apply_zero_one :
    rMatrixAt 2 I (0, 0) (0, 1) = 1 ∧ rMatrixAt 2 I (0, 1) (0, 0) = 0 :=
  ⟨rMatrixAt_two_apply I I_sq 0 1 0 0, rMatrixAt_two_apply I I_sq 0 0 0 1⟩

/-- For `N = 2` every number `s` with `s² = -1` gives the matrix `Kashaev.rMatrix 2`. -/
theorem rMatrixAt_two (s : ℂ) (hs : s ^ 2 = -1) : rMatrixAt 2 s = rMatrix 2 := by
  ext ⟨c, d⟩ ⟨a, b⟩
  rw [rMatrixAt_two_apply s hs, rMatrix_two_apply]

/-- Kashaev's R-matrix for `N = 2` is invertible. -/
theorem isUnit_det_rMatrixAt_two (s : ℂ) (hs : s ^ 2 = -1) : IsUnit (rMatrixAt 2 s).det := by
  rw [rMatrixAt_two s hs]
  exact isUnit_det_rMatrix_two

/-- Kashaev's R-matrix for `N = 2` is neither the identity nor zero. -/
theorem rMatrixAt_two_ne (s : ℂ) (hs : s ^ 2 = -1) : rMatrixAt 2 s ≠ 1 ∧ rMatrixAt 2 s ≠ 0 := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h (0, 0)) (0, 0)
    rw [rMatrixAt_two_apply s hs] at h1
    norm_num at h1
  · intro h
    have h1 := congrFun (congrFun h (0, 0)) (0, 0)
    rw [rMatrixAt_two_apply s hs] at h1
    norm_num at h1

/-- The Yang–Baxter equation `(R ⊗ 1)(1 ⊗ R)(R ⊗ 1) = (1 ⊗ R)(R ⊗ 1)(1 ⊗ R)` for Kashaev's
R-matrix with `N = 2`, entry by entry: both sides are evaluated on `e_a ⊗ e_b ⊗ e_c` and the
coefficient of `e_d ⊗ e_e ⊗ e_f` is taken. -/
theorem rMatrixAt_two_yangBaxter (s : ℂ) (hs : s ^ 2 = -1) (a b c d e f : Fin 2) :
    ∑ x, ∑ y, ∑ z,
        rMatrixAt 2 s (d, e) (x, z) * rMatrixAt 2 s (z, f) (y, c) * rMatrixAt 2 s (x, y) (a, b) =
      ∑ x, ∑ y, ∑ z,
        rMatrixAt 2 s (e, f) (x, z) * rMatrixAt 2 s (d, x) (a, y) * rMatrixAt 2 s (y, z) (b, c) := by
  rw [rMatrixAt_two s hs]
  exact rMatrix_two_yangBaxter a b c d e f

/-- A primitive cube root of unity `q` is neither `0` nor `1`. -/
theorem ne_of_sq_add {q : ℂ} (h : q ^ 2 + q + 1 = 0) : q ≠ 0 ∧ 1 - q ≠ 0 := by
  constructor
  · rintro rfl
    norm_num at h
  · intro h1
    have h2 : q = 1 := by linear_combination -h1
    rw [h2] at h
    norm_num at h

/-- A coefficient for `N = 3` whose denominator is `(q⁻¹)_1 (q⁻¹)_1`, for both primitive cube
roots of unity `q = s²`: `K(0, 1; 2, 2) = 3 / (1 - q⁻¹)² = -q`. -/
theorem rMatrixAt_three_apply_inv (s : ℂ) (h : (s ^ 2) ^ 2 + s ^ 2 + 1 = 0) :
    rMatrixAt 3 s (2, 2) (0, 1) = -(s ^ 2) := by
  simp [rMatrixAt, coeffAt, theta, res, pochhammer]
  generalize s ^ 2 = q at *
  obtain ⟨hq, hq1⟩ := ne_of_sq_add h
  have h3 : 1 - q⁻¹ ≠ 0 := by
    rw [show 1 - q⁻¹ = -(1 - q) / q by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.mpr hq1) hq
  rw [div_eq_iff (mul_ne_zero h3 h3)]
  field_simp
  linear_combination h

/-- A coefficient for `N = 3` whose denominator is `(q)_1 (q)_1`, for both primitive cube roots
of unity `q = s²`: `K(0, 2; 0, 2) = 3 q³ / (1 - q)² = -q²`. -/
theorem rMatrixAt_three_apply (s : ℂ) (h : (s ^ 2) ^ 2 + s ^ 2 + 1 = 0) :
    rMatrixAt 3 s (0, 2) (0, 2) = -(s ^ 2) ^ 2 := by
  simp [rMatrixAt, coeffAt, theta, res, pochhammer]
  generalize s ^ 2 = q at *
  obtain ⟨hq, hq1⟩ := ne_of_sq_add h
  rw [div_eq_iff (mul_ne_zero hq1 hq1)]
  linear_combination q ^ 2 * h

/-- The coefficients do not change when all four indices are shifted by the same integer. -/
theorem coeffAt_add (N : ℕ) (s : ℂ) (a b c d t : ℤ) :
    coeffAt N s (a + t) (b + t) (c + t) (d + t) = coeffAt N s a b c d := by
  unfold coeffAt
  rw [show b + t - (a + t) - 1 = b - a - 1 by ring, show c + t - (d + t) = c - d by ring,
    show a + t - (c + t) = a - c by ring, show d + t - (b + t) = d - b by ring,
    show 1 + (c + t) - (b + t) + (a + t - (d + t)) * (c + t - (b + t)) =
      1 + c - b + (a - d) * (c - b) by ring]

/-- For `q = s²` of exact order `N`, the matrix vanishes exactly outside the four ranges of
indices `d ≥ b > a ≥ c`, `b > a ≥ c ≥ d`, `c ≥ d ≥ b > a` and `a ≥ c ≥ d ≥ b`. -/
theorem rMatrixAt_ne_zero_iff {N : ℕ} {s : ℂ} (hq : IsPrimitiveRoot (s ^ 2) N) (a b c d : Fin N) :
    rMatrixAt N s (c, d) (a, b) ≠ 0 ↔
      (b ≤ d ∧ a < b ∧ c ≤ a) ∨ (a < b ∧ c ≤ a ∧ d ≤ c) ∨ (d ≤ c ∧ b ≤ d ∧ a < b) ∨
        (c ≤ a ∧ d ≤ c ∧ b ≤ d) := by
  have hN : 0 < N := Fin.pos a
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  have h1 := coe_res (N := N) (x := (b : ℤ) - a - 1) (by omega) (by omega)
  have h2 := coe_res (N := N) (x := (c : ℤ) - d) (by omega) (by omega)
  have h3 := coe_res (N := N) (x := (a : ℤ) - c) (by omega) (by omega)
  have h4 := coe_res (N := N) (x := (d : ℤ) - b) (by omega) (by omega)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hq0 : s ^ 2 ≠ 0 := hq.ne_zero hN.ne'
  have hden : ∀ m n k l : ℕ, m < N → n < N → k < N → l < N →
      pochhammer (s ^ 2) m * pochhammer (s ^ 2)⁻¹ n * pochhammer (s ^ 2) k *
        pochhammer (s ^ 2)⁻¹ l ≠ 0 := fun m n k l hm hn hk hl =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pochhammer_ne_zero hq hm)
      (pochhammer_ne_zero hq.inv hn)) (pochhammer_ne_zero hq hk)) (pochhammer_ne_zero hq.inv hl)
  simp only [rMatrixAt, coeffAt, theta, Fin.le_def, Fin.lt_def]
  constructor
  · intro h
    by_contra hcon
    apply h
    have : ¬ ((0 : ℤ) ≤ (res N ((b : ℤ) - a - 1) : ℤ) + res N ((c : ℤ) - d) ∧
          (res N ((b : ℤ) - a - 1) : ℤ) + res N ((c : ℤ) - d) < N) ∨
        ¬ ((0 : ℤ) ≤ (res N ((a : ℤ) - c) : ℤ) + res N ((d : ℤ) - b) ∧
          (res N ((a : ℤ) - c) : ℤ) + res N ((d : ℤ) - b) < N) := by
      split_ifs at h1 h2 h3 h4 <;> omega
    rcases this with h5 | h5
    · rw [if_neg h5, mul_zero, zero_mul, zero_div]
    · rw [if_neg h5, mul_zero, zero_div]
  · intro h
    have h5 : (0 : ℤ) ≤ (res N ((b : ℤ) - a - 1) : ℤ) + res N ((c : ℤ) - d) ∧
        (res N ((b : ℤ) - a - 1) : ℤ) + res N ((c : ℤ) - d) < N := by
      split_ifs at h1 h2 h3 h4 <;> omega
    have h6 : (0 : ℤ) ≤ (res N ((a : ℤ) - c) : ℤ) + res N ((d : ℤ) - b) ∧
        (res N ((a : ℤ) - c) : ℤ) + res N ((d : ℤ) - b) < N := by
      split_ifs at h1 h2 h3 h4 <;> omega
    rw [if_pos h5, if_pos h6, mul_one, mul_one]
    exact div_ne_zero (mul_ne_zero hN' (zpow_ne_zero _ hq0))
      (hden _ _ _ _ (by omega) (by omega) (by omega) (by omega))

/-- Outside the source's domain: for `N = 2` and `s = 1` the number `q = 1` is not of order
`2`, every coefficient has a vanishing denominator, and the matrix is zero. -/
theorem rMatrixAt_two_one : rMatrixAt 2 1 = 0 := by
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rMatrixAt, coeffAt, theta, res, pochhammer]

end Kashaev

import Canon.Algebra.QuantumFactorial
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Tests for the quantum factorial
-/

namespace Units.QuantumFactorial.Sanity

open Finset

section CommRing

variable {R : Type*} [CommRing R]

/-- `[0]_q! = 1`: the empty product. -/
theorem quantumFactorial_zero (q : Rˣ) : q.quantumFactorial 0 = 1 := by
  simp [Units.quantumFactorial]

/-- `[k+1]_q! = [k]_q! · [k+1]_q` with `[k+1]_q = q^k + q^(k-2) + ⋯ + q^(-k)`. -/
theorem quantumFactorial_succ (q : Rˣ) (k : ℕ) :
    q.quantumFactorial (k + 1) =
      q.quantumFactorial k * ∑ i ∈ range (k + 1), ((q ^ ((k : ℤ) - 2 * (i : ℤ)) : Rˣ) : R) := by
  simp [Units.quantumFactorial, prod_range_succ]

/-- `[1]_q! = 1`. -/
theorem quantumFactorial_one (q : Rˣ) : q.quantumFactorial 1 = 1 := by
  simp [Units.quantumFactorial]

/-- `[2]_q! = q + q⁻¹`. -/
theorem quantumFactorial_two (q : Rˣ) :
    q.quantumFactorial 2 = (q : R) + ((q⁻¹ : Rˣ) : R) := by
  simp [Units.quantumFactorial, prod_range_succ, sum_range_succ]

/-- `[3]_q! = (q + q⁻¹)(q² + 1 + q⁻²)`. -/
theorem quantumFactorial_three (q : Rˣ) :
    q.quantumFactorial 3 =
      ((q : R) + ((q⁻¹ : Rˣ) : R)) * ((q : R) ^ 2 + 1 + ((q⁻¹ : Rˣ) : R) ^ 2) := by
  simp [Units.quantumFactorial, prod_range_succ, sum_range_succ, zpow_neg]

/-- The factor `[j+1]_q`, multiplied by `q - q⁻¹`, is `q^(j+1) - q^(-(j+1))`. -/
theorem sub_inv_mul_quantumInt (q : Rˣ) (j : ℕ) :
    ((q : R) - ((q⁻¹ : Rˣ) : R)) * ∑ i ∈ range (j + 1), ((q ^ ((j : ℤ) - 2 * (i : ℤ)) : Rˣ) : R) =
      ((q ^ ((j : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((j : ℤ) + 1)) : Rˣ) : R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have key : ∑ i ∈ range (j + 1 + 1), ((q ^ (((j + 1 : ℕ) : ℤ) - 2 * (i : ℤ)) : Rˣ) : R) =
        (q : R) * ∑ i ∈ range (j + 1), ((q ^ ((j : ℤ) - 2 * (i : ℤ)) : Rˣ) : R) +
          ((q ^ (-((j : ℤ) + 1)) : Rˣ) : R) := by
      rw [sum_range_succ, mul_sum]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [← Units.val_mul, ← zpow_one_add]
        congr 2
        push_cast
        ring
      · congr 2
        push_cast
        ring
    rw [key, mul_add, mul_left_comm, ih]
    have h1 : ((q ^ (((j + 1 : ℕ) : ℤ) + 1) : Rˣ) : R) = (q : R) * ((q ^ ((j : ℤ) + 1) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_one_add]
      congr 2
      push_cast
      ring
    have h2 : ((q ^ (-(((j + 1 : ℕ) : ℤ) + 1)) : Rˣ) : R) =
        ((q⁻¹ : Rˣ) : R) * ((q ^ (-((j : ℤ) + 1)) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [h1, h2]
    ring

/-- The closed form without division:
`(q - q⁻¹)^k [k]_q! = (q - q⁻¹)(q² - q⁻²) ⋯ (q^k - q^(-k))`. -/
theorem sub_inv_pow_mul_quantumFactorial (q : Rˣ) (k : ℕ) :
    ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ k * q.quantumFactorial k =
      ∏ j ∈ range k, (((q ^ ((j : ℤ) + 1) : Rˣ) : R) - ((q ^ (-((j : ℤ) + 1)) : Rˣ) : R)) := by
  calc ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ k * q.quantumFactorial k
      = ∏ j ∈ range k, (((q : R) - ((q⁻¹ : Rˣ) : R)) *
          ∑ i ∈ range (j + 1), ((q ^ ((j : ℤ) - 2 * (i : ℤ)) : Rˣ) : R)) := by
        rw [prod_mul_distrib, prod_const, card_range]; rfl
    _ = _ := prod_congr rfl fun j _ => sub_inv_mul_quantumInt q j

/-- In a field, when `q ≠ q⁻¹`, the quantum factorial is the product of the quotients
`(q^j - q^(-j)) / (q - q⁻¹)` for `j = 1, …, k`. -/
theorem quantumFactorial_eq_prod_div {F : Type*} [Field F] (q : Fˣ)
    (hq : (q : F) - ((q⁻¹ : Fˣ) : F) ≠ 0) (k : ℕ) :
    q.quantumFactorial k =
      ∏ j ∈ range k, ((q : F) ^ (j + 1) - ((q⁻¹ : Fˣ) : F) ^ (j + 1)) /
        ((q : F) - ((q⁻¹ : Fˣ) : F)) := by
  rw [Units.quantumFactorial]
  refine prod_congr rfl fun j _ => ?_
  rw [eq_div_iff hq, mul_comm, sub_inv_mul_quantumInt]
  congr 1

/-- At `q = 1` the quantum factorial is the ordinary factorial. -/
theorem quantumFactorial_one_unit (k : ℕ) : (1 : Rˣ).quantumFactorial k = (k.factorial : R) := by
  induction k with
  | zero => simp [Units.quantumFactorial]
  | succ k ih =>
    rw [quantumFactorial_succ, ih, Nat.factorial_succ]
    simp
    ring

/-- The quantum factorial does not change when `q` is replaced by `q⁻¹`. -/
theorem quantumFactorial_inv (q : Rˣ) (k : ℕ) : q⁻¹.quantumFactorial k = q.quantumFactorial k := by
  rw [Units.quantumFactorial, Units.quantumFactorial]
  refine prod_congr rfl fun j _ => ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [inv_zpow, ← zpow_neg]
  congr 2
  have : ((j + 1 - 1 - i : ℕ) : ℤ) = (j : ℤ) - i := by omega
  rw [this]
  ring

/-- Ring homomorphisms carry quantum factorials to quantum factorials. -/
theorem map_quantumFactorial {S : Type*} [CommRing S] (f : R →+* S) (q : Rˣ) (k : ℕ) :
    f (q.quantumFactorial k) = (Units.map (f : R →* S) q).quantumFactorial k := by
  simp only [Units.quantumFactorial, map_prod, map_sum]
  refine prod_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [← map_zpow]
  rfl

/-- The quantum factorial agrees with `QuantumGroup.qFactorial`, the product of the balanced
quantum integers `QuantumGroup.qInt`. -/
theorem quantumFactorial_eq_qFactorial (q : Rˣ) (k : ℕ) :
    q.quantumFactorial k = QuantumGroup.qFactorial q k := by
  rw [Units.quantumFactorial, QuantumGroup.qFactorial]
  refine prod_congr rfl fun j _ => ?_
  have h1 : ((j : ℤ) + 1).natAbs = j + 1 := by omega
  have h2 : ((j : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [QuantumGroup.qInt, h1, h2]
  simp only [Int.cast_one, one_mul]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

end CommRing

section Rational

/-- At `q = 2` in `ℚ`: `[2]! = 2 + 1/2 = 5/2`. -/
theorem quantumFactorial_two_at_two :
    (Units.mk0 (2 : ℚ) two_ne_zero).quantumFactorial 2 = 5 / 2 := by
  rw [quantumFactorial_two]
  norm_num

/-- At `q = 2` in `ℚ`: `[3]! = (5/2)(4 + 1 + 1/4) = 105/8`. -/
theorem quantumFactorial_three_at_two :
    (Units.mk0 (2 : ℚ) two_ne_zero).quantumFactorial 3 = 105 / 8 := by
  rw [quantumFactorial_three]
  norm_num

end Rational

section Generic

open LaurentPolynomial

/-- The indeterminate of `ℤ[q, q⁻¹]`, as a unit. -/
noncomputable def indeterminate : (LaurentPolynomial ℤ)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

/-- The generic quantum factorial `[2]_q!` is the Laurent polynomial `q + q⁻¹`. -/
theorem quantumFactorial_two_generic :
    indeterminate.quantumFactorial 2 = T 1 + T (-1) :=
  quantumFactorial_two indeterminate

/-- The generic quantum factorial `[3]_q!` is the Laurent polynomial
`q³ + 2q + 2q⁻¹ + q⁻³`. -/
theorem quantumFactorial_three_generic :
    indeterminate.quantumFactorial 3 = T 3 + 2 * T 1 + 2 * T (-1) + T (-3) := by
  rw [quantumFactorial_three]
  change (T 1 + T (-1)) * (T 1 ^ 2 + 1 + T (-1) ^ 2) = _
  have h1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; simp
  have h3 : (T 3 : LaurentPolynomial ℤ) = T 1 ^ 3 := by rw [T_pow]; simp
  have h3' : (T (-3) : LaurentPolynomial ℤ) = T (-1) ^ 3 := by rw [T_pow]; simp
  rw [h3, h3']
  linear_combination (T 1 + T (-1) : LaurentPolynomial ℤ) * h1

/-- Evaluating the generic quantum factorial at a unit `s` of a commutative ring gives the
quantum factorial at `s`. -/
theorem eval₂_quantumFactorial_generic {S : Type*} [CommRing S] (s : Sˣ) (k : ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom S) s (indeterminate.quantumFactorial k) =
      s.quantumFactorial k := by
  rw [map_quantumFactorial]
  congr 1
  ext
  simp [indeterminate]

end Generic

section RootOfUnity

open Real

/-- The root of unity `s = exp(π √-1 / N)`, as a unit of `ℂ`. -/
noncomputable def rootS (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (π * Complex.I / N)) (Complex.exp_ne_zero _)

/-- `s^m - s^(-m) = 2 √-1 sin(π m / N)`. -/
theorem rootS_zpow_sub (N : ℕ) (m : ℤ) :
    (((rootS N) ^ m : ℂˣ) : ℂ) - (((rootS N) ^ (-m) : ℂˣ) : ℂ) =
      2 * Complex.I * Complex.sin (π * m / N) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, rootS, Units.val_mk0,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.sin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have e1 : ((m : ℂ)) * (π * Complex.I / N) = (π * m / N) * Complex.I := by ring
  have e2 : (((-m : ℤ) : ℂ)) * (π * Complex.I / N) = -(π * m / N) * Complex.I := by
    push_cast; ring
  rw [e1, e2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- At `s = exp(π √-1 / N)` with `N ≥ 2`, the quantum factorial is the product of the quantum
integers `[j] = sin(π j / N) / sin(π / N)` for `j = 1, …, k`. -/
theorem quantumFactorial_rootS (N : ℕ) (hN : 2 ≤ N) (k : ℕ) :
    (rootS N).quantumFactorial k =
      ∏ j ∈ range k, Complex.sin (π * (j + 1 : ℕ) / N) / Complex.sin (π / N) := by
  have hsin : Complex.sin (π / N) ≠ 0 := by
    have hN' : (0 : ℝ) < N := by positivity
    have h : 0 < Real.sin (π / N) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hN']
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [Real.pi_pos]
    have : Complex.sin (π / N) = ((Real.sin (π / N) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact_mod_cast h.ne'
  rw [Units.quantumFactorial]
  refine prod_congr rfl fun j _ => ?_
  have h := sub_inv_mul_quantumInt (rootS N) j
  have h1 := rootS_zpow_sub N 1
  have hj := rootS_zpow_sub N ((j : ℤ) + 1)
  rw [zpow_one, zpow_neg_one] at h1
  rw [h1, hj] at h
  rw [eq_div_iff hsin]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  have e : (π : ℂ) * ((1 : ℤ) : ℂ) / N = π / N := by push_cast; ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- For `N = 2`, where `s = √-1`, the quantum integer `[2]` and so `[2]!` vanish. -/
theorem quantumFactorial_two_rootS_two : (rootS 2).quantumFactorial 2 = 0 := by
  rw [quantumFactorial_rootS 2 le_rfl]
  simp only [prod_range_succ, prod_range_zero, one_mul]
  have : (π : ℂ) * ((1 + 1 : ℕ) : ℂ) / (2 : ℕ) = π := by push_cast; ring
  rw [this, Complex.sin_pi, zero_div, mul_zero]

/-- For `N = 3`: `[2]! = [2] = 2 cos(π/3) = 1`. -/
theorem quantumFactorial_two_rootS_three : (rootS 3).quantumFactorial 2 = 1 := by
  rw [quantumFactorial_rootS 3 (by norm_num)]
  simp only [prod_range_succ, prod_range_zero, one_mul]
  have h1 : Complex.sin (π * ((0 + 1 : ℕ) : ℂ) / (3 : ℕ)) = Complex.sin (π / 3) := by
    congr 1; push_cast; ring
  have h2 : Complex.sin (π * ((1 + 1 : ℕ) : ℂ) / (3 : ℕ)) = Complex.sin (π / 3) := by
    have : (π : ℂ) * ((1 + 1 : ℕ) : ℂ) / (3 : ℕ) = π - π / 3 := by push_cast; ring
    rw [this, Complex.sin_pi_sub]
  have h3 : Complex.sin (π / (3 : ℕ)) = Complex.sin (π / 3) := by congr 1
  have hne : Complex.sin (π / 3) ≠ 0 := by
    have : Complex.sin (π / 3) = ((Real.sin (π / 3) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Real.sin_pi_div_three]
    norm_num
  rw [h1, h2, h3, div_self hne, one_mul]

/-- At `s = exp(π √-1 / N)` with `N ≥ 2`, the quantum factorial `[k]!` vanishes exactly when
`k ≥ N`. -/
theorem quantumFactorial_rootS_eq_zero_iff (N : ℕ) (hN : 2 ≤ N) (k : ℕ) :
    (rootS N).quantumFactorial k = 0 ↔ N ≤ k := by
  have hN' : (0 : ℝ) < N := by positivity
  rw [quantumFactorial_rootS N hN, prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [mem_range] at hj
    by_contra hk
    have hjN : j + 1 < N := by omega
    rcases div_eq_zero_iff.1 h with h0 | h0
    · have hpos : 0 < Real.sin (π * (j + 1 : ℕ) / N) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        rw [div_lt_iff₀ hN']
        have : ((j + 1 : ℕ) : ℝ) < N := by exact_mod_cast hjN
        nlinarith [Real.pi_pos]
      have : Complex.sin (π * (j + 1 : ℕ) / N) = ((Real.sin (π * (j + 1 : ℕ) / N) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this] at h0
      exact hpos.ne' (by exact_mod_cast h0)
    · have hpos : 0 < Real.sin (π / N) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        rw [div_lt_iff₀ hN']
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [Real.pi_pos]
      have : Complex.sin (π / N) = ((Real.sin (π / N) : ℝ) : ℂ) := by push_cast; rfl
      rw [this] at h0
      exact hpos.ne' (by exact_mod_cast h0)
  · intro hk
    refine ⟨N - 1, mem_range.2 (by omega), ?_⟩
    have : (π : ℂ) * ((N - 1 + 1 : ℕ) : ℂ) / N = π := by
      have hN'' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [Nat.sub_add_cancel (by omega)]
      field_simp
    rw [this, Complex.sin_pi, zero_div]

end RootOfUnity

end Units.QuantumFactorial.Sanity

/-
Tests for the quantum integers `{m}` and the quantum factorials `{m}!` of a chosen square root.
-/
import Canon.ColoredJones.QuantumInteger
import Canon.QuantumGroup.QNumber.Sanity
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace ColoredJones.QuantumIntegerSanity

/-- Value. For `q = 4` with the square root `2`: `{1} = 3/2`, `{2} = 15/4`, `{3} = 63/8` and
`{-1} = -3/2`. -/
theorem quantumInteger_two_values :
    quantumInteger 2 1 = 3 / 2 ∧ quantumInteger 2 2 = 15 / 4 ∧ quantumInteger 2 3 = 63 / 8 ∧
      quantumInteger 2 (-1) = -3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [quantumInteger] <;> norm_num [zpow_neg]

/-- Value. For the same `q = 4` with the other square root `-2` the odd quantum integers change
their sign: `{1} = -3/2`, `{2} = 15/4`, `{3} = -63/8`.  The square root is a datum. -/
theorem quantumInteger_neg_two_values :
    quantumInteger (-2) 1 = -3 / 2 ∧ quantumInteger (-2) 2 = 15 / 4 ∧
      quantumInteger (-2) 3 = -63 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [quantumInteger] <;> norm_num [zpow_neg]

/-- Value. For `q = -1` with the square root `i`: `{1} = 2i`, `{2} = 0`, `{3} = -2i`, `{4} = 0`. -/
theorem quantumInteger_I_values :
    quantumInteger Complex.I 1 = 2 * Complex.I ∧ quantumInteger Complex.I 2 = 0 ∧
      quantumInteger Complex.I 3 = -2 * Complex.I ∧ quantumInteger Complex.I 4 = 0 := by
  have h2 : Complex.I ^ (2 : ℤ) = -1 := by exact_mod_cast Complex.I_sq
  have h3 : Complex.I ^ (3 : ℤ) = -Complex.I := by exact_mod_cast Complex.I_pow_three
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by exact_mod_cast Complex.I_pow_four
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [quantumInteger, zpow_neg, zpow_one, Complex.inv_I]; ring
  · simp only [quantumInteger, zpow_neg, h2]; norm_num
  · simp only [quantumInteger, zpow_neg, h3, inv_neg, Complex.inv_I]; ring
  · simp only [quantumInteger, zpow_neg, h4]; norm_num

/-- Value. The quantum integer of `0` is `0`. -/
theorem quantumInteger_zero (s : ℂ) : quantumInteger s 0 = 0 := by
  simp [quantumInteger]

/-- Value. The quantum integer of `1` is `q^{1/2} - q^{-1/2}`. -/
theorem quantumInteger_one (s : ℂ) : quantumInteger s 1 = s - s⁻¹ := by
  simp [quantumInteger]

/-- Property. The quantum integer is odd in `m`. -/
theorem quantumInteger_neg (s : ℂ) (m : ℤ) : quantumInteger s (-m) = -quantumInteger s m := by
  simp [quantumInteger]

/-- Property. The second term is the inverse of the first: `{m} = s ^ m - (s ^ m)⁻¹`. -/
theorem quantumInteger_eq_sub_inv (s : ℂ) (m : ℤ) : quantumInteger s m = s ^ m - (s ^ m)⁻¹ := by
  simp [quantumInteger, zpow_neg]

/-- Property. The square of `{m}` depends on `q = s ^ 2` alone: it is `q ^ m + q ^ (-m) - 2`. -/
theorem quantumInteger_sq {s : ℂ} (hs : s ≠ 0) (m : ℤ) :
    quantumInteger s m ^ 2 = (s ^ 2) ^ m + (s ^ 2) ^ (-m) - 2 := by
  have h : s ^ m ≠ 0 := zpow_ne_zero m hs
  have e : (s ^ 2) ^ m = s ^ m * s ^ m := by
    rw [← zpow_natCast s 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, sq]
  rw [quantumInteger, zpow_neg, zpow_neg, e]
  field_simp
  ring

/-- Property. The other square root of `q` multiplies `{m}` by `(-1) ^ m`. -/
theorem quantumInteger_neg_root (s : ℂ) (m : ℤ) :
    quantumInteger (-s) m = (-1) ^ m * quantumInteger s m := by
  have h1 : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by
    rw [← inv_zpow]; norm_num
  rw [quantumInteger, quantumInteger, neg_eq_neg_one_mul s, mul_zpow, mul_zpow, zpow_neg (-1 : ℂ),
    h1]
  ring

/-- Property. Replacing `q` by its inverse changes the sign of `{m}`. -/
theorem quantumInteger_inv_root (s : ℂ) (m : ℤ) :
    quantumInteger s⁻¹ m = -quantumInteger s m := by
  simp [quantumInteger, zpow_neg]

/-- Property. The quantum integers in the notation of the cited page: for the principal square
root `q ^ (1/2)` of a complex number `q`, the number `{m}` is the difference of the complex powers
`q ^ (m/2)` and `q ^ (-m/2)`. -/
theorem quantumInteger_cpow (q : ℂ) (m : ℤ) :
    quantumInteger (q ^ (1 / 2 : ℂ)) m = q ^ ((m : ℂ) / 2) - q ^ (-(m : ℂ) / 2) := by
  have h1 : (q ^ (1 / 2 : ℂ)) ^ m = q ^ ((m : ℂ) / 2) := by
    rw [← Complex.cpow_mul_int]; congr 1; ring
  have h2 : (q ^ (1 / 2 : ℂ)) ^ (-m) = q ^ (-(m : ℂ) / 2) := by
    rw [← Complex.cpow_mul_int]; congr 1; push_cast; ring
  rw [quantumInteger, h1, h2]

/-- Property. The principal square root `q ^ (1/2)` is a square root of `q`. -/
theorem cpow_half_sq (q : ℂ) : (q ^ (1 / 2 : ℂ)) ^ 2 = q := by
  rw [← Complex.cpow_mul_nat]
  norm_num

/-- Value. On the unit circle, for `q = e^{2ix}` with the square root `e^{ix}`, the quantum
integer `{m}` is `2i sin(mx)`. -/
theorem quantumInteger_exp (x : ℂ) (m : ℤ) :
    quantumInteger (Complex.exp (Complex.I * x)) m = 2 * Complex.I * Complex.sin (m * x) := by
  have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [quantumInteger, ← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.sin]
  have e1 : ((m : ℤ) : ℂ) * (Complex.I * x) = (m : ℂ) * x * Complex.I := by ring
  have e2 : ((-m : ℤ) : ℂ) * (Complex.I * x) = -((m : ℂ) * x) * Complex.I := by push_cast; ring
  rw [e1, e2]
  linear_combination
    (Complex.exp (↑m * x * Complex.I) - Complex.exp (-(↑m * x) * Complex.I)) * h

/-- Property. For `q ≠ 0` the quantum integer `{m}` vanishes exactly when `q ^ m = 1`. -/
theorem quantumInteger_eq_zero_iff {s : ℂ} (hs : s ≠ 0) (m : ℤ) :
    quantumInteger s m = 0 ↔ (s ^ 2) ^ m = 1 := by
  have h : s ^ m ≠ 0 := zpow_ne_zero m hs
  have e : (s ^ 2) ^ m = s ^ m * s ^ m := by
    rw [← zpow_natCast s 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, sq]
  rw [quantumInteger, zpow_neg, e, sub_eq_zero]
  constructor
  · intro h1
    calc s ^ m * s ^ m = s ^ m * (s ^ m)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ h
  · intro h1
    exact eq_inv_of_mul_eq_one_left h1

/-- Non-example. For `q = 4` the quantum integer `{m}` is not the integer `m`, and it is not the
balanced quantum integer `[m] = {m}/{1}` either: `{1} ≠ 1`. -/
theorem quantumInteger_two_one_ne_one : quantumInteger 2 1 ≠ 1 := by
  simp only [quantumInteger]; norm_num [zpow_neg]

/-- Property. The quantum integer `{m}` is `{1}` times the balanced quantum integer `[m]` of the
unit `s`, the notion `QuantumGroup.qInt`. -/
theorem quantumInteger_eq_mul_qInt (v : ℂˣ) (m : ℤ) :
    quantumInteger (v : ℂ) m = ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) * QuantumGroup.qInt v m := by
  rw [QuantumGroup.sub_inv_mul_qInt_eq, quantumInteger, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val]

/-- Default. For `s = 0`, which is the square root of no non-zero `q`, every quantum integer is
`0`. -/
theorem quantumInteger_zero_root (m : ℤ) : quantumInteger 0 m = 0 := by
  rcases eq_or_ne m 0 with rfl | h
  · simp [quantumInteger]
  · simp [quantumInteger, zero_zpow _ h, zero_zpow _ (neg_ne_zero.mpr h)]

/-- Property. The quantum integer `{N}` is `{1}` times the balanced geometric sum
`∑_{i < N} q^{(2i - N + 1)/2}`, the trace of the diagonal matrix with these entries. -/
theorem quantumInteger_one_mul_sum {s : ℂ} (hs : s ≠ 0) (N : ℕ) :
    quantumInteger s 1 * ∑ i ∈ Finset.range N, s ^ (2 * (i : ℤ) - N + 1) =
      quantumInteger s N := by
  have h : ∀ i : ℕ, quantumInteger s 1 * s ^ (2 * (i : ℤ) - N + 1) =
      s ^ (2 * ((i + 1 : ℕ) : ℤ) - N) - s ^ (2 * (i : ℤ) - N) := by
    intro i
    have e1 : s * s ^ (2 * (i : ℤ) - N + 1) = s ^ (2 * ((i + 1 : ℕ) : ℤ) - N) := by
      rw [← zpow_one_add₀ hs]
      congr 1
      push_cast
      ring
    have e2 : s⁻¹ * s ^ (2 * (i : ℤ) - N + 1) = s ^ (2 * (i : ℤ) - N) := by
      rw [zpow_add_one₀ hs, mul_comm, mul_assoc, mul_inv_cancel₀ hs, mul_one]
    rw [quantumInteger, zpow_neg, zpow_one, sub_mul, e1, e2]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_range_sub (fun i : ℕ => s ^ (2 * (i : ℤ) - N)), quantumInteger]
  congr 2 <;> push_cast <;> ring

/-- Value. For `q = 4` with the square root `2` and `N = 3`: `{1}(q^{-1} + 1 + q) = 63/8`. -/
theorem quantumInteger_two_three_sum :
    quantumInteger 2 1 * ((2 : ℂ) ^ (-2 : ℤ) + 1 + 2 ^ (2 : ℤ)) = quantumInteger 2 3 := by
  simp only [quantumInteger]
  norm_num [zpow_neg]

/-- Value. The quantum factorial of `0` is `1`. -/
theorem quantumFactorial_zero (s : ℂ) : quantumFactorial s 0 = 1 := by
  simp [quantumFactorial]

/-- Property. `{m + 1}! = {m}! {m + 1}`. -/
theorem quantumFactorial_succ (s : ℂ) (m : ℕ) :
    quantumFactorial s (m + 1) = quantumFactorial s m * quantumInteger s (m + 1) := by
  rw [quantumFactorial, quantumFactorial, Finset.prod_Icc_succ_top (by omega)]
  push_cast
  rfl

/-- Value. `{1}! = {1}` and `{2}! = {1}{2}`. -/
theorem quantumFactorial_one_two (s : ℂ) :
    quantumFactorial s 1 = quantumInteger s 1 ∧
      quantumFactorial s 2 = quantumInteger s 1 * quantumInteger s 2 := by
  refine ⟨?_, ?_⟩
  · rw [quantumFactorial_succ, quantumFactorial_zero, one_mul]; rfl
  · rw [quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_zero, one_mul]; rfl

/-- Value. For `q = 4` with the square root `2`: `{2}! = 45/8` and `{3}! = 2835/64`. -/
theorem quantumFactorial_two_values :
    quantumFactorial 2 2 = 45 / 8 ∧ quantumFactorial 2 3 = 2835 / 64 := by
  obtain ⟨h1, h2, h3, -⟩ := quantumInteger_two_values
  have e2 : quantumFactorial 2 2 = 45 / 8 := by
    rw [(quantumFactorial_one_two 2).2, h1, h2]; norm_num
  refine ⟨e2, ?_⟩
  rw [quantumFactorial_succ, e2]
  have : quantumInteger 2 ((2 : ℕ) + 1 : ℤ) = 63 / 8 := by
    have : ((2 : ℕ) + 1 : ℤ) = 3 := by norm_num
    rw [this, h3]
  rw [this]; norm_num

/-- Value. For `q = -1` with the square root `i` the quantum factorials `{m}!` vanish from
`m = 2` on, as `{2} = 0`. -/
theorem quantumFactorial_I_eq_zero (m : ℕ) (hm : 2 ≤ m) : quantumFactorial Complex.I m = 0 := by
  rw [quantumFactorial]
  apply Finset.prod_eq_zero (i := 2) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
  exact_mod_cast quantumInteger_I_values.2.1

/-- Property. For `q ≠ 0` the quantum factorial `{m}!` is non-zero exactly when `q ^ j ≠ 1` for
`j = 1, …, m`. -/
theorem quantumFactorial_ne_zero_iff {s : ℂ} (hs : s ≠ 0) (m : ℕ) :
    quantumFactorial s m ≠ 0 ↔ ∀ j : ℕ, 1 ≤ j → j ≤ m → (s ^ 2) ^ j ≠ 1 := by
  rw [quantumFactorial, Finset.prod_ne_zero_iff]
  constructor
  · intro h j h1 h2 e
    refine h j (Finset.mem_Icc.mpr ⟨h1, h2⟩) ((quantumInteger_eq_zero_iff hs j).mpr ?_)
    exact_mod_cast e
  · intro h j hj e
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    refine h j h1 h2 ?_
    have := (quantumInteger_eq_zero_iff hs j).mp e
    exact_mod_cast this

/-- Default. For `s = 0` the quantum factorial `{m}!` is `0` for `m ≥ 1`. -/
theorem quantumFactorial_zero_root (m : ℕ) (hm : 1 ≤ m) : quantumFactorial 0 m = 0 := by
  rw [quantumFactorial]
  exact Finset.prod_eq_zero (i := 1) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) (quantumInteger_zero_root _)

/-- Property. The quantum factorial `{m}!` is `{1} ^ m` times the balanced quantum factorial
`[m]!` of the unit `s`, the notion `QuantumGroup.qFactorial`. -/
theorem quantumFactorial_eq_mul_qFactorial (v : ℂˣ) (m : ℕ) :
    quantumFactorial (v : ℂ) m =
      ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) ^ m * QuantumGroup.qFactorial v m := by
  induction m with
  | zero => simp [quantumFactorial_zero, QuantumGroup.qFactorial_zero_eq]
  | succ m ih =>
    rw [quantumFactorial_succ, ih, QuantumGroup.qFactorial_succ_eq, quantumInteger_eq_mul_qInt]
    push_cast
    ring

end ColoredJones.QuantumIntegerSanity

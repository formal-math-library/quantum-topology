import Canon.Lemmas.AkutsuDeguchiOhtsuki.Bracket
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The representation `F(p)` of Akutsu, Deguchi and Ohtsuki: first properties

The operators of `AkutsuDeguchiOhtsuki.representation N hN p` on the basis `f_0, …, f_{N-1}` of
`ℂ^N`, written `Pi.single i 1`: the formulas of Murakami and Murakami for `X`, `Y` and `K`, the
vanishing of `X^N` and `Y^N`, the scalar `K^{2N}`, the value of the quantum Casimir element, the
representation at `p = (N - 1)/2`, where the square roots are the numbers `[i]`, and the
invariant line at `p = 0`.
-/

namespace AkutsuDeguchiOhtsuki

open QuantumSl2 QuantumSl2.HalfLetter

/-- The unit `s = exp(π√-1/N)` of the complex numbers. -/
noncomputable abbrev sUnit (N : ℕ) : ℂˣ := Units.mk0 (sPow N 1) (Complex.exp_ne_zero _)

/-! ### The three operators in coordinates -/

/-- `X` in coordinates: `(X v)_i = √([2p - i][i + 1]) v_{i+1}`, and `0` for `i = N - 1`. -/
theorem raising_apply (N : ℕ) (p : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    raising N p v i = if h : (i : ℕ) + 1 < N then
      (qBracket N (2 * p - (i : ℕ)) * qBracket N ((i : ℕ) + 1)) ^ (2⁻¹ : ℂ) * v ⟨i + 1, h⟩
      else 0 := by
  unfold raising
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- `Y` in coordinates: `(Y v)_i = √([2p - (i - 1)][i]) v_{i-1}`, and `0` for `i = 0`. -/
theorem lowering_apply (N : ℕ) (p : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    lowering N p v i = if h : 0 < (i : ℕ) then
      (qBracket N (2 * p - ((i : ℕ) - 1)) * qBracket N (i : ℕ)) ^ (2⁻¹ : ℂ) *
        v ⟨i - 1, by omega⟩ else 0 := by
  unfold lowering
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- `K` in coordinates: `(K v)_i = s^{p-i} v_i`. -/
theorem cartan_apply (N : ℕ) (p : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    cartan N p v i = sPow N (p - (i : ℕ)) * v i :=
  rfl

/-- `K⁻¹` in coordinates. -/
theorem cartan_symm_apply (N : ℕ) (p : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    (cartan N p).symm v i = (sPow N (p - (i : ℕ)))⁻¹ * v i :=
  rfl

/-! ### The images of the generators -/

/-- The generator `E` acts by `X`. -/
theorem representation_gen_E (N : ℕ) (hN : 2 ≤ N) (p : ℂ) :
    representation N hN p (UqTilde.gen (sUnit N) E) = raising N p := by
  simp [representation, UqTilde.gen]

/-- The generator `F` acts by `Y`. -/
theorem representation_gen_F (N : ℕ) (hN : 2 ≤ N) (p : ℂ) :
    representation N hN p (UqTilde.gen (sUnit N) F) = lowering N p := by
  simp [representation, UqTilde.gen]

/-- The generator `kHalf` acts by `K`. -/
theorem representation_gen_kHalf (N : ℕ) (hN : 2 ≤ N) (p : ℂ) :
    representation N hN p (UqTilde.gen (sUnit N) kHalf) = (cartan N p).toLinearMap := by
  simp [representation, UqTilde.gen]

/-- The generator `kHalfInv` acts by `K⁻¹`. -/
theorem representation_gen_kHalfInv (N : ℕ) (hN : 2 ≤ N) (p : ℂ) :
    representation N hN p (UqTilde.gen (sUnit N) kHalfInv) = (cartan N p).symm.toLinearMap := by
  simp [representation, UqTilde.gen]

/-! ### The action on the basis `f_i = Pi.single i 1` -/

/-- `X f_{i+1} = √([2p - i][i + 1]) f_i`. -/
theorem raising_single_succ (N : ℕ) (p : ℂ) (i : ℕ) (h : i + 1 < N) :
    raising N p (Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ)) =
      (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) •
        Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ) := by
  funext j
  simp only [raising_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
  by_cases hj : (j : ℕ) = i
  · simp [hj, h]
  · simp [hj]

/-- `X f_0 = 0`. -/
theorem raising_single_zero (N : ℕ) (p : ℂ) (h : 0 < N) :
    raising N p (Pi.single (⟨0, h⟩ : Fin N) (1 : ℂ)) = 0 := by
  funext j
  simp only [raising_apply, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
  simp

/-- `Y f_i = √([2p - i][i + 1]) f_{i+1}` for `i + 1 < N`. -/
theorem lowering_single (N : ℕ) (p : ℂ) (i : ℕ) (h : i + 1 < N) :
    lowering N p (Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ)) =
      (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) •
        Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ) := by
  funext j
  simp only [lowering_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
  by_cases hj : (j : ℕ) = i + 1
  · have h0 : 0 < (j : ℕ) := by omega
    have h1 : (j : ℕ) - 1 = i := by omega
    simp [hj]
  · by_cases h0 : 0 < (j : ℕ)
    · have h1 : ¬ ((j : ℕ) - 1 = i) := by omega
      simp [hj, h0, h1]
    · simp [hj, h0]

/-- `Y f_{N-1} = 0`. -/
theorem lowering_single_last (N : ℕ) (p : ℂ) (i : Fin N) (h : (i : ℕ) + 1 = N) :
    lowering N p (Pi.single i (1 : ℂ)) = 0 := by
  funext j
  simp only [lowering_apply, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
  have hj : ¬ ((j : ℕ) - 1 = (i : ℕ) ∧ 0 < (j : ℕ)) := by
    have := j.isLt
    omega
  by_cases h0 : 0 < (j : ℕ)
  · have h1 : ¬ ((j : ℕ) - 1 = (i : ℕ)) := fun h1 => hj ⟨h1, h0⟩
    simp [h0, h1]
  · simp [h0]

/-- `K f_i = s^{p-i} f_i`. -/
theorem cartan_single (N : ℕ) (p : ℂ) (i : Fin N) :
    cartan N p (Pi.single i (1 : ℂ)) = sPow N (p - (i : ℕ)) • Pi.single i (1 : ℂ) := by
  funext j
  simp only [cartan_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj]

/-! ### Powers of the operators -/

/-- The `n`-th power of `X` kills the coordinates `i` with `N ≤ i + n`. -/
theorem raising_pow_apply_eq_zero (N : ℕ) (p : ℂ) (n : ℕ) (v : Fin N → ℂ) (i : Fin N)
    (h : N ≤ (i : ℕ) + n) : (raising N p ^ n) v i = 0 := by
  induction n generalizing i with
  | zero => exact absurd i.isLt (by omega)
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, raising_apply]
    split_ifs with h1
    · rw [ih ⟨i + 1, h1⟩ (by simp only; omega), mul_zero]
    · rfl

/-- `X^N = 0`. -/
theorem raising_pow_self (N : ℕ) (p : ℂ) : raising N p ^ N = 0 :=
  LinearMap.ext fun v => funext fun i => raising_pow_apply_eq_zero N p N v i (by omega)

/-- The `n`-th power of `Y` kills the coordinates `i < n`. -/
theorem lowering_pow_apply_eq_zero (N : ℕ) (p : ℂ) (n : ℕ) (v : Fin N → ℂ) (i : Fin N)
    (h : (i : ℕ) < n) : (lowering N p ^ n) v i = 0 := by
  induction n generalizing i with
  | zero => exact absurd h (by omega)
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, lowering_apply]
    split_ifs with h1
    · rw [ih ⟨i - 1, by omega⟩ (by simp only; omega), mul_zero]
    · rfl

/-- `Y^N = 0`. -/
theorem lowering_pow_self (N : ℕ) (p : ℂ) : lowering N p ^ N = 0 :=
  LinearMap.ext fun v => funext fun i => lowering_pow_apply_eq_zero N p N v i i.isLt

/-- The powers of `K` in coordinates. -/
theorem cartan_pow_apply (N : ℕ) (p : ℂ) (n : ℕ) (v : Fin N → ℂ) (i : Fin N) :
    ((cartan N p).toLinearMap ^ n) v i = sPow N (p - (i : ℕ)) ^ n * v i := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LinearEquiv.coe_coe, cartan_apply]
    ring

/-- `K^{2N}` is the scalar `exp(2π√-1 p)`, written `s^{2Np}`. -/
theorem cartan_pow_two_mul (N : ℕ) (hN : N ≠ 0) (p : ℂ) :
    (cartan N p).toLinearMap ^ (2 * N) = sPow N (2 * N * p) • (1 : Module.End ℂ (Fin N → ℂ)) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [cartan_pow_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul,
    ← sPow_natCast_mul]
  congr 1
  have h1 : sPow N (((2 * N : ℕ) : ℂ) * (p - (i : ℕ))) =
      sPow N (2 * N * p) * (sPow N (((i : ℕ) : ℂ) * (2 * N)))⁻¹ := by
    rw [← sPow_neg, ← sPow_add]
    congr 1
    push_cast
    ring
  have h2 : sPow N (((i : ℕ) : ℂ) * (2 * N)) = 1 := by
    have h3 : sPow N (2 * N) = 1 := by
      have := sPow_add_two_mul_self hN 0
      rwa [zero_add, sPow_zero] at this
    rw [sPow_natCast_mul, h3, one_pow]
  rw [h1, h2, inv_one, mul_one]

/-! ### The products `XY` and `YX`, and the Casimir element -/

/-- The square of the chosen square root. -/
theorem cpow_half_mul_cpow_half (z : ℂ) : z ^ (2⁻¹ : ℂ) * z ^ (2⁻¹ : ℂ) = z := by
  rw [← sq]
  exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero

/-- `(XY v)_i = [2p - i][i + 1] v_i`. -/
theorem raising_lowering_apply (N : ℕ) (p : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    raising N p (lowering N p v) i =
      qBracket N (2 * p - (i : ℕ)) * qBracket N ((i : ℕ) + 1) * v i := by
  rw [raising_apply]
  split_ifs with h
  · rw [lowering_apply, dif_pos (Nat.succ_pos _)]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← mul_assoc,
      cpow_half_mul_cpow_half]
    rfl
  · have hi : (i : ℕ) + 1 = N := by
      have := i.isLt
      omega
    rw [show ((i : ℕ) : ℂ) + 1 = N by exact_mod_cast hi, qBracket_self]
    ring

/-- `(YX v)_i = [2p - i + 1][i] v_i`. -/
theorem lowering_raising_apply (N : ℕ) (p : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    lowering N p (raising N p v) i =
      qBracket N (2 * p - (i : ℕ) + 1) * qBracket N (i : ℕ) * v i := by
  rw [lowering_apply]
  split_ifs with h
  · rw [raising_apply, dif_pos (show (i : ℕ) - 1 + 1 < N by have := i.isLt; omega)]
    rw [show ((((i : ℕ) - 1 : ℕ)) : ℂ) = (i : ℕ) - 1 by
        rw [Nat.cast_sub (by omega)]; simp only [Nat.cast_one],
      sub_add_cancel, ← mul_assoc, cpow_half_mul_cpow_half,
      show 2 * p - (((i : ℕ) : ℂ) - 1) = 2 * p - (i : ℕ) + 1 by ring]
    congr 2
    exact Fin.ext (by simp only; omega)
  · have hi : (i : ℕ) = 0 := by omega
    rw [hi]
    simp only [CharP.cast_eq_zero, sub_zero, qBracket_zero, mul_zero, zero_mul]

/-- The quantum Casimir element `EF + (s⁻¹K² + sK⁻²)/(s - s⁻¹)²` acts on `F(p)` by the scalar
`(s^{2p+1} + s^{-2p-1})/(s - s⁻¹)²`. -/
theorem representation_casimir (N : ℕ) (hN : 2 ≤ N) (p : ℂ) :
    representation N hN p (UqTilde.casimir (sUnit N)) =
      ((sPow N (2 * p + 1) + sPow N (-(2 * p + 1))) / (sPow N 1 - sPow N (-1)) ^ 2) •
        (1 : Module.End ℂ (Fin N → ℂ)) := by
  have hD := sPow_one_sub_sPow_neg_one_ne_zero hN
  have hq : ((sUnit N : ℂˣ) : ℂ) = sPow N 1 := rfl
  have hqi : (((sUnit N)⁻¹ : ℂˣ) : ℂ) = sPow N (-1) := by
    rw [Units.val_inv_eq_inv_val, hq, sPow_neg]
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [UqTilde.casimir, map_add, map_mul, map_smul, representation_gen_E,
    representation_gen_F, representation_gen_kHalf, representation_gen_kHalfInv, hq, hqi,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Module.End.one_apply, sq, LinearEquiv.coe_coe, raising_lowering_apply,
    cartan_apply, cartan_symm_apply]
  have hx := sPow_ne_zero N p
  have hy := sPow_ne_zero N (i : ℕ)
  have ht := sPow_ne_zero N 1
  have e1 : sPow N (2 * p - (i : ℕ)) = sPow N p * sPow N p / sPow N (i : ℕ) := by
    rw [← sPow_add, ← sPow_sub]; congr 1; ring
  have e2 : sPow N (-(2 * p - (i : ℕ))) = sPow N (i : ℕ) / (sPow N p * sPow N p) := by
    rw [← sPow_add, ← sPow_sub]; congr 1; ring
  have e3 : sPow N ((i : ℕ) + 1) = sPow N (i : ℕ) * sPow N 1 := sPow_add _ _ _
  have e4 : sPow N (-(((i : ℕ) : ℂ) + 1)) = (sPow N (i : ℕ) * sPow N 1)⁻¹ := by
    rw [sPow_neg, sPow_add]
  have e5 : sPow N (p - (i : ℕ)) = sPow N p / sPow N (i : ℕ) := sPow_sub _ _ _
  have e6 : sPow N (2 * p + 1) = sPow N p * sPow N p * sPow N 1 := by
    rw [← sPow_add, ← sPow_add]; congr 1; ring
  have e7 : sPow N (-(2 * p + 1)) = (sPow N p * sPow N p * sPow N 1)⁻¹ := by
    rw [sPow_neg, e6]
  have e8 : sPow N (-1) = (sPow N 1)⁻¹ := sPow_neg _ _
  rw [e8] at hD
  simp only [qBracket, e1, e2, e3, e4, e5, e6, e7, e8]
  field_simp
  ring

/-! ### Special parameters -/

/-- The chosen square root of the square of a real number `r ≥ 0` is `r`. -/
theorem cpow_half_ofReal_mul_self {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) * r) ^ (2⁻¹ : ℂ) = r := by
  have h := Complex.ofReal_cpow (mul_self_nonneg r) (2⁻¹ : ℝ)
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hr] at h
  have h' := h.symm
  push_cast at h'
  rw [show (2⁻¹ : ℂ) = 1 / 2 by norm_num]
  exact h'

/-- At `p = (N - 1)/2` the square roots are the numbers `[i + 1]`:
`√([2p - i][i + 1]) = [i + 1]` for `i + 1 < N`. -/
theorem cpow_half_qBracket_mul (N : ℕ) (hN : 2 ≤ N) (i : ℕ) (h : i + 1 < N) :
    (qBracket N (2 * (((N : ℂ) - 1) / 2) - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) =
      qBracket N (i + 1) := by
  have hN0 : N ≠ 0 := by omega
  rw [show 2 * (((N : ℂ) - 1) / 2) - i = N - (i + 1) by ring, qBracket_self_sub hN0]
  have hr : qBracket N ((i : ℂ) + 1) = ((Real.sin (((i : ℝ) + 1) * Real.pi / N) /
      Real.sin (Real.pi / N) : ℝ) : ℂ) := by
    rw [← qBracket_ofReal]
    push_cast
    rfl
  have hpos := sin_div_sin_pos hN (x := (i : ℝ) + 1) (by positivity) (by exact_mod_cast h)
  rw [hr, cpow_half_ofReal_mul_self hpos.le]

/-- At `p = 0` the coefficient of `Y f_0` vanishes: `√([0][1]) = 0`. -/
theorem lowering_zero_single_zero (N : ℕ) (h : 0 < N) :
    lowering N 0 (Pi.single (⟨0, h⟩ : Fin N) (1 : ℂ)) = 0 := by
  by_cases h1 : 0 + 1 < N
  · have := lowering_single N 0 0 h1
    rw [Nat.cast_zero, mul_zero, sub_zero, qBracket_zero, zero_mul,
      Complex.zero_cpow (by norm_num), zero_smul] at this
    exact this
  · exact lowering_single_last N 0 ⟨0, h⟩ (by simp only; omega)

/-! ### Other choices of the square roots -/

/-- The signs `d_i` that pass from the chosen square roots to the square roots `r_i`:
`d_0 = 1`, and `d_{i+1}` is `d_i` or `-d_i` according as `r_i` is the chosen square root of
`[2p - i][i + 1]` or not. -/
noncomputable def rootSign (N : ℕ) (p : ℂ) (r : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | i + 1 => rootSign N p r i *
      (if r i = (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) then 1 else -1)

/-- The signs are `1` or `-1`. -/
theorem rootSign_eq_one_or (N : ℕ) (p : ℂ) (r : ℕ → ℂ) (i : ℕ) :
    rootSign N p r i = 1 ∨ rootSign N p r i = -1 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [rootSign]
    split_ifs
    · simpa using ih
    · rcases ih with h | h <;> simp [h]

/-- If `r_i² = [2p - i][i + 1]`, then `d_{i+1} √([2p - i][i + 1]) = d_i r_i`. -/
theorem rootSign_succ_mul (N : ℕ) (p : ℂ) (r : ℕ → ℂ) (i : ℕ)
    (hr : r i ^ 2 = qBracket N (2 * p - i) * qBracket N (i + 1)) :
    rootSign N p r (i + 1) * (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) =
      rootSign N p r i * r i := by
  rw [rootSign]
  split_ifs with h
  · rw [mul_one, ← h]
  · have h2 := cpow_half_mul_cpow_half (qBracket N (2 * p - i) * qBracket N (i + 1))
    rw [← hr] at h2
    have h3 : (r i - (r i ^ 2) ^ (2⁻¹ : ℂ)) * (r i + (r i ^ 2) ^ (2⁻¹ : ℂ)) = 0 := by
      linear_combination -h2
    rw [← hr] at h ⊢
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (sub_eq_zero.mp h4) h
    · linear_combination -(rootSign N p r i) * h4

/-- Another choice `r_i` of the square roots of the numbers `[2p - i][i + 1]` gives the same
operators in the basis `d_i f_i`, where the `d_i` are signs:
`X (d_{i+1} f_{i+1}) = r_i d_i f_i` and `Y (d_i f_i) = r_i d_{i+1} f_{i+1}`. -/
theorem raising_lowering_rootSign (N : ℕ) (p : ℂ) (r : ℕ → ℂ)
    (hr : ∀ i, r i ^ 2 = qBracket N (2 * p - i) * qBracket N (i + 1)) (i : ℕ) (h : i + 1 < N) :
    raising N p (rootSign N p r (i + 1) • Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ)) =
        r i • rootSign N p r i • Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ) ∧
      lowering N p (rootSign N p r i • Pi.single (⟨i, by omega⟩ : Fin N) (1 : ℂ)) =
        r i • rootSign N p r (i + 1) • Pi.single (⟨i + 1, h⟩ : Fin N) (1 : ℂ) := by
  have key := rootSign_succ_mul N p r i (hr i)
  have key' : rootSign N p r i * (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) =
      rootSign N p r (i + 1) * r i := by
    rcases rootSign_eq_one_or N p r i with h1 | h1 <;>
      rcases rootSign_eq_one_or N p r (i + 1) with h2 | h2 <;>
      rw [h1, h2] at key ⊢ <;> first | linear_combination key | linear_combination -key
  constructor
  · rw [map_smul, raising_single_succ, smul_smul, smul_smul, key, mul_comm]
  · rw [map_smul, lowering_single N p i h, smul_smul, smul_smul, key', mul_comm]

end AkutsuDeguchiOhtsuki

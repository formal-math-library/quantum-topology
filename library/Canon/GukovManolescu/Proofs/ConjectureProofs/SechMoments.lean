/-
The Abel values of polynomials against alternating signs and the series of `sech`.
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Alternating sums of polynomials

* `ConjectureProofs.GukovManolescu.abelValue`: the linear functional `p ↦ ∑_b (-1)^b p(b)`,
  summed in the sense of Abel, given by its values on monomials.
* `ConjectureProofs.GukovManolescu.abelValue_binomPoly`: its values on the binomial basis.
* `ConjectureProofs.GukovManolescu.le_abelValue_thetaPoly`: the coefficients of the partial
  theta series `∑_b (-1)^b q^(b(b+1)/2 - 1)` at `q = e^h` alternate in sign and grow factorially.
-/

open Polynomial
open scoped Nat ComplexOrder

namespace ConjectureProofs.GukovManolescu

/-- The value on `X ^ n`. -/
noncomputable def abelMoment (n : ℕ) : ℚ :=
  ((if n = 0 then 1 else 0) - ∑ l : Fin n, (n.choose l : ℚ) * abelMoment l) / 2

/-- The alternating sum `∑_b (-1)^b p(b)` in the sense of Abel. -/
noncomputable def abelValue : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun n => LinearMap.mulRight ℚ (abelMoment n)

theorem abelValue_X_pow (n : ℕ) : abelValue (X ^ n) = abelMoment n := by
  rw [abelValue, lsum_apply, X_pow_eq_monomial, sum_monomial_index] <;> simp

/-- The telescoping rule. -/
theorem abelValue_comp_add (p : ℚ[X]) : abelValue (p.comp (X + 1) + p) = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, eval_add, ← hp, ← hq, ← map_add]
    congr 1
    ring
  | monomial n a =>
    have key : abelValue ((X + 1) ^ n + X ^ n) = (0 : ℚ) ^ n := by
      rw [add_pow, map_add, map_sum, Finset.sum_range_succ, abelValue_X_pow]
      have h := abelMoment.eq_1 n
      rw [Fin.sum_univ_eq_sum_range (fun l => (n.choose l : ℚ) * abelMoment l) n] at h
      have h1 : ∀ l, abelValue (X ^ l * 1 ^ (n - l) * (n.choose l : ℚ[X])) =
          (n.choose l : ℚ) * abelMoment l := by
        intro l
        rw [one_pow, mul_one, mul_comm, ← C_eq_natCast, ← smul_eq_C_mul, map_smul,
          abelValue_X_pow, smul_eq_mul]
      simp only [h1]
      rw [Nat.choose_self, Nat.cast_one, one_mul]
      rw [zero_pow_eq]
      linarith
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, ← mul_add, ← smul_eq_C_mul, map_smul, key,
      eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]

/-- The polynomial `b ↦ b.choose i`. -/
noncomputable def binomPoly (i : ℕ) : ℚ[X] := C (i ! : ℚ)⁻¹ * descPochhammer ℚ i

theorem eval_binomPoly (i b : ℕ) : (binomPoly i).eval (b : ℚ) = b.choose i := by
  rw [binomPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast i.factorial_ne_zero), one_mul]

/-- A polynomial with rational coefficients is fixed by its values at the naturals. -/
theorem poly_ext_nat {p q : ℚ[X]} (h : ∀ b : ℕ, p.eval (b : ℚ) = q.eval (b : ℚ)) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q <|
    (Set.infinite_range_of_injective (f := fun b : ℕ => (b : ℚ)) Nat.cast_injective).mono <| by
      rintro _ ⟨b, rfl⟩
      exact h b

/-- The values on the binomial basis. -/
theorem abelValue_binomPoly (i : ℕ) : abelValue (binomPoly i) = (-1) ^ i / 2 ^ (i + 1) := by
  induction i with
  | zero =>
    have h : binomPoly 0 = X ^ 0 := poly_ext_nat fun b => by simp [eval_binomPoly]
    rw [h, abelValue_X_pow, abelMoment.eq_1]
    simp
  | succ i ih =>
    have h : (binomPoly (i + 1)).comp (X + 1) = binomPoly (i + 1) + binomPoly i := by
      refine poly_ext_nat fun b => ?_
      rw [eval_comp, eval_add, eval_X, eval_one, eval_add, ← Nat.cast_succ, eval_binomPoly,
        eval_binomPoly, eval_binomPoly, Nat.choose_succ_succ]
      push_cast
      ring
    have h0 := abelValue_comp_add (binomPoly (i + 1))
    rw [h, map_add, map_add, ih, ← Nat.cast_zero, eval_binomPoly, Nat.choose_zero_succ] at h0
    field_simp at h0 ⊢
    push_cast at h0
    linear_combination h0

/-- The moments at the odd numbers. -/
noncomputable def oddMoment (n : ℕ) : ℚ := abelValue ((C 2 * X + 1) ^ n)

theorem oddMoment_recursion (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), 2 ^ (n - l) * (n.choose l : ℚ) * oddMoment l + oddMoment n = 1 := by
  have h := abelValue_comp_add ((C 2 * X + 1) ^ n)
  have h2 : ((C (2 : ℚ) * X + 1) ^ n).comp (X + 1) =
      ∑ l ∈ Finset.range (n + 1),
        C (2 ^ (n - l) * (n.choose l : ℚ)) * (C (2 : ℚ) * X + 1) ^ l := by
    have h3 : ((C (2 : ℚ) * X + 1) ^ n).comp (X + 1) =
        ((C (2 : ℚ) * X + 1) + C (2 : ℚ)) ^ n := by
      simp only [pow_comp, add_comp, mul_comp, C_comp, X_comp, one_comp]
      ring
    rw [h3, add_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, map_natCast]
    ring
  rw [h2, map_add, map_sum] at h
  have hsmul : ∀ (c : ℚ) (p : ℚ[X]), abelValue (C c * p) = c * abelValue p := fun c p => by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  simp only [hsmul, eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_one, mul_zero, zero_add,
    one_pow] at h
  exact h

/-- The series `∑ oddMoment n · y^n / n!`, doubled, is `sech y`. -/
noncomputable def sechSeries : PowerSeries ℚ := PowerSeries.mk fun n => 2 * oddMoment n / n !

/-- The second derivative of `sech`. -/
theorem sechSeries_secondDeriv :
    PowerSeries.derivative ℚ (PowerSeries.derivative ℚ sechSeries) =
      sechSeries - 2 * sechSeries ^ 3 := by
  set e : ℚ → PowerSeries ℚ := fun a => PowerSeries.rescale a (PowerSeries.exp ℚ) with he
  have hee : ∀ a b, e a * e b = e (a + b) := fun a b => PowerSeries.exp_mul_exp_eq_exp_add ..
  have hce : ∀ a n, PowerSeries.coeff n (e a) = a ^ n / n ! := fun a n => by
    simp [he, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
  have hd : ∀ a, PowerSeries.derivative ℚ (e a) = PowerSeries.C a * e a := fun a => by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, hce, hce, Nat.factorial_succ,
      pow_succ]
    push_cast
    field_simp
  have hE : sechSeries * (e 2 + 1) = 2 * e 1 := by
    ext n
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i sechSeries * PowerSeries.coeff j (e 2)),
      show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, hce, one_pow]
    simp only [sechSeries, PowerSeries.coeff_mk, hce]
    have h := oddMoment_recursion n
    have hn : (n ! : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [eq_comm, ← mul_right_inj' hn, mul_add, Finset.mul_sum]
    field_simp
    rw [Finset.sum_congr rfl (g := fun l =>
      2 * (2 ^ (n - l) * (n.choose l : ℚ) * oddMoment l)) fun l hl => ?_, ← Finset.mul_sum]
    · linear_combination (-2 : ℚ) * h
    · rw [Nat.cast_choose ℚ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      field_simp
  set c : PowerSeries ℚ := e 1 + e (-1) with hc
  have hone : e 0 = 1 := by simp [he]
  have hHc : sechSeries * c = 2 := by
    have h := congrArg (· * e (-1)) hE
    simp only [mul_assoc, add_mul, one_mul, hee] at h
    norm_num [hone] at h
    rw [hc, h]
  have hdc : PowerSeries.derivative ℚ c = e 1 - e (-1) := by
    rw [hc, map_add, hd, hd, map_one, map_neg, map_one]
    ring
  have hddc : PowerSeries.derivative ℚ (e 1 - e (-1)) = c := by
    rw [hc, map_sub, hd, hd, map_one, map_neg, map_one]
    ring
  have hsq : c ^ 2 - (e 1 - e (-1)) ^ 2 = 4 := by
    have h := hee 1 (-1)
    rw [add_neg_cancel, hone] at h
    rw [hc]
    linear_combination 4 * h
  set H := sechSeries
  have h1 : 2 * PowerSeries.derivative ℚ H = -(H ^ 2 * (e 1 - e (-1))) := by
    have h := congrArg (PowerSeries.derivative ℚ) hHc
    rw [Derivation.leibniz, hdc, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from
      (map_ofNat PowerSeries.C 2).symm, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul] at h
    linear_combination H * h - PowerSeries.derivative ℚ H * hHc
  have h2 := congrArg (PowerSeries.derivative ℚ) h1
  rw [map_neg, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hddc,
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.derivative_C, map_ofNat] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one] at h2
  have h2' : 2 * (2 : PowerSeries ℚ) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H) =
      2 * (2 * H - 4 * H ^ 3) := by
    linear_combination (2 : PowerSeries ℚ) * h2 - (2 * H * (e 1 - e (-1))) * h1 -
      2 * H ^ 3 * hsq + (2 * H ^ 2 * c + 2 * H) * hHc
  have h4 : (2 * 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    rw [show (2 * 2 : PowerSeries ℚ) = PowerSeries.C 4 by
      rw [map_ofNat]; norm_num] at h
    simpa using congrArg PowerSeries.constantCoeff h
  refine mul_left_cancel₀ h4 ?_
  linear_combination h2'

/-- The coefficients of `sec y`, in the complex numbers. -/
noncomputable def secCoeff (n : ℕ) : ℂ :=
  Complex.I ^ n * (PowerSeries.coeff n sechSeries : ℚ)

theorem secCoeff_recursion (n : ℕ) :
    ((n + 2 : ℕ) : ℂ) * (n + 1 : ℕ) * secCoeff (n + 2) + secCoeff n =
      2 * PowerSeries.coeff n ((PowerSeries.mk secCoeff) ^ 3) := by
  have h := congrArg (PowerSeries.coeff n) sechSeries_secondDeriv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, map_sub,
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul] at h
  have hY : PowerSeries.mk secCoeff =
      PowerSeries.rescale Complex.I (PowerSeries.map (Rat.castHom ℂ) sechSeries) := by
    ext j
    simp [secCoeff, PowerSeries.coeff_rescale]
  rw [hY, ← map_pow, ← map_pow, PowerSeries.coeff_rescale, PowerSeries.coeff_map, secCoeff,
    secCoeff, pow_add, Complex.I_sq, eq_ratCast]
  have h' : ((PowerSeries.coeff (n + 1 + 1) sechSeries : ℚ) : ℂ) * ((n + 1 : ℕ) + 1) *
      ((n : ℕ) + 1) = ((PowerSeries.coeff n sechSeries : ℚ) : ℂ) -
        2 * ((PowerSeries.coeff n (sechSeries ^ 3) : ℚ) : ℂ) := by
    exact_mod_cast congrArg (fun r : ℚ => (r : ℂ)) h
  push_cast at h' ⊢
  linear_combination (-(Complex.I ^ n)) * h'

/-- Cancelling a positive natural factor. -/
theorem le_of_natCast_mul_le {N : ℕ} (hN : 0 < N) {x y : ℂ} (h : (N : ℂ) * x ≤ (N : ℂ) * y) :
    x ≤ y := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Complex.le_def] at h ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, add_zero] at h
  exact ⟨le_of_mul_le_mul_left h.1 hN', mul_left_cancel₀ hN'.ne' h.2⟩

/-- The coefficients of `sec y` are nonnegative, those of even index at least `(1/8)^k`. -/
theorem secCoeff_bounds (n : ℕ) :
    0 ≤ secCoeff n ∧ ∀ k, n = 2 * k → (1 / 8 : ℂ) ^ k ≤ secCoeff n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hM0 : oddMoment 0 = 1 / 2 := by
      have h := oddMoment_recursion 0
      simp at h
      linarith
    have h0 : secCoeff 0 = 1 := by
      simp [secCoeff, sechSeries, hM0]
    match n with
    | 0 =>
      refine ⟨by rw [h0]; exact zero_le_one, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      rw [h0, pow_zero]
    | 1 =>
      have hM1 : oddMoment 1 = 0 := by
        have h := oddMoment_recursion 1
        simp [Finset.sum_range_succ, hM0] at h
        linarith
      refine ⟨by simp [secCoeff, sechSeries, hM1], fun k hk => by omega⟩
    | n + 2 =>
      have hpos : ∀ i ≤ n, 0 ≤ secCoeff i := fun i hi => (ih i (by omega)).1
      set Y := PowerSeries.mk secCoeff with hY
      have h2pos : ∀ i ≤ n, 0 ≤ PowerSeries.coeff i (Y ^ 2) := by
        intro i hi
        rw [sq, PowerSeries.coeff_mul]
        refine Finset.sum_nonneg fun p hp => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        simp only [hY, PowerSeries.coeff_mk]
        exact mul_nonneg (hpos _ (by omega)) (hpos _ (by omega))
      have h3ge : secCoeff n ≤ PowerSeries.coeff n (Y ^ 3) := by
        rw [pow_succ, PowerSeries.coeff_mul]
        refine le_trans ?_ (Finset.single_le_sum (f := fun p : ℕ × ℕ =>
            PowerSeries.coeff p.1 (Y ^ 2) * PowerSeries.coeff p.2 Y) (fun p hp => ?_)
          (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n) :
            ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n))
        · simp [hY, h0, sq]
        · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          refine mul_nonneg (h2pos _ (by omega)) ?_
          simp only [hY, PowerSeries.coeff_mk]
          exact hpos _ (by omega)
      have hr := secCoeff_recursion n
      rw [← hY] at hr
      have hge : PowerSeries.coeff n (Y ^ 3) ≤
          ((n + 2 : ℕ) : ℂ) * (n + 1 : ℕ) * secCoeff (n + 2) := by
        have e : ((n + 2 : ℕ) : ℂ) * (n + 1 : ℕ) * secCoeff (n + 2) =
            PowerSeries.coeff n (Y ^ 3) + (PowerSeries.coeff n (Y ^ 3) - secCoeff n) := by
          linear_combination hr
        rw [e]
        exact le_add_of_nonneg_right (sub_nonneg.2 h3ge)
      have hden : 0 < (n + 2) * (n + 1) := by positivity
      have hnn : 0 ≤ secCoeff (n + 2) := le_of_natCast_mul_le hden <| by
        rw [mul_zero, Nat.cast_mul]
        exact ((hpos n le_rfl).trans h3ge).trans hge
      refine ⟨hnn, fun k hk => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain rfl : n = 2 * k := by omega
      have hlow : ∀ i ≤ k, (1 / 8 : ℂ) ^ i ≤ secCoeff (2 * i) := fun i hi =>
        (ih (2 * i) (by omega)).2 i rfl
      have h8 : ∀ i : ℕ, (0 : ℂ) ≤ (1 / 8 : ℂ) ^ i := fun i => pow_nonneg (by
        rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num]
        exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 8)) i
      have hsub : ∀ j, (Finset.range (j + 1)).image (fun i => (2 * i, 2 * (j - i))) ⊆
          Finset.HasAntidiagonal.antidiagonal (2 * j) := by
        intro j p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        have := Finset.mem_range.1 hi
        omega
      have hinj : ∀ j, Set.InjOn (fun i => (2 * i, 2 * (j - i))) ↑(Finset.range (j + 1)) :=
        fun j a _ b _ hab => by
          have := congrArg Prod.fst hab
          simp at this
          exact this
      have h2low : ∀ j ≤ k, ((j + 1 : ℕ) : ℂ) * (1 / 8 : ℂ) ^ j ≤
          PowerSeries.coeff (2 * j) (Y ^ 2) := by
        intro j hj
        rw [sq, PowerSeries.coeff_mul]
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (hsub j) fun p hp _ => ?_)
        · rw [Finset.sum_image (hinj j)]
          refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := Finset.range (j + 1))
            (f := fun i => (1 / 8 : ℂ) ^ i * (1 / 8 : ℂ) ^ (j - i)) fun i hi => ?_)
          · rw [Finset.sum_congr rfl (g := fun _ => (1 / 8 : ℂ) ^ j) fun i hi => by
              rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · have := Finset.mem_range.1 hi
            simp only [hY, PowerSeries.coeff_mk]
            exact mul_le_mul (hlow i (by omega)) (hlow (j - i) (by omega)) (h8 _)
              (hpos _ (by omega))
        · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          simp only [hY, PowerSeries.coeff_mk]
          exact mul_nonneg (hpos _ (by omega)) (hpos _ (by omega))
      have h3low : ((((k + 1) * (k + 2) / 2 : ℕ)) : ℂ) * (1 / 8 : ℂ) ^ k ≤
          PowerSeries.coeff (2 * k) (Y ^ 3) := by
        rw [pow_succ Y 2, PowerSeries.coeff_mul]
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (hsub k) fun p hp _ => ?_)
        · rw [Finset.sum_image (hinj k)]
          refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := Finset.range (k + 1))
            (f := fun i => ((i + 1 : ℕ) : ℂ) * (1 / 8 : ℂ) ^ i * (1 / 8 : ℂ) ^ (k - i))
            fun i hi => ?_)
          · rw [Finset.sum_congr rfl (g := fun i => ((i + 1 : ℕ) : ℂ) * (1 / 8 : ℂ) ^ k)
              fun i hi => by rw [mul_assoc, ← pow_add,
                Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
              ← Finset.sum_mul, ← Nat.cast_sum]
            congr 2
            have h2 : ∀ j : ℕ, 2 * ∑ i ∈ Finset.range (j + 1), (i + 1) = (j + 1) * (j + 2) := by
              intro j
              induction j with
              | zero => rfl
              | succ j ij =>
                rw [Finset.sum_range_succ, mul_add, ij]
                ring
            rw [← h2, Nat.mul_div_cancel_left _ two_pos]
          · have := Finset.mem_range.1 hi
            refine mul_le_mul (h2low i (by omega)) ?_ (h8 _) (h2pos _ (by omega))
            simp only [hY, PowerSeries.coeff_mk]
            exact hlow (k - i) (by omega)
        · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          refine mul_nonneg (h2pos _ (by omega)) ?_
          simp only [hY, PowerSeries.coeff_mk]
          exact hpos _ (by omega)
      refine le_of_natCast_mul_le hden ?_
      rw [Nat.cast_mul]
      refine le_trans ?_ (h3low.trans hge)
      have hnat : (2 * k + 2) * (2 * k + 1) ≤ 8 * ((k + 1) * (k + 2) / 2) := by
        have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k + 1))
        simp only [show k + 1 + 1 = k + 2 from rfl] at this
        nlinarith
      rw [pow_succ, show ((2 * k + 2 : ℕ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ) *
          ((1 / 8 : ℂ) ^ k * (1 / 8 : ℂ)) =
          ((((2 * k + 2) * (2 * k + 1) : ℕ) : ℂ) * (1 / 8 : ℂ)) * (1 / 8 : ℂ) ^ k by
        push_cast; ring]
      refine mul_le_mul_of_nonneg_right ?_ (h8 k)
      have : ((((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) * (1 / 8 : ℝ)) ≤
          (((k + 1) * (k + 2) / 2 : ℕ) : ℝ) := by
        have : (((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) ≤
            ((8 * ((k + 1) * (k + 2) / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this ⊢
        linarith
      have h' := Complex.real_le_real.2 this
      push_cast at h' ⊢
      exact h'

/-- The moments of even order at the odd numbers alternate and grow like `(2 j)!`. -/
theorem le_oddMoment (j : ℕ) :
    ((2 * j) ! : ℚ) * (1 / 8) ^ j / 2 ≤ (-1) ^ j * oddMoment (2 * j) := by
  have h := (secCoeff_bounds (2 * j)).2 j rfl
  rw [secCoeff, sechSeries, PowerSeries.coeff_mk, pow_mul, Complex.I_sq] at h
  have h' : ((1 / 8 : ℝ)) ^ j ≤ (-1) ^ j * ((2 * oddMoment (2 * j) / (2 * j) ! : ℚ) : ℝ) := by
    refine Complex.real_le_real.1 ?_
    push_cast at h ⊢
    exact h
  have h'' : (1 / 8 : ℚ) ^ j ≤ (-1) ^ j * (2 * oddMoment (2 * j) / (2 * j) !) := by
    refine (Rat.cast_le (K := ℝ)).1 ?_
    push_cast at h' ⊢
    exact h'
  have hf : (0 : ℚ) < (2 * j) ! := by exact_mod_cast (2 * j).factorial_pos
  rw [mul_div_assoc', le_div_iff₀ hf] at h''
  linarith

/-- The polynomial `b ↦ (b (b + 1) / 2 - 1) ^ k / k!`. -/
noncomputable def thetaPoly (k : ℕ) : ℚ[X] :=
  C (k ! : ℚ)⁻¹ * (C (1 / 8) * ((C 2 * X + 1) ^ 2 - C 9)) ^ k

theorem eval_thetaPoly (k b : ℕ) :
    (thetaPoly k).eval (b : ℚ) = (((b + 1).choose 2 : ℚ) - 1) ^ k / k ! := by
  have h : ((b + 1).choose 2 : ℚ) = (b + 1) * b / 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  rw [thetaPoly, h]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  rw [div_eq_mul_inv _ (k ! : ℚ), mul_comm]
  congr 2
  ring

/-- **The sign and the growth of the coefficients.** -/
theorem le_abelValue_thetaPoly (k : ℕ) :
    ((2 * k) ! : ℚ) / (2 * 64 ^ k * k !) ≤ (-1) ^ k * abelValue (thetaPoly k) := by
  have h : abelValue (thetaPoly k) = (k ! : ℚ)⁻¹ * (1 / 8) ^ k *
      ∑ j ∈ Finset.range (k + 1), (-9 : ℚ) ^ (k - j) * k.choose j * oddMoment (2 * j) := by
    have hp : ((C 2 * X + 1) ^ 2 - C 9 : ℚ[X]) ^ k = ∑ j ∈ Finset.range (k + 1),
        C ((-9 : ℚ) ^ (k - j) * k.choose j) * (C 2 * X + 1) ^ (2 * j) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, map_neg, map_natCast, ← pow_mul]
      ring
    rw [thetaPoly, mul_pow, hp, ← mul_assoc, ← C_pow, ← C_mul, Finset.mul_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← C_mul, ← smul_eq_C_mul, map_smul, smul_eq_mul, oddMoment]
    ring
  rw [h]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ k * ((-9 : ℚ) ^ (k - j) * k.choose j * oddMoment (2 * j)) =
        9 ^ (k - j) * k.choose j * ((-1) ^ j * oddMoment (2 * j)) := by
    intro j hj
    obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by have := Finset.mem_range.1 hj; omega⟩
    rw [Nat.add_sub_cancel_left, pow_add, show (-9 : ℚ) = -1 * 9 by norm_num, mul_pow]
    have hl : ((-1 : ℚ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((-1 : ℚ) ^ j * 9 ^ l * ((j + l).choose j : ℚ) * oddMoment (2 * j)) * hl
  have hge : ((2 * k) ! : ℚ) * (1 / 8) ^ k / 2 ≤
      (-1 : ℚ) ^ k *
        ∑ j ∈ Finset.range (k + 1), (-9 : ℚ) ^ (k - j) * k.choose j * oddMoment (2 * j) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
    refine le_trans (le_of_le_of_eq (le_oddMoment k) (by simp)) (Finset.single_le_sum
      (f := fun j => 9 ^ (k - j) * (k.choose j : ℚ) * ((-1) ^ j * oddMoment (2 * j)))
      (fun j _ => mul_nonneg (by positivity) (le_trans (by positivity) (le_oddMoment j)))
      (Finset.self_mem_range_succ k))
  have hmul := mul_le_mul_of_nonneg_left hge
    (by positivity : (0 : ℚ) ≤ (k ! : ℚ)⁻¹ * (1 / 8) ^ k)
  refine le_trans (le_of_eq ?_) (hmul.trans (le_of_eq (by ring)))
  rw [show (64 : ℚ) = 8 * 8 by norm_num, mul_pow, one_div_pow]
  field_simp

end ConjectureProofs.GukovManolescu

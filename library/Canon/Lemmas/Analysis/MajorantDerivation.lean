/-
Cauchy estimates for the majorants of polynomials and of iterated polynomial vector fields.
-/
import Canon.Lemmas.Analysis.MajorantSeries
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Majorants of iterated polynomial vector fields

A partial derivative of a polynomial has a majorant at each smaller radius
(`MvPolynomial.majorant_pderiv_le`).  So the `n`-th iterate of a vector field with polynomial
coefficients grows at most like `K ^ n n!` (`MvPolynomial.exists_majorant_iterate_le`).
-/

noncomputable section

open Finset
open scoped Nat

namespace MvPolynomial

variable {ι : Type*}

/-- The majorant grows with the radius. -/
theorem majorant_mono {ρ σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ σ) (P : MvPolynomial ι ℂ) :
    majorant ρ P ≤ majorant σ P :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ h _) (norm_nonneg _)

/-- **Cauchy's estimate**: a partial derivative is bounded at a smaller radius. -/
theorem majorant_pderiv_le {ρ σ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ σ) (i : ι) (P : MvPolynomial ι ℂ) :
    (σ - ρ) * majorant ρ (pderiv i P) ≤ majorant σ P := by
  have key : ∀ d : ℕ, d * ρ ^ (d - 1) * (σ - ρ) + ρ ^ d ≤ σ ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : σ * (d * ρ ^ (d - 1) * (σ - ρ) + ρ ^ d) ≤ σ ^ (d + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (hρ.trans h)
      refine le_trans ?_ h1
      have h2 : 0 ≤ (σ - ρ) * (d * ρ ^ (d - 1) * (σ - ρ)) := by
        have := sub_nonneg.2 h
        positivity
      have h3 : (d : ℝ) * ρ ^ (d - 1) * ρ = d * ρ ^ d := by
        cases d with
        | zero => simp
        | succ d => simp [pow_succ, mul_assoc]
      push_cast
      linear_combination h2 - (σ - ρ) * h3
  conv_lhs => rw [as_sum P, map_sum]
  refine (mul_le_mul_of_nonneg_left (majorant_sum_le hρ _ _) (sub_nonneg.2 h)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun α _ => ?_
  rw [pderiv_monomial]
  refine (mul_le_mul_of_nonneg_left (majorant_monomial_le _ _) (sub_nonneg.2 h)).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (α i) with h0 | h0
  · rw [h0]
    have := hρ.trans h
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hle : α i ≤ α.degree := Finsupp.le_degree i α
    have hdeg : (α - Finsupp.single i 1).degree = α.degree - 1 := by
      have h1 : (α - Finsupp.single i 1) + Finsupp.single i 1 = α :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0)
      have h2 := congrArg Finsupp.degree h1
      rw [map_add, Finsupp.degree_single] at h2
      omega
    rw [hdeg]
    have h1 := key α.degree
    have h2 : (α i : ℝ) * ρ ^ (α.degree - 1) * (σ - ρ) ≤
        α.degree * ρ ^ (α.degree - 1) * (σ - ρ) := by
      have := sub_nonneg.2 h
      gcongr
    have h3 : 0 ≤ ρ ^ α.degree := by positivity
    calc (σ - ρ) * (‖coeff α P‖ * (α i : ℝ) * ρ ^ (α.degree - 1))
        = ‖coeff α P‖ * ((α i : ℝ) * ρ ^ (α.degree - 1) * (σ - ρ)) := by ring
      _ ≤ ‖coeff α P‖ * σ ^ α.degree :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- **The iterates of a vector field with polynomial coefficients grow at most like `K ^ n n!`**,
with `K` independent of the polynomial. -/
theorem exists_majorant_iterate_le [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ) (F : ι → MvPolynomial ι ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : MvPolynomial ι ℂ) (n : ℕ),
      majorant ρ ((fun Q => ∑ i, F i * pderiv i Q)^[n] P) ≤ majorant (ρ + 1) P * K ^ n * n ! := by
  set E : MvPolynomial ι ℂ → MvPolynomial ι ℂ := fun Q => ∑ i, F i * pderiv i Q
  set C : ℝ := ∑ i, majorant (ρ + 1) (F i)
  have hC : 0 ≤ C := sum_nonneg fun i _ => majorant_nonneg (by linarith) _
  have step : ∀ (σ τ : ℝ), 0 ≤ σ → σ ≤ τ → τ ≤ ρ + 1 → ∀ Q,
      (τ - σ) * majorant σ (E Q) ≤ C * majorant τ Q := by
    intro σ τ hσ hστ hτ Q
    refine (mul_le_mul_of_nonneg_left (majorant_sum_le hσ _ _) (sub_nonneg.2 hστ)).trans ?_
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (majorant_mul_le hσ _ _) (sub_nonneg.2 hστ)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (majorant_mono hσ (hστ.trans hτ) _) (majorant_pderiv_le hσ hστ i Q)
      (mul_nonneg (sub_nonneg.2 hστ) (majorant_nonneg hσ _)) (majorant_nonneg (by linarith) _)
  refine ⟨(C + 1) * Real.exp 1, by positivity, fun P n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using majorant_mono hρ (by linarith) P
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- the radii `ρ + 1 - k / n`
  have hk : ∀ k : ℕ, k ≤ n →
      majorant (ρ + 1 - k / n) (E^[k] P) ≤ ((C + 1) * n) ^ k * majorant (ρ + 1) P := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      have hkn' : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := by
        rw [div_le_one hn']
        exact_mod_cast hkn
      have hlt : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by
        gcongr
        simp
      have h1 := step (ρ + 1 - ((k + 1 : ℕ) : ℝ) / n) (ρ + 1 - k / n) (by linarith) (by linarith)
        (by have : (0 : ℝ) ≤ k / n := by positivity
            linarith) (E^[k] P)
      have e : ρ + 1 - k / n - (ρ + 1 - ((k + 1 : ℕ) : ℝ) / n) = 1 / n := by
        push_cast
        field_simp
        ring
      rw [e, one_div, inv_mul_le_iff₀ hn'] at h1
      rw [Function.iterate_succ_apply']
      refine h1.trans ?_
      have h2 := ih (by omega)
      have h3 : 0 ≤ majorant (ρ + 1 - k / n) (E^[k] P) := majorant_nonneg (by linarith) _
      calc (n : ℝ) * (C * majorant (ρ + 1 - k / n) (E^[k] P))
          ≤ n * ((C + 1) * majorant (ρ + 1 - k / n) (E^[k] P)) := by
            gcongr
            linarith
        _ = (C + 1) * n * majorant (ρ + 1 - k / n) (E^[k] P) := by ring
        _ ≤ (C + 1) * n * (((C + 1) * n) ^ k * majorant (ρ + 1) P) := by gcongr
        _ = ((C + 1) * n) ^ (k + 1) * majorant (ρ + 1) P := by ring
  have h1 := hk n le_rfl
  rw [div_self hn'.ne', add_sub_cancel_right] at h1
  refine h1.trans ?_
  have h2 : (n : ℝ) ^ n ≤ Real.exp 1 ^ n * n ! := by
    have := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
    rwa [div_le_iff₀ (by positivity), ← mul_one (n : ℝ), Real.exp_nat_mul, mul_one] at this
  have h3 : 0 ≤ majorant (ρ + 1) P := majorant_nonneg (by linarith) _
  calc ((C + 1) * n) ^ n * majorant (ρ + 1) P
      = (C + 1) ^ n * majorant (ρ + 1) P * (n : ℝ) ^ n := by rw [mul_pow]; ring
    _ ≤ (C + 1) ^ n * majorant (ρ + 1) P * (Real.exp 1 ^ n * n !) := by gcongr
    _ = majorant (ρ + 1) P * ((C + 1) * Real.exp 1) ^ n * n ! := by rw [mul_pow]; ring

end MvPolynomial

end

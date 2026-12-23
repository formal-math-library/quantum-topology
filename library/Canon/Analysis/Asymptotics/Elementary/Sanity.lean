import Canon.Analysis.Asymptotics.Elementary
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Asymptotics

namespace Filter

/-- `n - 10` is eventually positive on `ℕ` although it is negative at `0`: only large arguments
count.
Catalogue: nt-def-eventually-positive-function. -/
theorem eventuallyPos_natCast_sub_ten :
    EventuallyPos atTop (fun n : ℕ ↦ (n : ℝ) - 10) ∧ (fun n : ℕ ↦ (n : ℝ) - 10) 0 < 0 := by
  refine ⟨(eventually_gt_atTop 10).mono fun n hn ↦ ?_, by norm_num⟩
  have h : (10 : ℝ) < n := by exact_mod_cast hn
  simp only
  linarith

/-- `(-1)^n` is not eventually positive on `ℕ`, although it is positive infinitely often.
Catalogue: nt-def-eventually-positive-function. -/
theorem not_eventuallyPos_neg_one_pow : ¬ EventuallyPos atTop (fun n : ℕ ↦ (-1 : ℝ) ^ n) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h1 : (0 : ℝ) < (-1) ^ (2 * N + 1) := hN (2 * N + 1) (by omega)
  rw [Odd.neg_one_pow ⟨N, rfl⟩] at h1
  norm_num at h1

/-- The zero function is not eventually positive: positivity is strict.
Catalogue: nt-def-eventually-positive-function. -/
theorem not_eventuallyPos_zero : ¬ EventuallyPos atTop (fun _ : ℕ ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨_, hx⟩ := h.exists
  exact lt_irrefl _ hx

end Filter

namespace Asymptotics

/-- `n² = Ω(n)` on `ℕ`.
Catalogue: nt-def-big-omega-notation. -/
theorem isBigOmega_sq_self :
    IsBigOmega atTop (fun n : ℕ ↦ (n : ℝ) ^ 2) (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨1, one_pos, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- `-n` is not `Ω(n)`: the lower bound is on `f`, not on `|f|`, although `n =O[atTop] -n`.
Catalogue: nt-def-big-omega-notation. -/
theorem not_isBigOmega_neg_self :
    ¬ IsBigOmega atTop (fun n : ℕ ↦ -(n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, h1, h2⟩ := (h.and (eventually_ge_atTop 1)).exists
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h2
  nlinarith

/-- The constant `1` is not `Ω(n)`.
Catalogue: nt-def-big-omega-notation. -/
theorem not_isBigOmega_one_self :
    ¬ IsBigOmega atTop (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  rintro ⟨c, hc, h⟩
  have ht := (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_gt_atTop 1
  obtain ⟨n, h1, h2⟩ := (h.and ht).exists
  linarith

/-- The source's remark: if `g` is eventually positive and `f = Ω(g)`, then `f` is eventually
positive.
Catalogue: nt-def-big-omega-notation. -/
theorem eventuallyPos_of_isBigOmega {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : EventuallyPos l g) (h : IsBigOmega l f g) : EventuallyPos l f := by
  obtain ⟨c, hc, h⟩ := h
  exact (hg.and h).mono fun x hx ↦ lt_of_lt_of_le (mul_pos hc hx.1) hx.2

/-- `-n` is not `Θ(n)`, although Mathlib's norm-based `-n =Θ[atTop] n` holds.
Catalogue: nt-def-big-theta-notation. -/
theorem not_isBigTheta_neg_self :
    ¬ IsBigTheta atTop (fun n : ℕ ↦ -(n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) ∧
      (fun n : ℕ ↦ -(n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨?_, (isBigO_refl _ _).neg_left, (isBigO_refl _ _).neg_right⟩
  rintro ⟨c, hc, d, hd, h⟩
  obtain ⟨n, h1, h2⟩ := (h.and (eventually_ge_atTop 1)).exists
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h2
  nlinarith [h1.1]

/-- The constant `1` is not `Θ(n)`: the lower bound is part of `Θ`.
Catalogue: nt-def-big-theta-notation. -/
theorem not_isBigTheta_one_self :
    ¬ IsBigTheta atTop (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  rintro ⟨c, hc, d, hd, h⟩
  have ht := (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_gt_atTop 1
  obtain ⟨n, h1, h2⟩ := (h.and ht).exists
  linarith [h1.1]

/-- `n²` is not `Θ(n)`: the upper bound is part of `Θ`.
Catalogue: nt-def-big-theta-notation. -/
theorem not_isBigTheta_sq_self :
    ¬ IsBigTheta atTop (fun n : ℕ ↦ (n : ℝ) ^ 2) (fun n : ℕ ↦ (n : ℝ)) := by
  rintro ⟨c, hc, d, hd, h⟩
  obtain ⟨n, h1, h2⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop d)).exists
  nlinarith [h1.2]

/-- `3n + 5 = Θ(n)` on `ℕ`, with `c = 1` and `d = 8`.
Catalogue: nt-def-big-theta-notation. -/
theorem isBigTheta_three_mul_add_five :
    IsBigTheta atTop (fun n : ℕ ↦ 3 * (n : ℝ) + 5) (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨1, one_pos, 8, by norm_num, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor <;> linarith

/-- `x log₂ x = Õ(x)` (take `P = X`), although `x log₂ x` is not `O(x)`.
Catalogue: nt-not-soft-o-notation. -/
theorem isSoftO_mul_logb_self : IsSoftO atTop (fun x : ℝ ↦ x * Real.logb 2 x) id := by
  refine ⟨Polynomial.X, ?_⟩
  simp only [id, Polynomial.eval_X]
  exact isBigO_refl _ _

/-- `x ln³ x = Õ(x)` with the natural logarithm (take `P = (ln 2)³ X³`): the base of the
logarithm does not matter.
Catalogue: nt-not-soft-o-notation. -/
theorem isSoftO_mul_log_pow_three_self :
    IsSoftO atTop (fun x : ℝ ↦ x * Real.log x ^ 3) id := by
  refine ⟨Polynomial.C (Real.log 2 ^ 3) * Polynomial.X ^ 3, ?_⟩
  have h2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  refine (isBigO_refl (fun x : ℝ ↦ x * Real.log x ^ 3) atTop).congr_right fun x ↦ ?_
  simp only [id, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Real.logb]
  field_simp

/-- `x²` is not `Õ(x)`: the polynomial factor is in `log x`, not in `x`.
Catalogue: nt-not-soft-o-notation. -/
theorem not_isSoftO_sq_self : ¬ IsSoftO atTop (fun x : ℝ ↦ x ^ 2) id := by
  rintro ⟨P, hP⟩
  set N := P.natDegree
  have h1 : (fun y : ℝ ↦ P.eval y) =O[atTop] (fun y : ℝ ↦ y ^ N) := by
    have := Polynomial.isBigO_atTop_of_degree_le P (Polynomial.X ^ N)
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_le_natDegree)
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using this
  have h2 : (fun x : ℝ ↦ P.eval (Real.logb 2 x)) =O[atTop] (fun x : ℝ ↦ Real.logb 2 x ^ N) :=
    h1.comp_tendsto (Real.tendsto_logb_atTop (by norm_num))
  have h3 : (fun x : ℝ ↦ Real.logb 2 x ^ N) =o[atTop] (fun x : ℝ ↦ x) :=
    (Real.isLittleO_pow_log_id_atTop.const_mul_left ((Real.log 2)⁻¹ ^ N)).congr_left
      fun x ↦ by rw [Real.logb, div_eq_inv_mul, mul_pow, mul_comm]
  have h4 : (fun x : ℝ ↦ x * P.eval (Real.logb 2 x)) =o[atTop] (fun x : ℝ ↦ x * x) :=
    (isBigO_refl (fun x : ℝ ↦ x) atTop).mul_isLittleO (h2.trans_isLittleO h3)
  have h5 : (fun x : ℝ ↦ x ^ 2) =o[atTop] (fun x : ℝ ↦ x ^ 2) :=
    ((hP.trans_isLittleO h4).congr_right fun x ↦ by ring)
  refine isLittleO_irrefl ?_ h5
  exact ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ pow_ne_zero 2 hx.ne').frequently

end Asymptotics

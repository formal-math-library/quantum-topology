/-
The polar part of a meromorphic function as a polynomial.
-/
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polar parts

A meromorphic function at `0` is a polynomial in `1 / w` up to a function that tends to `0`.

## Main results

* `exists_polynomial`, `eq_zero_of_tendsto`: there is one such polynomial.
* `meromorphicOrderAt_eval_inv`: its degree is the order of the pole.
-/

open Filter Polynomial
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.PoleBasis

/-- A polynomial in `1 / w` is meromorphic. -/
theorem meromorphicAt_eval_inv (p : ℂ[X]) : MeromorphicAt (fun w => p.eval w⁻¹) 0 := by
  simp only [eval_eq_sum_range]
  exact MeromorphicAt.fun_sum fun i _ =>
    (MeromorphicAt.const _ _).mul ((MeromorphicAt.id _).inv.pow i)

/-- A polynomial in `1 / w` has a pole of its degree. -/
theorem meromorphicOrderAt_eval_inv {p : ℂ[X]} (hp : p ≠ 0) :
    meromorphicOrderAt (fun w => p.eval w⁻¹) 0 = ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  refine (meromorphicOrderAt_eq_int_iff (meromorphicAt_eval_inv p)).2
    ⟨(p.reverse.eval ·), AnalyticOnNhd.eval_polynomial p.reverse 0 trivial, ?_, ?_⟩
  · change p.reverse.eval 0 ≠ 0
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hp
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw
    let _ := invertibleOfNonzero (inv_ne_zero hw0)
    have h := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ p
    rw [invOf_eq_inv, inv_inv] at h
    rw [sub_zero, zpow_neg, zpow_natCast, ← inv_pow, smul_eq_mul, mul_comm]
    exact h.symm

/-- A polynomial in `1 / w` that tends to `0` is zero. -/
theorem eq_zero_of_tendsto {p : ℂ[X]} (h : Tendsto (fun w => p.eval w⁻¹) (𝓝[≠] 0) (𝓝 0)) :
    p = 0 := by
  by_cases hp : 0 < p.degree
  · have h1 : Tendsto (fun w : ℂ => ‖w⁻¹‖) (𝓝[≠] 0) atTop :=
      tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero
    exact absurd h.norm (not_tendsto_nhds_of_tendsto_atTop (p.tendsto_norm_atTop hp h1) _)
  · rw [eq_C_of_degree_le_zero (not_lt.1 hp)] at h ⊢
    simp only [eval_C] at h
    rw [tendsto_nhds_unique tendsto_const_nhds h, C_0]

/-- A meromorphic function is a polynomial in `1 / w` up to a function that tends to `0`. -/
theorem exists_polynomial {F : ℂ → ℂ} (hF : MeromorphicAt F 0) :
    ∃ p : ℂ[X], Tendsto (fun w => F w - p.eval w⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F 0 := by
    cases h : meromorphicOrderAt F 0 with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨m.natAbs, WithTop.coe_le_coe.2 (by omega)⟩
  induction n generalizing F with
  | zero =>
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hF (by simpa using hn)
    exact ⟨C c, by simpa using hc.sub_const c⟩
  | succ n ih =>
    have h1 : MeromorphicAt (fun w => w * F w) 0 := (MeromorphicAt.id 0).mul hF
    obtain ⟨p, hp⟩ := ih h1 (by
      have h2 : meromorphicOrderAt (fun w => w * F w) 0 = 1 + meromorphicOrderAt F 0 :=
        (meromorphicOrderAt_mul (MeromorphicAt.id 0) hF).trans
          (congrArg (· + _) meromorphicOrderAt_id)
      rw [h2]
      refine le_trans ?_ (add_le_add_right hn 1)
      norm_cast
      omega)
    have h3 : MeromorphicAt (fun w => (w * F w - p.eval w⁻¹) * w⁻¹) 0 :=
      (h1.sub (meromorphicAt_eval_inv p)).mul (MeromorphicAt.id 0).inv
    have h4 : 0 ≤ meromorphicOrderAt (fun w => (w * F w - p.eval w⁻¹) * w⁻¹) 0 := by
      have h5 : 0 < meromorphicOrderAt (fun w => w * F w - p.eval w⁻¹) 0 :=
        (tendsto_zero_iff_meromorphicOrderAt_pos (h1.sub (meromorphicAt_eval_inv p))).1 hp
      have h6 : meromorphicOrderAt (fun w : ℂ => w⁻¹) 0 = -1 :=
        meromorphicOrderAt_inv.trans (congrArg Neg.neg meromorphicOrderAt_id)
      have h7 := meromorphicOrderAt_mul (h1.sub (meromorphicAt_eval_inv p)) (MeromorphicAt.id 0).inv
      refine (h7.trans (congrArg (_ + ·) h6)).symm ▸ ?_
      change 0 ≤ meromorphicOrderAt (fun w => w * F w - p.eval w⁻¹) 0 + -1
      cases h : meromorphicOrderAt (fun w => w * F w - p.eval w⁻¹) 0 with
      | top => exact le_top
      | coe m =>
        rw [h] at h5
        have h8 : 0 < m := by exact_mod_cast h5
        exact (WithTop.coe_le_coe.2 (by omega : 0 ≤ m + -1) :
          ((0 : ℤ) : WithTop ℤ) ≤ ((m + -1 : ℤ) : WithTop ℤ))
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg h3 h4
    refine ⟨X * p + C c, (by simpa using hc.sub_const c : Tendsto _ _ (𝓝 (0 : ℂ))).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw
    simp only [eval_add, eval_mul, eval_X, eval_C]
    field_simp
    ring

end ComplementaryLemmas.PoleBasis

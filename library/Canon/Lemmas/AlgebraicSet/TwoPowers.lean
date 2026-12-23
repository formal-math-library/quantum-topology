/-
A countable subset of the complex plane that every algebraic curve meets in finitely many points.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial

/-!
# The points `(2 ^ n, n)` of the complex plane

A nonzero polynomial in two variables vanishes at only finitely many of the points `(2 ^ n, n)`,
because the powers of two grow faster than the values of a polynomial in `n`.  So these points are
dense in the plane for the Zariski topology, while the closed subsets of the set of these points
are the finite ones and the whole set.

* `FurtherNotions.finite_setOf_eval_two_pow_eq_zero`: the polynomial has finitely many zeros there.
-/

open Filter Topology Polynomial

namespace FurtherNotions

/-- The values of a complex polynomial at the natural numbers grow slower than the powers of a
number greater than one. -/
theorem tendsto_eval_natCast_div_pow (p : ℂ[X]) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => p.eval (n : ℂ) / (r : ℂ) ^ n) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_div] using hp.add hq
  | monomial m a =>
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_const_div_const_pow_of_one_lt m hr)
    simpa [Function.comp_def, mul_div_assoc] using h.const_mul a

/-- The values of a nonzero complex polynomial at large natural numbers stay away from zero. -/
theorem exists_forall_le_norm_eval_natCast {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ ‖p.eval (n : ℂ)‖ := by
  rcases le_or_gt p.degree 0 with h | h
  · rw [eq_C_of_degree_le_zero h] at hp ⊢
    exact ⟨‖p.coeff 0‖, norm_pos_iff.2 (by simpa using hp), by simp⟩
  · exact ⟨1, one_pos, (p.tendsto_norm_atTop h (by
      simpa using tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1⟩

/-- A nonzero polynomial in two variables vanishes at only finitely many of the points `(2 ^ n, n)`
of the complex plane. -/
theorem finite_setOf_eval_two_pow_eq_zero {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    {n : ℕ | MvPolynomial.eval ![(2 : ℂ) ^ n, (n : ℂ)] p = 0}.Finite := by
  set q := MvPolynomial.finSuccEquiv ℂ 1 p
  have hq : q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ 1).injective).2 hp
  let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] ℂ[X] := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  have he (c : MvPolynomial (Fin 1) ℂ) (z : ℂ) : MvPolynomial.eval ![z] c = (e c).eval z :=
    (MvPolynomial.eval₂_uniqueAlgEquiv (φ := RingHom.id ℂ) (a := ![z])).symm
  obtain ⟨c, hc, hlead⟩ := exists_forall_le_norm_eval_natCast
    ((map_ne_zero_iff e e.injective).2 (leadingCoeff_ne_zero.2 hq))
  have hrest : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range q.natDegree,
      (e (q.coeff j)).eval (n : ℂ) / ((2 ^ (q.natDegree - j) : ℝ) : ℂ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range q.natDegree) fun j hj =>
      tendsto_eval_natCast_div_pow (e (q.coeff j))
        (one_lt_pow₀ one_lt_two (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hj)))
  have h : ∀ᶠ n : ℕ in atTop, MvPolynomial.eval ![(2 : ℂ) ^ n, (n : ℂ)] p ≠ 0 := by
    filter_upwards [hlead, hrest.norm.eventually_lt_const (by simpa using hc)] with n h1 h2 h3
    refine h2.not_ge (h1.trans_eq ?_)
    rw [← norm_neg]
    congr 1
    rw [show ![(2 : ℂ) ^ n, (n : ℂ)] = Fin.cons (2 ^ n) ![(n : ℂ)] from rfl,
      MvPolynomial.eval_eq_eval_mv_eval', eval_map, eval₂_eq_sum_range, Finset.sum_range_succ,
      add_comm, ← eq_neg_iff_add_eq_zero] at h3
    have h2n : ((2 : ℂ) ^ n) ^ q.natDegree ≠ 0 := by simp
    rw [← mul_left_inj' h2n, Finset.sum_mul, neg_mul, ← he]
    refine (neg_eq_iff_eq_neg.2 h3).trans (Finset.sum_congr rfl fun j hj => ?_)
    rw [← he, div_mul_eq_mul_div, eq_div_iff (by simp), mul_assoc]
    congr 1
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    rw [mul_comm n, ← add_mul, Nat.add_sub_cancel' (Finset.mem_range.1 hj).le, mul_comm]
  rw [← Nat.cofinite_eq_atTop] at h
  simpa [Filter.eventually_cofinite] using h

end FurtherNotions

/-
Linear differential equations with periodic coefficients: the solution after one period.
-/
import Canon.Lemmas.Analysis.BoundedLinearEquation

/-!
# The equation `h' = h a` with periodic coefficients

In a finite-dimensional normed algebra let `U` be the solution of `h' = h * a t` with `U 0 = 1`, for
continuous coefficients of period one.  A change of the parameter that advances by one in a period
changes `U 1` to a conjugate.

## Main results

* `BoundedLinearEquation.existsUnique_solution_of_periodic`
* `BoundedLinearEquation.exists_solution_comp`
-/

open Set

namespace BoundedLinearEquation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {a : ℝ → A}

/-- The equation `h' = h * a t` with continuous coefficients of period one has exactly one solution
on the whole line with a given initial value. -/
theorem existsUnique_solution_of_periodic (hc : Continuous a) (hp : Function.Periodic a 1)
    (h₀ : A) : ∃! h : ℝ → A, h 0 = h₀ ∧ ∀ t, HasDerivAt h (h t * a t) t := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous one_ne_zero hc).exists_norm_le
  exact existsUnique_solution (M := C.toNNReal) hc
    (fun t => (hC _ (mem_range_self t)).trans (Real.le_coe_toNNReal C)) h₀

/-- Let `U` solve `h' = h * a t` with `U 0 = 1`, for coefficients of period one, and let `φ` be a
change of the parameter with `φ 1 = φ 0 + 1`.  The equation with the coefficients `φ' t • a (φ t)`
has a solution `W` with `W 0 = 1` such that `W 1` is conjugate to `U 1`. -/
theorem exists_solution_comp (hc : Continuous a) (hp : Function.Periodic a 1) {U : ℝ → A}
    (h0 : U 0 = 1) (hU : ∀ t, HasDerivAt U (U t * a t) t) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (h1 : φ 1 = φ 0 + 1) :
    ∃ (W : ℝ → A) (g h : A), W 0 = 1 ∧ (∀ t, HasDerivAt W (W t * (φ' t • a (φ t))) t) ∧
      g * h = 1 ∧ W 1 = h * U 1 * g := by
  set s := φ 0
  have shift : ∀ {V b : ℝ → A} (c : ℝ), (∀ t, HasDerivAt V (V t * b t) t) →
      ∀ t, HasDerivAt (fun t => V (t + c)) (V (t + c) * b (t + c)) t := fun c hV t =>
    (hV (t + c)).comp_add_const t c
  have hcs : Continuous fun t => a (t + s) := hc.comp (continuous_id.add continuous_const)
  have hps : Function.Periodic (fun t => a (t + s)) 1 := fun t => by
    simpa only [add_right_comm] using hp (t + s)
  obtain ⟨Y, ⟨hY0, hY⟩, -⟩ := existsUnique_solution_of_periodic hcs hps 1
  have e1 : ∀ t, U (t + s) = U s * Y t := fun t => congrFun
    ((existsUnique_solution_of_periodic hcs hps (U s)).unique
      (y₁ := fun t => U (t + s)) (y₂ := fun t => U s * Y t)
      ⟨by simp, shift s hU⟩ ⟨by rw [hY0, mul_one], fun t => by
        simpa only [mul_assoc] using (hY t).const_mul (U s)⟩) t
  have e2 : ∀ t, Y (t - s) = Y (-s) * U t := fun t => congrFun
    ((existsUnique_solution_of_periodic hc hp (Y (-s))).unique
      (y₁ := fun t => Y (t - s)) (y₂ := fun t => Y (-s) * U t)
      ⟨by simp, fun t => by simpa [sub_eq_add_neg] using shift (-s) hY t⟩
      ⟨by rw [h0, mul_one], fun t => by
        simpa only [mul_assoc] using (hU t).const_mul (Y (-s))⟩) t
  have e3 : ∀ t, U (t + 1) = U 1 * U t := fun t => congrFun
    ((existsUnique_solution_of_periodic hc hp (U 1)).unique
      (y₁ := fun t => U (t + 1)) (y₂ := fun t => U 1 * U t)
      ⟨by simp, fun t => by simpa only [hp t] using shift 1 hU t⟩
      ⟨by rw [h0, mul_one], fun t => by
        simpa only [mul_assoc] using (hU t).const_mul (U 1)⟩) t
  have hgh : U s * Y (-s) = 1 := by rw [← e1, neg_add_cancel, h0]
  have hhg : Y (-s) * U s = 1 := by rw [← e2, sub_self, hY0]
  refine ⟨fun t => Y (φ t - s), U s, Y (-s), by simp [s, hY0], fun t => ?_, hgh, ?_⟩
  · have h := (hY (φ t - s)).scomp t ((hφ t).sub_const s)
    rw [sub_add_cancel] at h
    exact h.congr_deriv (by rw [mul_smul_comm])
  · show Y (φ 1 - s) = _
    rw [h1, add_sub_cancel_left, mul_assoc, ← e3, add_comm, e1, ← mul_assoc, hhg, one_mul]

end BoundedLinearEquation

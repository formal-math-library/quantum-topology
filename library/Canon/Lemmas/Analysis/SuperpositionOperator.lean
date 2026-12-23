/-
Superposition operators on bounded functions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Superposition operators on bounded functions

Let `F x` be smooth functions of one real variable, all of whose derivatives are bounded on bounded
sets, with constants that do not depend on `x`.  Then `y ↦ (x ↦ F x (y x))` is a smooth map on the
Banach space of bounded functions.  Its derivative is the multiplication by the derivative of `F`.

## Main results

* `SuperpositionOperator.exists_contDiff`: the superposition operators.
-/

open Asymptotics Filter Metric Topology
open scoped ContDiff ENNReal

noncomputable section

namespace SuperpositionOperator

/-- **Superposition operators** are smooth maps on the space of bounded functions. -/
theorem exists_contDiff {X : Type*} {F : ℕ → X → ℝ → ℝ}
    (hF : ∀ k x t, HasDerivAt (F k x) (F (k + 1) x t) t)
    (hb : ∀ k R, ∃ C, ∀ x t, |t| ≤ R → |F k x t| ≤ C) :
    ∃ N : ℕ → lp (fun _ : X => ℝ) ∞ → lp (fun _ : X => ℝ) ∞,
      (∀ k y x, N k y x = F k x (y x)) ∧ (∀ k, ContDiff ℝ ∞ (N k)) ∧
        ∀ k y, HasFDerivAt (N k) (ContinuousLinearMap.mul ℝ _ (N (k + 1) y)) y := by
  choose C hC using hb
  have hy (y : lp (fun _ : X => ℝ) ∞) (x : X) : |y x| ≤ ‖y‖ := lp.norm_apply_le_norm (by simp) y x
  let N (k : ℕ) (y : lp (fun _ : X => ℝ) ∞) : lp (fun _ : X => ℝ) ∞ :=
    ⟨fun x => F k x (y x), memℓp_infty ⟨C k ‖y‖, by
      rintro _ ⟨x, rfl⟩
      exact hC k _ x _ (hy y x)⟩⟩
  have hd (k : ℕ) (y : lp (fun _ : X => ℝ) ∞) :
      HasFDerivAt (N k) (ContinuousLinearMap.mul ℝ _ (N (k + 1) y)) y := by
    set D := |C (k + 2) (‖y‖ + 1)|
    have h1 (x : X) (t s : ℝ) (ht : |t| ≤ ‖y‖) (hs : |s| ≤ 1) :
        |F k x (t + s) - F k x t - F (k + 1) x t * s| ≤ D * s ^ 2 := by
      have h2 : t + s ∈ closedBall t |s| := by simp [dist_eq_norm]
      have h3 : t ∈ closedBall t |s| := by simp
      have h4 (u : ℝ) (hu : u ∈ closedBall t |s|) : |F (k + 1) x u - F (k + 1) x t| ≤ D * |s| := by
        refine ((convex_closedBall t |s|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := D)
          (fun v _ => (hF (k + 1) x v).hasDerivWithinAt) (fun v hv =>
            (hC (k + 2) (‖y‖ + 1) x v ?_).trans (le_abs_self _)) h3 hu).trans ?_
        · have h5 := mem_closedBall_iff_norm.1 hv
          have h6 := abs_add_le (v - t) t
          rw [sub_add_cancel] at h6
          rw [Real.norm_eq_abs] at h5
          linarith
        · gcongr
          exact mem_closedBall_iff_norm.1 hu
      have h5 := (convex_closedBall t |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => F k x u - F (k + 1) x t * u)
        (fun v _ => ((hF k x v).sub ((hasDerivAt_id v).const_mul (F (k + 1) x t))).hasDerivWithinAt)
        (fun v hv => by simpa using h4 v hv) h3 h2
      rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h5
      refine le_trans (le_of_eq ?_) h5
      congr 1
      ring
    refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (IsBigO.trans_isLittleO (.of_bound D ?_)
      (isLittleO_norm_pow_id one_lt_two))
    filter_upwards [closedBall_mem_nhds (0 : lp (fun _ : X => ℝ) ∞) one_pos] with h hh
    rw [mem_closedBall_zero_iff] at hh
    refine lp.norm_le_of_forall_le (by positivity) fun x => ?_
    refine (h1 x (y x) (h x) (hy y x) ((hy h x).trans hh)).trans ?_
    rw [norm_pow, norm_norm, ← sq_abs (h x)]
    gcongr
    exact hy h x
  have hs (n : ℕ) : ∀ k, ContDiff ℝ n (N k) := by
    induction n with
    | zero => exact fun k => contDiff_zero.2 (continuous_iff_continuousAt.2 fun y =>
        (hd k y).continuousAt)
    | succ n ih =>
      intro k
      rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
      exact ⟨fun y => ContinuousLinearMap.mul ℝ _ (N (k + 1) y),
        (ContinuousLinearMap.mul ℝ (lp (fun _ : X => ℝ) ∞)).contDiff.comp (ih (k + 1)), hd k⟩
  exact ⟨N, fun k y x => rfl, fun k => contDiff_infty.2 fun n => hs n k, hd⟩

end SuperpositionOperator

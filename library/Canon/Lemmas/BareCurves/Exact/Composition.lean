/-
Composition with a smooth function is smooth on continuous functions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Composition with a smooth function

## Main result

* `BareCurves.Sheets.contDiff_comp`: composition with a smooth function is a smooth map of the space
  of continuous functions on a compact space.
-/

open Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable (S : Type*) [TopologicalSpace S] [CompactSpace S]

/-- Multiplication of continuous functions. -/
private def multiplication : C(S, ℝ) →L[ℝ] C(S, ℝ) →L[ℝ] C(S, ℝ) :=
  LinearMap.mkContinuous₂ (LinearMap.mul ℝ C(S, ℝ)) 1 fun f g => by
    rw [one_mul]
    exact norm_mul_le f g

variable {S}

/-- The derivative of the composition with a smooth function. -/
private theorem hasFDerivAt_comp {β β' : C(ℝ, ℝ)} (h : ContDiff ℝ ∞ β)
    (h' : ∀ x, deriv β x = β' x) (f : C(S, ℝ)) :
    HasFDerivAt (fun f : C(S, ℝ) => β.comp f) (multiplication S (β'.comp f)) f := by
  have h1 := contDiff_infty_iff_deriv.1 h
  have h2 := contDiff_infty_iff_deriv.1 h1.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) (‖f‖ + 1)).exists_bound_of_continuousOn
    h2.2.continuous.continuousOn
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun g : C(S, ℝ) => ‖g‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound |C| ?_
    filter_upwards [closedBall_mem_nhds (0 : C(S, ℝ)) one_pos] with g hg
    rw [mem_closedBall_zero_iff] at hg
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro p
    have h3 (x : ℝ) (hx : |x| ≤ |g p|) : f p + x ∈ closedBall (0 : ℝ) (‖f‖ + 1) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_add_le _ _).trans (add_le_add (f.norm_coe_le_norm p)
        (hx.trans ((g.norm_coe_le_norm p).trans hg)))
    have h4 (x : ℝ) (hx : |x| ≤ |g p|) : |deriv β (f p + x) - deriv β (f p)| ≤ |C| * |g p| := by
      refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
        (fun y _ => h2.1 y) (fun y hy => (hC y hy).trans (le_abs_self C))
          (by simpa using h3 0 (by simp)) (h3 x hx)).trans ?_
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg C)
    have h5 := (convex_closedBall (0 : ℝ) |g p|).norm_image_sub_le_of_norm_deriv_le
      (f := fun x => β (f p + x) - deriv β (f p) * x) (C := |C| * |g p|) (x := 0) (y := g p)
      (fun x _ => by
        have := h1.1
        fun_prop) (fun x hx => ?_) (by simp) (by simp)
    · simp only [sub_zero, add_zero, mul_zero, Real.norm_eq_abs] at h5
      rw [norm_pow, norm_norm, pow_two]
      refine ((congrArg norm ?_).trans_le h5).trans ?_
      · show β (f p + g p) - β (f p) - β' (f p) * g p = _
        rw [h']
        ring
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (abs_nonneg _)
          (g.norm_coe_le_norm p)) (abs_nonneg C)
    · have h6 : HasDerivAt (fun x => β (f p + x) - deriv β (f p) * x)
          (deriv β (f p + x) - deriv β (f p)) x := by
        have h7 := (h1.1 (f p + x)).hasDerivAt.comp_const_add (f p) x
        have h8 := h7.sub ((hasDerivAt_id x).const_mul (deriv β (f p)))
        rw [mul_one] at h8
        exact h8
      rw [h6.deriv]
      exact h4 x (by simpa using hx)
  · exact Asymptotics.isLittleO_norm_pow_id one_lt_two

/-- **Composition with a smooth function** is a smooth map of the space of continuous functions. -/
theorem contDiff_comp {β : C(ℝ, ℝ)} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun f : C(S, ℝ) => β.comp f := by
  rw [contDiff_infty]
  intro n
  induction n generalizing β with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact ContinuousMap.continuous_postcomp β
  | succ n ih =>
    have h1 : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.1 hβ).2
    let β' : C(ℝ, ℝ) := ⟨deriv β, h1.continuous⟩
    have h2 (f : C(S, ℝ)) := hasFDerivAt_comp (β' := β') hβ (fun _ => rfl) f
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun f => (h2 f).differentiableAt, by simp, ?_⟩
    rw [show (fderiv ℝ fun f : C(S, ℝ) => β.comp f) = fun f => multiplication S (β'.comp f) from
      funext fun f => (h2 f).fderiv]
    exact (ContinuousLinearMap.contDiff (E := C(S, ℝ)) (F := C(S, ℝ) →L[ℝ] C(S, ℝ))
      (multiplication S)).comp (ih (β := β') h1)

end BareCurves.Sheets

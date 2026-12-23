import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The direction of a complex number

The direction of a nonzero complex number as a point of the circle, and cones of bounded functions
of it.
-/

open scoped Topology
open Set Filter Function Metric

noncomputable section

namespace FloerAnalysis.Surgery

/-- The direction of a complex number, read as a point of the circle. -/
theorem coe_exp_arg_eq {v : ℂ} (hv : v ≠ 0) :
    (Circle.exp (Complex.arg v) : ℂ) = v / ‖v‖ := by
  have h : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  rw [Circle.coe_exp, eq_div_iff h, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I v

/-- The direction is continuous off zero. -/
theorem continuousAt_exp_arg {v : ℂ} (hv : v ≠ 0) :
    ContinuousAt (fun x : ℂ => Circle.exp (Complex.arg x)) v := by
  have hc : Topology.IsInducing (fun z : Circle => (z : ℂ)) := ⟨rfl⟩
  rw [hc.continuousAt_iff]
  have h : ContinuousAt (fun x : ℂ => x / ‖x‖) v :=
    continuousAt_id.div (by fun_prop) (by exact_mod_cast norm_ne_zero_iff.2 hv)
  refine h.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hv] with x hx
  exact (coe_exp_arg_eq hx).symm

/-- The cone of a bounded function of the direction is continuous. -/
theorem continuous_norm_mul_comp_exp_arg {f : Circle → ℝ} (hf : Continuous f) :
    Continuous fun v : ℂ => ‖v‖ * f (Circle.exp (Complex.arg v)) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
    show Tendsto _ _ _
    simp only [norm_zero, zero_mul]
    refine squeeze_zero_norm (fun x => ?_)
      ((continuous_norm.mul (continuous_const (y := C))).tendsto' (0 : ℂ) 0 (by simp))
    rw [norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨_, rfl⟩) (norm_nonneg _)
  · exact continuous_norm.continuousAt.mul (hf.continuousAt.comp (continuousAt_exp_arg hv))

end FloerAnalysis.Surgery

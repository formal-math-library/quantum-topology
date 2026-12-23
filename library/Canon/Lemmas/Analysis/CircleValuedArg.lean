/-
The argument of a smooth complex function as a circle-valued map.
-/
import Canon.Lemmas.Analysis.CircleValued
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The argument as a smooth circle-valued map

The argument of a smooth complex function, read modulo `2π`, has smooth local real lifts off
the zeros of the function.

## Main results

* `AddCircle.hasSmoothLiftsOn_arg`: the argument is smooth off the zeros.
-/

open scoped ContDiff
open Filter

namespace AddCircle

/-- The argument of a smooth complex function, modulo `2π`, is smooth off its zeros. -/
theorem hasSmoothLiftsOn_arg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℂ}
    {s : Set E} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    HasSmoothLiftsOn (fun x => (u x).arg : E → AddCircle (2 * Real.pi))
      (s ∩ {x | u x ≠ 0}) := by
  rintro x ⟨hxs, hx0 : u x ≠ 0⟩
  obtain ⟨U, hUsub, hU, hxU⟩ : ∃ U ⊆ s ∩ {y | u y / u x ∈ Complex.slitPlane}, IsOpen U ∧ x ∈ U := by
    refine ⟨_, subset_rfl, ?_, hxs, by simp [hx0]⟩
    exact (hu.continuousOn.div_const _).isOpen_inter_preimage hs Complex.isOpen_slitPlane
  refine ⟨U, hU, hxU, fun y => (u x).arg + (Complex.log (u y / u x)).im, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine (ContDiffAt.add contDiffAt_const ?_).contDiffWithinAt
    exact Complex.imCLM.contDiff.contDiffAt.comp y (ContDiffAt.comp (g := Complex.log)
      (f := fun z => u z / u x) y ((Complex.contDiffAt_log (hUsub hy).2).restrict_scalars ℝ)
      ((hu.contDiffAt (hs.mem_nhds (hUsub hy).1)).div_const _))
  · have hy0 : u y ≠ 0 := fun h => Complex.slitPlane_ne_zero (hUsub hy).2 (by simp [h])
    have h := Complex.arg_mul_coe_angle hx0 (div_ne_zero hy0 hx0)
    rw [mul_div_cancel₀ _ hx0] at h
    simp only [Complex.log_im]
    exact (Real.Angle.coe_add _ _).trans h.symm

end AddCircle

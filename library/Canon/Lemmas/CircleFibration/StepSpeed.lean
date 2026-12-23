/-
The speed of a map to the circle after the smoothed step.
-/
import Canon.Lemmas.CircleFibration.PeriodicLift
import Canon.Lemmas.CircleFibration.StepMap

/-!
# The speed after the smoothed step

Composed with the smoothed step, a map to the circle turns at its own speed times the slope of the
step at its turn.  The slope is positive in the window about one, and outside the window it is zero
and the step has the constant value minus one.

## Main results

* `Topology.Grid.deriv_step_eq_zero`
* `Circle.angularSpeed_stepMap_comp`, `Circle.window_or_stepMap_eq`
-/

open scoped Real ContDiff Manifold
open Set Filter

namespace Topology.Grid

variable {w : ℝ}

/-- The slope of the step between two windows, their ends included, is zero. -/
theorem deriv_step_eq_zero (hw : 0 < w) (hw' : w < 1 / 2) {t : ℝ} {k : ℤ}
    (ht : t ∈ Icc ((k : ℝ) + w) (k + 1 - w)) : deriv (step w) t = 0 :=
  (uniqueDiffOn_Icc (by linarith) t ht).eq_deriv _
    (((contDiff_step hw hw').differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    ((hasDerivWithinAt_const t _ ((k : ℝ) + 1 / 2)).congr (fun _ hs => step_eq_add_half hw hw' hs)
      (step_eq_add_half hw hw' ht))

end Topology.Grid

namespace Circle

open Topology.Grid (step contDiff_step step_add_intCast)

variable {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2)

/-- A point of the circle is in the window about one, where the slope of the step is positive, or
the step takes it to minus one and has slope zero there. -/
theorem window_or_stepMap_eq (z : Circle) :
    (|Complex.arg z / (2 * π)| < w ∧ 0 < deriv (step w) (Complex.arg z / (2 * π))) ∨
      (deriv (step w) (Complex.arg z / (2 * π)) = 0 ∧ stepMap hw hw' z = Circle.exp π) := by
  set t := Complex.arg z / (2 * π) with ht
  have hz : z = Circle.exp (2 * π * t) := by
    rw [ht, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  by_cases h : |t| < w
  · obtain ⟨d, hd, hdt⟩ := Topology.Grid.exists_hasDerivAt_step_pos hw hw' (k := 0) (t := t)
      (by simpa using h)
    exact .inl ⟨h, hdt.deriv.symm ▸ hd⟩
  · obtain ⟨h1, h2⟩ : -1 / 2 < t ∧ t ≤ 1 / 2 := by
      constructor
      · rw [ht, lt_div_iff₀ (by positivity)]
        linarith [Complex.neg_pi_lt_arg (z : ℂ)]
      · rw [ht, div_le_iff₀ (by positivity)]
        linarith [Complex.arg_le_pi (z : ℂ)]
    have hkey : ∀ k : ℤ, t ∈ Icc ((k : ℝ) + w) (k + 1 - w) →
        deriv (step w) t = 0 ∧ stepMap hw hw' z = Circle.exp π := fun k hk => by
      refine ⟨Topology.Grid.deriv_step_eq_zero hw hw' hk, ?_⟩
      rw [hz, stepMap_exp, Topology.Grid.step_eq_add_half hw hw' hk,
        show 2 * π * ((k : ℝ) + 1 / 2) = k * (2 * π) + π by ring, Circle.exp_add,
        Circle.exp_int_mul_two_pi, one_mul]
    rcases le_abs.1 (not_lt.1 h) with h | h
    · exact .inr (hkey 0 ⟨by simpa using h, by push_cast; linarith⟩)
    · exact .inr (hkey (-1) ⟨by push_cast; linarith, by push_cast; linarith⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- After the step a map turns at its speed times the slope of the step. -/
theorem angularSpeed_stepMap_comp {g : M → Circle}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ)) (x : M) (X : E) :
    angularSpeed I (fun y => stepMap hw hw' (g y)) x X =
      deriv (step w) (Complex.arg (g x) / (2 * π)) * angularSpeed I g x X := by
  let P : ℝ → ℝ := fun θ => 2 * π * (step w (θ / (2 * π)) - θ / (2 * π))
  have hP : Function.Periodic P (2 * π) := fun θ => by
    have h : (θ + 2 * π) / (2 * π) = θ / (2 * π) + ((1 : ℤ) : ℝ) := by
      rw [add_div, div_self (by positivity), Int.cast_one]
    simp only [P, h, step_add_intCast]
    ring
  have hs : ContDiff ℝ 1 (step w) := (contDiff_step hw hw').of_le (by simp)
  have hPs : ContDiff ℝ 1 P :=
    contDiff_const.mul ((hs.comp (contDiff_id.div_const _)).sub (contDiff_id.div_const _))
  have hd : ∀ θ : ℝ, deriv P θ = deriv (step w) (θ / (2 * π)) - 1 := fun θ => by
    have h1 : HasDerivAt P
        (2 * π * (deriv (step w) (θ / (2 * π)) * (1 / (2 * π)) - 1 / (2 * π))) θ :=
      ((((hs.differentiable one_ne_zero) _).hasDerivAt.comp θ
        ((hasDerivAt_id θ).div_const (2 * π))).sub
          ((hasDerivAt_id θ).div_const (2 * π))).const_mul (2 * π)
    rw [h1.deriv]
    field_simp
  have hPg : ContMDiff I 𝓘(ℝ, ℝ) 1 fun y => P (Complex.arg (g y)) :=
    contMDiff_periodic_arg hP hPs hg
  have e : (fun y => stepMap hw hw' (g y)) = fun y => g y * Circle.exp (P (Complex.arg (g y))) :=
    rfl
  rw [e, angularSpeed_mul hg (contMDiff_exp_comp hPg), angularSpeed_exp_comp hPg,
    realDifferential_periodic_arg hP (hPs.differentiable one_ne_zero) hg, hd]
  ring

end Circle

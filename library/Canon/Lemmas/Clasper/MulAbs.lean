/-
A continuously differentiable function of the line that is not twice differentiable.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A function of class `C¹` and not `C²`

The function `u ↦ 1/2 + (u - 1/2)/2 + (u - 1/2) |u - 1/2|` fixes `0` and `1`, increases, and has
the derivative `1/2 + 2 |u - 1/2|`, which is not differentiable at `1/2`.

* `Clasper.hasDerivAt_mul_abs_arc`: its derivative.
-/

noncomputable section

namespace Clasper

/-- The derivative of `u ↦ 1/2 + (u - 1/2)/2 + (u - 1/2) |u - 1/2|` is `1/2 + 2 |u - 1/2|`: the
function is continuously differentiable. -/
theorem hasDerivAt_mul_abs_arc (u : ℝ) :
    HasDerivAt (fun u : ℝ => 1 / 2 + (u - 1 / 2) / 2 + (u - 1 / 2) * |u - 1 / 2|)
      (1 / 2 + 2 * |u - 1 / 2|) u := by
  have key : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact ((hasDerivAt_id' x).mul (hasDerivAt_abs_neg hx)).congr_deriv (by
        rw [abs_of_neg hx]; ring)
    · subst hx
      rw [hasDerivAt_iff_tendsto_slope]
      have hc : Filter.Tendsto (fun x : ℝ => |x|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * |0|)) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine hc.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
      rw [slope_def_field]
      simp only [sub_zero, zero_mul]
      field_simp [show x ≠ 0 from hx]
    · exact ((hasDerivAt_id' x).mul (hasDerivAt_abs_pos hx)).congr_deriv (by
        rw [abs_of_pos hx]; ring)
  have h1 : HasDerivAt (fun u : ℝ => (u - 1 / 2) * |u - 1 / 2|) (2 * |u - 1 / 2| * 1) u :=
    (key (u - 1 / 2)).comp (h := fun u : ℝ => u - 1 / 2) u
      ((hasDerivAt_id' u).sub_const (1 / 2))
  rw [mul_one] at h1
  exact ((((hasDerivAt_id' u).sub_const (1 / 2)).div_const 2).const_add (1 / 2)).add h1

end Clasper

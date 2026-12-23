import Canon.Braid.Representative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A strand with a corner is not a geometric braid

The strands of a geometric braid are smooth: the strand on one string that runs straight to the
point `(a, 0, 1/2)` and straight back has a corner there and represents no element of the braid
group, although it descends in the box and is deformed into the straight strand through strands
with the same end points.
-/

open scoped ContDiff

namespace Braid

/-- The strand that runs straight from `(0, 0, 1)` to `(a, 0, 1/2)` and straight on to
`(0, 0, 0)` is not a geometric braid when `a ≠ 0`: it has a corner at the height `1/2`. -/
theorem not_isGeometricBraidOf_one_kink {a : ℝ} (ha : a ≠ 0) (b : BraidGroup 1) :
    ¬ IsGeometricBraidOf b {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[a * (1 - |2 * s - 1|), 0, 1 - s]} := by
  rintro ⟨w, Γ, -, hc, -, -, -, -, hβ⟩
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Γ 1 0 s).re = a * (1 - |2 * s - 1|) := by
    intro s hs
    have hmem : (!₂[a * (1 - |2 * s - 1|), 0, 1 - s] : EuclideanSpace ℝ (Fin 3)) ∈
        {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[a * (1 - |2 * s - 1|), 0, 1 - s]} := ⟨s, hs.1, hs.2, rfl⟩
    rw [hβ] at hmem
    obtain ⟨k, t, -, -, hp⟩ := hmem
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hp
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at e0 e2
    obtain rfl : s = t := by linarith
    rw [Subsingleton.elim 0 k, e0]
  have hd : DifferentiableAt ℝ (fun s : ℝ => (Γ 1 0 s).re) (1 / 2) :=
    (Complex.reCLM.differentiable.comp
      (((hc 0).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))).differentiableAt
  have hk : DifferentiableAt ℝ (fun s : ℝ => a * (1 - |2 * s - 1|)) (1 / 2) := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with s hs
    exact (hg s hs).symm
  have habs : DifferentiableAt ℝ (fun s : ℝ => |2 * s - 1|) (1 / 2) := by
    have h := ((hk.const_mul a⁻¹).const_sub 1)
    simpa [inv_mul_cancel_left₀ ha] using h
  have hz : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    have h1 : DifferentiableAt ℝ (fun x : ℝ => (x + 1) / 2) 0 := by fun_prop
    have h2 : DifferentiableAt ℝ (fun s : ℝ => |2 * s - 1|) ((0 + 1) / 2) := by simpa using habs
    have h3 := h2.comp 0 h1
    simpa [Function.comp_def, mul_div_cancel₀] using h3
  exact not_differentiableAt_abs_zero hz

end Braid

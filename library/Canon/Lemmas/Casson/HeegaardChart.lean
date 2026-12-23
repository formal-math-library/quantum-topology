/-
A shear of Euclidean 3-space that is the identity below a plane and has corners above it.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# A shear of `ℝ³` with corners above a plane

The map `(a, b, c) ↦ (a + max c 0 * |b|, b, c)` is a homeomorphism of `ℝ³` which is the identity
on the closed lower half space and is not differentiable at the points `(a, 0, c)` with `c > 0`.
It serves as a chart of `ℝ³` which is smooth only on one side of the plane `c = 0`.

## Main results

* `Casson.isOpenEmbedding_shear`: the shear is an open embedding.
* `Casson.shear_eventuallyEq_id`: it is the identity near every point below the plane.
* `Casson.not_differentiableAt_shear`: it is not differentiable at `(a, 0, 1)`.
-/

open scoped Topology

namespace Casson

/-- The shear `(a, b, c) ↦ (a + max c 0 * |b|, b, c)` of `ℝ³` is a homeomorphism onto `ℝ³`, in
particular an open embedding. -/
theorem isOpenEmbedding_shear :
    Topology.IsOpenEmbedding (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 0 + max (v 2) 0 * |v 1|, v 1, v 2] : EuclideanSpace ℝ (Fin 3))) := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v => !₂[v 0 + max (v 2) 0 * |v 1|, v 1, v 2]
      invFun := fun w => !₂[w 0 - max (w 2) 0 * |w 1|, w 1, w 2]
      left_inv := fun v => by
        ext i
        fin_cases i <;> simp
      right_inv := fun w => by
        ext i
        fin_cases i <;> simp
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (hc 0).add ((((hc 2).max continuous_const)).mul (continuous_abs.comp (hc 1)))
        · exact hc 1
        · exact hc 2
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (hc 0).sub ((((hc 2).max continuous_const)).mul (continuous_abs.comp (hc 1)))
        · exact hc 1
        · exact hc 2 }
  exact e.isOpenEmbedding

/-- Below the plane `c = 0` the shear is the identity near every point. -/
theorem shear_eventuallyEq_id {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 < 0) :
    (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 0 + max (v 2) 0 * |v 1|, v 1, v 2] : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 v] id := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hv] with w hw
  have hw' : w 2 < 0 := hw
  ext i
  fin_cases i <;> simp [max_eq_right hw'.le]

/-- The shear is not differentiable at the points `(a, 0, 1)`, where the absolute value has its
corner. -/
theorem not_differentiableAt_shear (a : ℝ) :
    ¬ DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[v 0 + max (v 2) 0 * |v 1|, v 1, v 2] : EuclideanSpace ℝ (Fin 3)))
      (!₂[a, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  intro h
  -- restrict to the line `t ↦ (a, t, 1)` and take the first coordinate
  have hline : DifferentiableAt ℝ (fun t : ℝ => (!₂[a, t, 1] : EuclideanSpace ℝ (Fin 3))) 0 := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact differentiableAt_const _
    · exact differentiableAt_id
    · exact differentiableAt_const _
  have h1 := (differentiableAt_euclidean.1 (h.comp (0 : ℝ) hline)) 0
  have h2 : (fun t : ℝ => a + |t|) = fun t : ℝ =>
      ((fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 0 + max (v 2) 0 * |v 1|, v 1, v 2] : EuclideanSpace ℝ (Fin 3))) ∘
          fun t : ℝ => (!₂[a, t, 1] : EuclideanSpace ℝ (Fin 3))) t 0 := by
    funext t
    simp
  rw [← h2] at h1
  have h3 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have := h1.const_add (-a)
    simpa using this
  exact not_differentiableAt_abs_zero h3

end Casson

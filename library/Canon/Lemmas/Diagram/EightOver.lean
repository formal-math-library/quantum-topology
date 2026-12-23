/-
The figure-eight curve as a plane diagram with a positive crossing.
-/
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# The positive kink on the figure-eight curve

The figure-eight curve `t ↦ (sin t, sin 2t)` passes through the origin at the parameters `0`,
with velocity `(1, 2)`, and `π`, with velocity `(-1, 2)`.  The plane diagram `eightOver` on this
curve in which the branch through `0` passes over the branch through `π` has a positive crossing
for the right-hand rule, so its writhe is `1`.

## Main definitions and results

* `Diagram.PlaneDiagram.eightOver`: the plane diagram.
* `Diagram.PlaneDiagram.planeDet_deriv_eightCurve`: the determinant of the velocities of two
  branches of the figure-eight curve at its double point.
* `Diagram.PlaneDiagram.writhe_eightOver`: its writhe is `1`.
-/

namespace Diagram

namespace PlaneDiagram

/-- The figure-eight curve as a plane diagram whose branch through the parameter `0` passes over
the branch through the parameter `π`. -/
noncomputable def eightOver : PlaneDiagram 1 where
  toFun := fun _ => eightCurve
  contDiff' := fun _ => contDiff_eightCurve
  periodic' := fun _ => periodic_eightCurve
  deriv_ne_zero' := fun _ => deriv_eightCurve_ne_zero
  transversal' := eightCurve_transversal_fin
  no_triple' := eightCurve_no_triple_fin
  IsOver := fun _ s => Real.sin s = 0 ∧ Real.cos s = 1
  isOver_periodic' := fun _ t => by simp only [Real.sin_add_two_pi, Real.cos_add_two_pi]
  isOver_crossing' := fun i _ h => eightCurve_vertex_fin i h.1
  isOver_xor' := fun i j s t h hne => by
    obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) h hne
    rcases exists_int_of_sin_eq_zero hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h2 : Real.cos t = -1 := by linarith
      have h3 : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [hs, ht, h1, h2, h3]
    · have h2 : Real.cos t = 1 := by linarith
      have h3 : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [hs, ht, h1, h2, h3]

/-- The determinant of the velocities of the figure-eight curve at two parameters of its double
point which are different points of the circle is `4 cos s`: it is `4` if the first parameter is
`0` modulo `2π` and `-4` if it is `π` modulo `2π`. -/
theorem planeDet_deriv_eightCurve {s t : ℝ} (hs : Real.sin s = 0) (ht : Real.sin t = 0)
    (hc : Real.cos s = -Real.cos t) :
    planeDet (deriv eightCurve s) (deriv eightCurve t) = 4 * Real.cos s := by
  rw [deriv_eightCurve_of_sin_eq_zero hs, deriv_eightCurve_of_sin_eq_zero ht]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- The only crossing of the plane diagram `eightOver` is the origin. -/
theorem crossings_eightOver : eightOver.crossings = {0} := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    have h : eightCurve s = eightCurve t := hs.trans ht.symm
    exact hs.symm.trans
      (eightCurve_of_sin_eq_zero (eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) h hne).1)
  · rintro rfl
    have hv := eightCurve_zero_pi (0 : Fin 1) 0
    exact ⟨0, 0, 0, Real.pi, hv.1, hv.2.1, hv.2.2⟩

/-- The crossing of the plane diagram `eightOver` is positive: its writhe is `1`. -/
theorem writhe_eightOver : eightOver.writhe = 1 := by
  have hv := eightCurve_zero_pi (0 : Fin 1) 0
  have ho : eightOver.IsOver 0 0 := ⟨Real.sin_zero, Real.cos_zero⟩
  have h : eightOver 0 0 = eightOver 0 Real.pi := hv.1.trans hv.2.1.symm
  have hl : eightOver.localWrithe 0 = 1 := by
    have h1 := eightOver.localWrithe_of_over h hv.2.2 ho
    have h2 : planeDet (deriv (eightOver 0) 0) (deriv (eightOver 0) Real.pi) = 4 := by
      have h3 := planeDet_deriv_eightCurve Real.sin_zero Real.sin_pi
        (by rw [Real.cos_zero, Real.cos_pi]; norm_num)
      rw [Real.cos_zero, mul_one] at h3
      exact h3
    rw [h2, if_pos (by norm_num)] at h1
    rw [← h1]
    exact congrArg _ hv.1.symm
  rw [PlaneDiagram.writhe, crossings_eightOver, finsum_mem_singleton, hl]

end PlaneDiagram

end Diagram

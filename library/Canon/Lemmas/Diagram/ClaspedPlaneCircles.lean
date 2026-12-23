/-
Two overlapping circles clasped.
-/
import Canon.Lemmas.Diagram.PlaneCircles

/-!
# Clasped circles

`Diagram.PlaneExample.claspedPlaneCircles`: the curves of `Diagram.PlaneExample.stackedCircles`, each
passing over the other at one of their two common points.
-/

noncomputable section

namespace Diagram

namespace PlaneExample

/-- At a double point of the overlapping circles they differ, and the sines are equal and not
zero. -/
theorem stackedPlaneCircles_double_point {i j : Fin 2} {s t : ℝ}
    (h : stackedCircles i s = stackedCircles j t)
    (hne : ¬ SameParam i j s t) : i ≠ j ∧ Real.sin t = Real.sin s ∧ Real.sin s ≠ 0 := by
  obtain ⟨h1, h2, -, h3, -, -⟩ := stackedLink_double_point h hne
  exact ⟨h1, h2, fun h0 => by rw [h0] at h3; norm_num at h3⟩

/-- Two overlapping circles clasped: each passes over the other at one of their common points. -/
def claspedPlaneCircles : PlaneDiagram 2 where
  toFun := stackedCircles.toFun
  contDiff' := stackedCircles.contDiff'
  periodic' := stackedCircles.periodic'
  deriv_ne_zero' := stackedCircles.deriv_ne_zero'
  transversal' := stackedCircles.transversal'
  no_triple' := stackedCircles.no_triple'
  IsOver i s := (∃ j t, stackedCircles i s = stackedCircles j t ∧
    ¬ SameParam i j s t) ∧ (i = 0 ↔ 0 < Real.sin s)
  isOver_periodic' i t := by
    rw [Real.sin_add_two_pi, stackedCircles.periodic i t]
    exact and_congr_left fun _ => exists_congr fun j => exists_congr fun u =>
      and_congr_right fun _ => not_congr sameParam_add_period
  isOver_crossing' _ _ h := h.1
  isOver_xor' i j s t h hne := by
    obtain ⟨hij, hs, hs0⟩ := stackedPlaneCircles_double_point h hne
    have hi : ∃ j' t', stackedCircles i s = stackedCircles j' t' ∧
        ¬ SameParam i j' s t' := ⟨j, t, h, hne⟩
    have hj : ∃ j' t', stackedCircles j t = stackedCircles j' t' ∧
        ¬ SameParam j j' t t' := ⟨i, s, h.symm, fun h' => hne h'.symm⟩
    simp only [hi, hj, true_and, hs]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

end PlaneExample

end Diagram

end

/-
Two overlapping circles in the plane: the passages through the two crossings and their signs.
-/
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.TangentAngle

/-!
# Two overlapping circles

The unit circles with centres `(0, 0)` and `(1, 0)`, both run counterclockwise, meet at the two
points `(1/2, ±√3/2)`.  For a plane diagram drawn on these two curves the file computes the
velocity of the curves (the unit vector of angle `t + π / 2`), the parameters at which each curve
passes through the crossings, and, when the second circle passes over the first at both
crossings, the signs of the crossings: the upper crossing is negative and the lower one is
positive.  Everything is stated for an arbitrary diagram with these curves;
`Diagram.PlaneExample.stackedCircles` is one.
-/

namespace Diagram

namespace PlaneExample

open Real

/-- The velocity of the `i`-th curve of the diagram of stacked circles. -/
theorem deriv_stackedCircles (i : Fin 2) (t : ℝ) :
    deriv (stackedCircles i) t = !₂[-sin t, cos t] := by
  have hdiff : DifferentiableAt ℝ (stackedLink i) t :=
    (stackedLink.contDiff i).differentiable (by simp) t
  have h := deriv_vertProj_comp hdiff
  have h2 : stackedCircles i = fun t => vertProj (stackedLink i t) :=
    funext fun t => stackedCircles_isProjectionOf.1 i t
  rw [h2, h, vertProj_deriv_stackedLink]

/-- In the diagram of stacked circles the second circle passes over the first at both
crossings. -/
theorem stackedCircles_isOver :
    stackedCircles.IsOver 1 (2 * π / 3) ∧ stackedCircles.IsOver 1 (4 * π / 3) := by
  have hne : ∀ s t : ℝ, ¬ SameParam (1 : Fin 2) 0 s t := fun s t h => absurd h.1 (by decide)
  have hlt : ∀ s t : ℝ, stackedLink 0 t 2 < stackedLink 1 s 2 := fun s t => by
    show stackedCurve 0 t 2 < stackedCurve 1 s 2
    simp [stackedCurve]
  constructor
  · refine (stackedCircles_isProjectionOf.2 1 0 (2 * π / 3) (π / 3) ?_ (hne _ _)).2 (hlt _ _)
    rw [stackedCircles_meet]
    congr 1
    ring
  · refine (stackedCircles_isProjectionOf.2 1 0 (4 * π / 3) (-(π / 3)) ?_ (hne _ _)).2 (hlt _ _)
    rw [stackedCircles_meet_neg, ← stackedCircles.periodic 1 (-(π - π / 3))]
    congr 1
    ring

variable {D : PlaneDiagram 2}

section Curves

variable (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
include hD

/-- The velocity of a unit circle run counterclockwise. -/
theorem deriv_of_overlapping (i : Fin 2) (t : ℝ) : deriv (D i) t = !₂[-sin t, cos t] := by
  have h : D i = stackedCircles i := funext fun t => by rw [hD, stackedCircles_apply]
  rw [h, deriv_stackedCircles]

/-- The velocity of a unit circle run counterclockwise is the unit vector of angle
`t + π / 2`. -/
theorem deriv_eq_smul_of_overlapping (i : Fin 2) (t : ℝ) :
    deriv (D i) t = ‖deriv (D i) t‖ • !₂[cos (t + π / 2), sin (t + π / 2)] := by
  have hn : ‖deriv (D i) t‖ = 1 := by
    rw [deriv_of_overlapping hD, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  rw [hn, one_smul, deriv_of_overlapping hD, cos_add_pi_div_two, sin_add_pi_div_two]

/-- The crossings of two overlapping circles are their two common points. -/
theorem crossings_of_overlapping :
    D.crossings = {!₂[1 / 2, √3 / 2], !₂[1 / 2, -(√3 / 2)]} :=
  (PlaneDiagram.crossings_congr fun i t => by rw [hD, stackedCircles_apply]).trans
    crossings_stackedCircles

/-- The first circle passes through the upper crossing at the parameter `π / 3`. -/
theorem zero_apply_pi_div_three : D 0 (π / 3) = !₂[1 / 2, √3 / 2] := by
  rw [hD, cos_pi_div_three, sin_pi_div_three]
  norm_num

/-- The first circle passes through the lower crossing at the parameter `5π / 3`. -/
theorem zero_apply_five_pi_div_three : D 0 (5 * π / 3) = !₂[1 / 2, -(√3 / 2)] := by
  have h : 5 * π / 3 = 2 * π - π / 3 := by ring
  rw [hD, h, cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_three, sin_pi_div_three]
  norm_num

/-- The second circle passes through the upper crossing at the parameter `2π / 3`. -/
theorem one_apply_two_pi_div_three : D 1 (2 * π / 3) = !₂[1 / 2, √3 / 2] := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [hD, h, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]
  norm_num

/-- The second circle passes through the lower crossing at the parameter `4π / 3`. -/
theorem one_apply_four_pi_div_three : D 1 (4 * π / 3) = !₂[1 / 2, -(√3 / 2)] := by
  have h : 4 * π / 3 = π / 3 + π := by ring
  rw [hD, h, cos_add_pi, sin_add_pi, cos_pi_div_three, sin_pi_div_three]
  norm_num

end Curves

/-- The two common points of the overlapping circles are different. -/
theorem upper_ne_lower :
    (!₂[1 / 2, √3 / 2] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1 / 2, -(√3 / 2)] := by
  intro h
  have h1 : √3 / 2 = -(√3 / 2) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- The solutions of `cos u = cos a` in one period, for `0 ≤ a ≤ π`. -/
theorem eq_or_eq_of_cos_eq {u a : ℝ} (h0 : 0 ≤ u) (h1 : u < 2 * π) (ha0 : 0 ≤ a) (ha1 : a ≤ π)
    (h : cos u = cos a) : u = a ∨ u = 2 * π - a := by
  rcases le_or_gt u π with hu | hu
  · exact Or.inl (injOn_cos ⟨h0, hu⟩ ⟨ha0, ha1⟩ h)
  · right
    have h' : cos (2 * π - u) = cos a := by rw [cos_two_pi_sub, h]
    have := injOn_cos ⟨by linarith, by linarith⟩ ⟨ha0, ha1⟩ h'
    linarith

section Curves

variable (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
include hD

/-- The parameters in one period at which the first circle passes through a crossing. -/
theorem zero_mem_crossings_iff {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 2 * π) :
    D 0 u ∈ D.crossings ↔ u = π / 3 ∨ u = 5 * π / 3 := by
  have hpi := pi_pos
  rw [crossings_of_overlapping hD]
  constructor
  · intro h
    have hc : cos u = cos (π / 3) := by
      rw [cos_pi_div_three]
      rcases h with h | h
      · have := congrFun (congrArg WithLp.ofLp ((hD 0 u).symm.trans h)) 0
        simpa using this
      · have := congrFun (congrArg WithLp.ofLp ((hD 0 u).symm.trans h)) 0
        simpa using this
    rcases eq_or_eq_of_cos_eq h0 h1 (by positivity) (by linarith) hc with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; ring)
  · rintro (rfl | rfl)
    · exact Or.inl (zero_apply_pi_div_three hD)
    · exact Or.inr (zero_apply_five_pi_div_three hD)

/-- The parameters in one period at which the second circle passes through a crossing. -/
theorem one_mem_crossings_iff {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 2 * π) :
    D 1 u ∈ D.crossings ↔ u = 2 * π / 3 ∨ u = 4 * π / 3 := by
  have hpi := pi_pos
  rw [crossings_of_overlapping hD]
  constructor
  · intro h
    have hc : cos u = cos (2 * π / 3) := by
      have h23 : 2 * π / 3 = π - π / 3 := by ring
      rw [h23, cos_pi_sub, cos_pi_div_three]
      rcases h with h | h
      · have := congrFun (congrArg WithLp.ofLp ((hD 1 u).symm.trans h)) 0
        simp at this
        linarith
      · have := congrFun (congrArg WithLp.ofLp ((hD 1 u).symm.trans h)) 0
        simp at this
        linarith
    rcases eq_or_eq_of_cos_eq h0 h1 (by positivity) (by linarith) hc with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; ring)
  · rintro (rfl | rfl)
    · exact Or.inl (one_apply_two_pi_div_three hD)
    · exact Or.inr (one_apply_four_pi_div_three hD)

/-- If the second circle passes over the first at the upper crossing, the first circle passes
under there and the crossing is negative. -/
theorem localWrithe_upper_of_overlapping (ho : D.IsOver 1 (2 * π / 3)) :
    ¬ D.IsOver 0 (π / 3) ∧ D.localWrithe !₂[1 / 2, √3 / 2] = -1 := by
  have heq : D 1 (2 * π / 3) = D 0 (π / 3) :=
    (one_apply_two_pi_div_three hD).trans (zero_apply_pi_div_three hD).symm
  have hne : ¬ SameParam (1 : Fin 2) 0 (2 * π / 3) (π / 3) := fun h => absurd h.1 (by decide)
  have hu : ¬ D.IsOver 0 (π / 3) := (D.isOver_xor heq hne).1 ho
  refine ⟨hu, ?_⟩
  rw [← one_apply_two_pi_div_three hD]
  refine D.localWrithe_eq_neg_one heq ho hu ?_
  have h23 : 2 * π / 3 = π - π / 3 := by ring
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [deriv_of_overlapping hD, deriv_of_overlapping hD, h23, cos_pi_sub, sin_pi_sub,
    cos_pi_div_three, sin_pi_div_three]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- If the second circle passes over the first at the lower crossing, the first circle passes
under there and the crossing is positive. -/
theorem localWrithe_lower_of_overlapping (ho : D.IsOver 1 (4 * π / 3)) :
    ¬ D.IsOver 0 (5 * π / 3) ∧ D.localWrithe !₂[1 / 2, -(√3 / 2)] = 1 := by
  have heq : D 1 (4 * π / 3) = D 0 (5 * π / 3) :=
    (one_apply_four_pi_div_three hD).trans (zero_apply_five_pi_div_three hD).symm
  have hne : ¬ SameParam (1 : Fin 2) 0 (4 * π / 3) (5 * π / 3) := fun h => absurd h.1 (by decide)
  have hu : ¬ D.IsOver 0 (5 * π / 3) := (D.isOver_xor heq hne).1 ho
  refine ⟨hu, ?_⟩
  rw [← one_apply_four_pi_div_three hD]
  refine D.localWrithe_eq_one heq ho hu ?_
  have h43 : 4 * π / 3 = π / 3 + π := by ring
  have h53 : 5 * π / 3 = 2 * π - π / 3 := by ring
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [deriv_of_overlapping hD, deriv_of_overlapping hD, h43, h53, cos_add_pi, sin_add_pi,
    cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_three, sin_pi_div_three]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

end Curves

/-- The numbers of half-turns of the angle `t + π / 2` at the four passages of two overlapping
circles through their crossings. -/
theorem floor_angle_of_overlapping :
    ⌊(π / 3 + π / 2) / π⌋ = 0 ∧ ⌊(5 * π / 3 + π / 2) / π⌋ = 2 ∧
      ⌊(2 * π / 3 + π / 2) / π⌋ = 1 ∧ ⌊(4 * π / 3 + π / 2) / π⌋ = 1 := by
  have hpi : π ≠ 0 := pi_ne_zero
  have e1 : (π / 3 + π / 2) / π = 5 / 6 := by field_simp; ring
  have e2 : (5 * π / 3 + π / 2) / π = 13 / 6 := by field_simp; ring
  have e3 : (2 * π / 3 + π / 2) / π = 7 / 6 := by field_simp; ring
  have e4 : (4 * π / 3 + π / 2) / π = 11 / 6 := by field_simp; ring
  rw [e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Int.floor_eq_iff] <;> norm_num

end PlaneExample

end Diagram

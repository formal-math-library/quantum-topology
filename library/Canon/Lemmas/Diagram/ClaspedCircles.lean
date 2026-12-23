/-
Two clasped circles: a plane diagram of the Hopf link drawn on two overlapping circles.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.OverlappingCircles
import Canon.Lemmas.Knot.CurveFamily

/-!
# Two clasped circles

The clasped link consists of the unit circle `t ↦ (cos t, sin t, 0)` of the plane `z = 0` and of
the circle `t ↦ (1 + cos t, sin t, sin t)`, which rises above that plane on one side and dips
below it on the other.  It is the image of the standard Hopf link under the shear
`(x, y, z) ↦ (x, y + z, z)`, and it is isotopic to it.  Its vertical projection is drawn on the
two overlapping circles of `Diagram.PlaneExample.stackedCircles`: the second circle passes over
the first at the upper common point and under it at the lower one, and both crossings are
negative.

## Main definitions and results

* `Diagram.PlaneExample.claspedLink`: the link.
* `Diagram.PlaneExample.claspedLink_isotopic_hopfLink`: it is isotopic to `Knot.hopfLink`.
* `Diagram.PlaneExample.claspedCircles`: its vertical projection, a plane diagram.
* `Diagram.PlaneExample.claspedCircles_isOver`: the overpassages.
* `Diagram.PlaneExample.localWrithe_lower_of_clasped`: the sign of the lower crossing.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace PlaneExample

open Real

/-- The two circles of the clasped link: the unit circle `t ↦ (cos t, sin t, 0)` and the circle
`t ↦ (1 + cos t, sin t, sin t)`. -/
def claspedCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(i : ℝ) + cos t, sin t, (i : ℝ) * sin t]

/-- Each of the two circles of the clasped link is a smooth curve. -/
theorem contDiff_claspedCurve (i : Fin 2) : ContDiff ℝ ∞ (claspedCurve i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const.add contDiff_cos
  · exact contDiff_sin
  · exact contDiff_const.mul contDiff_sin

/-- Each of the two circles of the clasped link has period `2π`. -/
theorem periodic_claspedCurve (i : Fin 2) : Function.Periodic (claspedCurve i) (2 * π) := by
  intro t
  simp only [claspedCurve, cos_add_two_pi, sin_add_two_pi]

/-- The velocity of the circle `i` of the clasped link at the parameter `t` is
`(-sin t, cos t, i cos t)`. -/
theorem hasDerivAt_claspedCurve (i : Fin 2) (t : ℝ) :
    HasDerivAt (claspedCurve i)
      (!₂[-sin t, cos t, (i : ℝ) * cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact (hasDerivAt_cos t).const_add (i : ℝ)
  · exact hasDerivAt_sin t
  · exact (hasDerivAt_sin t).const_mul (i : ℝ)

/-- The velocity of either circle of the clasped link vanishes nowhere. -/
theorem deriv_claspedCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (claspedCurve i) t ≠ 0 := by
  rw [(hasDerivAt_claspedCurve i t).deriv]
  intro h
  have h0 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := sin_sq_add_cos_sq t
  nlinarith

/-- The two circles of the clasped link are disjoint, and each of them meets a point only at
parameters that differ by a multiple of `2π`. -/
theorem claspedCurve_injective {i j : Fin 2} {s t : ℝ} (h : claspedCurve i s = claspedCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 : (i : ℝ) + cos s = (j : ℝ) + cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (i : ℝ) * sin s = (j : ℝ) * sin t := congrFun (congrArg WithLp.ofLp h) 2
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have hij : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      simp only [Nat.cast_zero, zero_add, zero_mul, Nat.cast_one, one_mul] at h0 h2
      rw [← h2] at h1
      rw [h1] at hs
      rw [← h2] at ht
      have hc : cos t = -(1 / 2) := by nlinarith
      rw [hc] at ht
      norm_num at ht
    · exfalso
      simp only [Nat.cast_zero, zero_add, zero_mul, Nat.cast_one, one_mul] at h0 h2
      rw [h2] at h1
      rw [h2] at hs
      rw [← h1] at ht
      have hc : cos s = -(1 / 2) := by nlinarith
      rw [hc] at hs
      norm_num at hs
    · rfl
  subst hij
  exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1⟩

/-- The clasped link: the unit circle of the plane `z = 0` and the circle
`t ↦ (1 + cos t, sin t, sin t)`, which passes above the first circle at the point over
`(1/2, √3/2)` and below it at the point over `(1/2, -√3/2)`. -/
def claspedLink : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff claspedCurve contDiff_claspedCurve periodic_claspedCurve
    deriv_claspedCurve_ne_zero (fun _ _ _ _ h => claspedCurve_injective h)

/-- The point of the component `i` of the clasped link at the parameter `t` is
`(i + cos t, sin t, i sin t)`. -/
theorem claspedLink_apply (i : Fin 2) (t : ℝ) :
    claspedLink i t = !₂[(i : ℝ) + cos t, sin t, (i : ℝ) * sin t] :=
  rfl

/-- The vertical projection of the point of the component `i` of the clasped link at the
parameter `t` is `(i + cos t, sin t)`. -/
theorem vertProj_claspedLink (i : Fin 2) (t : ℝ) :
    vertProj (claspedLink i t) = !₂[(i : ℝ) + cos t, sin t] := by
  show vertProj (claspedCurve i t) = _
  simp [vertProj, claspedCurve]

/-- The vertical projection of the velocity of either component of the clasped link at the
parameter `t` is `(-sin t, cos t)`. -/
theorem vertProj_deriv_claspedLink (i : Fin 2) (t : ℝ) :
    vertProj (deriv (claspedLink i) t) = !₂[-sin t, cos t] := by
  have h : deriv (claspedLink i) t = !₂[-sin t, cos t, (i : ℝ) * cos t] :=
    (hasDerivAt_claspedCurve i t).deriv
  rw [h]
  simp [vertProj]

/-- The clasped link is isotopic to the standard Hopf link: the circles
`t ↦ (1 + cos t, u sin t, sin t)`, for `u` from `0` to `1`, never meet the unit circle of the
plane `z = 0`. -/
theorem claspedLink_isotopic_hopfLink : claspedLink.IsotopicB Knot.hopfLink := by
  refine (Knot.Link.isotopic_of_curveFamily Knot.hopfLink claspedLink
    (fun u i t => !₂[(i : ℝ) + cos t, (1 - (i : ℝ) + (i : ℝ) * u) * sin t, (i : ℝ) * sin t])
    (fun i => ?_) (fun u _ i t => ?_) (fun u _ i t => ?_) (fun u _ i j s t h => ?_)
    (fun i t => ?_) (fun i t => ?_)).symm
  · rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact contDiff_const.add (contDiff_cos.comp contDiff_snd)
    · exact (contDiff_const.add (contDiff_const.mul contDiff_fst)).mul
        (contDiff_sin.comp contDiff_snd)
    · exact contDiff_const.mul (contDiff_sin.comp contDiff_snd)
  · simp only [cos_add_two_pi, sin_add_two_pi]
  · have hd : HasDerivAt
        (fun t => (!₂[(i : ℝ) + cos t, (1 - (i : ℝ) + (i : ℝ) * u) * sin t, (i : ℝ) * sin t] :
          EuclideanSpace ℝ (Fin 3)))
        (!₂[-sin t, (1 - (i : ℝ) + (i : ℝ) * u) * cos t, (i : ℝ) * cos t] :
          EuclideanSpace ℝ (Fin 3)) t := by
      rw [Knot.hasDerivAt_euclidean_iff]
      intro k
      fin_cases k
      · exact (hasDerivAt_cos t).const_add (i : ℝ)
      · exact (hasDerivAt_sin t).const_mul _
      · exact (hasDerivAt_sin t).const_mul (i : ℝ)
    rw [hd.deriv]
    intro h
    have h0 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - (i : ℝ) + (i : ℝ) * u) * cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (i : ℝ) * cos t = 0 := congrFun (congrArg WithLp.ofLp h) 2
    have hc : cos t = 0 := by linear_combination h1 + (1 - u) * h2
    have := sin_sq_add_cos_sq t
    nlinarith
  · have h0 : (i : ℝ) + cos s = (j : ℝ) + cos t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - (i : ℝ) + (i : ℝ) * u) * sin s = (1 - (j : ℝ) + (j : ℝ) * u) * sin t :=
      congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (i : ℝ) * sin s = (j : ℝ) * sin t := congrFun (congrArg WithLp.ofLp h) 2
    have hs := sin_sq_add_cos_sq s
    have ht := sin_sq_add_cos_sq t
    fin_cases i <;> fin_cases j
    · simp only [Nat.cast_zero, zero_add, zero_mul, sub_zero, add_zero, one_mul] at h0 h1
      exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩
    · exfalso
      simp only [Nat.cast_zero, zero_add, zero_mul, sub_zero, add_zero, one_mul, Nat.cast_one,
        sub_self] at h0 h1 h2
      rw [← h2, mul_zero] at h1
      rw [h1] at hs
      rw [← h2] at ht
      have hc : cos t = -(1 / 2) := by nlinarith
      rw [hc] at ht
      norm_num at ht
    · exfalso
      simp only [Nat.cast_zero, zero_add, zero_mul, sub_zero, add_zero, one_mul, Nat.cast_one,
        sub_self] at h0 h1 h2
      rw [h2, mul_zero] at h1
      rw [h2] at hs
      rw [← h1] at ht
      have hc : cos s = -(1 / 2) := by nlinarith
      rw [hc] at hs
      norm_num at hs
    · simp only [Nat.cast_one, one_mul] at h0 h2
      exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h2⟩
  · show _ = Knot.hopfCurve i t
    fin_cases i <;> simp [Knot.hopfCurve]
  · rw [claspedLink_apply]
    fin_cases i <;> simp

/-- The diagram of two clasped circles: the unit circle, and the unit circle with centre
`(1, 0)`, which passes over it at their upper common point and under it at the lower one. -/
def claspedCircles : PlaneDiagram 2 :=
  PlaneDiagram.ofLink claspedLink
    (fun i t => by
      rw [vertProj_deriv_claspedLink, ← deriv_stackedCircles]
      exact stackedCircles.deriv_ne_zero i t)
    (fun i j s t h hne => by
      rw [vertProj_deriv_claspedLink, vertProj_deriv_claspedLink, ← deriv_stackedCircles,
        ← deriv_stackedCircles]
      refine stackedCircles.transversal ?_ hne
      rw [stackedCircles_apply, stackedCircles_apply, ← vertProj_claspedLink,
        ← vertProj_claspedLink]
      exact h)
    (fun i j k s t u h h' => by
      refine stackedCircles.no_triple ?_ ?_
      · rw [stackedCircles_apply, stackedCircles_apply, ← vertProj_claspedLink,
          ← vertProj_claspedLink]
        exact h
      · rw [stackedCircles_apply, stackedCircles_apply, ← vertProj_claspedLink,
          ← vertProj_claspedLink]
        exact h')

/-- The `i`-th curve of the diagram of clasped circles is `t ↦ (i + cos t, sin t)`. -/
theorem claspedCircles_apply (i : Fin 2) (t : ℝ) :
    claspedCircles i t = !₂[(i : ℝ) + cos t, sin t] :=
  vertProj_claspedLink i t

/-- The diagram of clasped circles is the vertical projection of the clasped link. -/
theorem claspedCircles_isProjectionOf : claspedCircles.IsProjectionOf claspedLink :=
  PlaneDiagram.isProjectionOf_ofLink _ _ _ _

/-- In the diagram of clasped circles the second circle passes over the first at the upper
crossing and the first passes over the second at the lower crossing. -/
theorem claspedCircles_isOver :
    claspedCircles.IsOver 1 (2 * π / 3) ∧ claspedCircles.IsOver 0 (5 * π / 3) := by
  constructor
  · refine (claspedCircles_isProjectionOf.2 1 0 (2 * π / 3) (π / 3)
      ((one_apply_two_pi_div_three claspedCircles_apply).trans
        (zero_apply_pi_div_three claspedCircles_apply).symm)
      (fun h => absurd h.1 (by decide))).2 ?_
    have h23 : 2 * π / 3 = π - π / 3 := by ring
    rw [claspedLink_apply, claspedLink_apply, h23, sin_pi_sub, sin_pi_div_three]
    simp
  · refine (claspedCircles_isProjectionOf.2 0 1 (5 * π / 3) (4 * π / 3)
      ((zero_apply_five_pi_div_three claspedCircles_apply).trans
        (one_apply_four_pi_div_three claspedCircles_apply).symm)
      (fun h => absurd h.1 (by decide))).2 ?_
    have h43 : 4 * π / 3 = π / 3 + π := by ring
    rw [claspedLink_apply, claspedLink_apply, h43, sin_add_pi, sin_pi_div_three]
    simp

variable {D : PlaneDiagram 2}

section Curves

variable (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
include hD

/-- Neither of the two overlapping circles crosses itself. -/
theorem sameParam_of_overlapping (i : Fin 2) (s t : ℝ) (h : D i s = D i t) :
    SameParam i i s t := by
  rw [hD, hD] at h
  have h0 : (i : ℝ) + cos s = (i : ℝ) + cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 1
  exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1⟩

/-- If the first circle passes over the second at the lower crossing, the second circle passes
under there and the crossing is negative. -/
theorem localWrithe_lower_of_clasped (ho : D.IsOver 0 (5 * π / 3)) :
    ¬ D.IsOver 1 (4 * π / 3) ∧ D.localWrithe !₂[1 / 2, -(√3 / 2)] = -1 := by
  have heq : D 0 (5 * π / 3) = D 1 (4 * π / 3) :=
    (zero_apply_five_pi_div_three hD).trans (one_apply_four_pi_div_three hD).symm
  have hne : ¬ SameParam (0 : Fin 2) 1 (5 * π / 3) (4 * π / 3) := fun h => absurd h.1 (by decide)
  have hu : ¬ D.IsOver 1 (4 * π / 3) := (D.isOver_xor heq hne).1 ho
  refine ⟨hu, ?_⟩
  rw [← zero_apply_five_pi_div_three hD]
  refine D.localWrithe_eq_neg_one heq ho hu ?_
  have h43 : 4 * π / 3 = π / 3 + π := by ring
  have h53 : 5 * π / 3 = 2 * π - π / 3 := by ring
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [deriv_of_overlapping hD, deriv_of_overlapping hD, h43, h53, cos_add_pi, sin_add_pi,
    cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_three, sin_pi_div_three]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

end Curves

end PlaneExample

end Diagram

/-
Explicit plane diagrams made of round circles.
-/
import Canon.Lemmas.Knot.FlatLink

/-!
# Plane diagrams made of round circles

Explicit values of `Diagram.PlaneDiagram`, for use in tests:

* `Diagram.PlaneExample.circle`: the unit circle, the diagram without crossings of the standard
  unknot;
* `Diagram.PlaneExample.splitCircles n`: `n` pairwise disjoint unit circles, the diagram without
  crossings of the standard trivial link;
* `Diagram.PlaneExample.stackedCircles`: two unit circles whose centres are at distance one, the
  second lying above the first; a diagram with two components and two crossings.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace PlaneExample

/-! ### The round circle -/

/-- The unit circle as a knot diagram: the vertical projection of the standard unknot. -/
def circle : PlaneDiagram 1 :=
  PlaneDiagram.ofLinkInjective Knot.unknot
    (Knot.vertProj_deriv_ne_zero_of_flat Knot.unknot Knot.unknot_apply_two)
    (Knot.sameParam_of_vertProj_eq_of_flat Knot.unknot Knot.unknot_apply_two)

/-- The curve of the circle diagram is `t ↦ (cos t, sin t)`. -/
theorem circle_apply (i : Fin 1) (t : ℝ) : circle i t = !₂[Real.cos t, Real.sin t] := by
  show vertProj (Knot.unknotCurve t) = _
  simp [vertProj, Knot.unknotCurve]

/-- The circle diagram has no crossing. -/
theorem crossings_circle : circle.crossings = ∅ :=
  PlaneDiagram.crossings_ofLinkInjective _ _ _

/-- The circle diagram is a diagram of the unknot. -/
theorem circle_isDiagramOf_unknot : circle.IsDiagramOf Knot.unknot :=
  PlaneDiagram.isDiagramOf_ofLinkInjective _ _ _

/-! ### Disjoint round circles -/

/-- The diagram made of `n` pairwise disjoint unit circles with centres `(3 i, 0)`: the vertical
projection of the standard trivial link with `n` components. -/
def splitCircles (n : ℕ) : PlaneDiagram n :=
  PlaneDiagram.ofLinkInjective (Knot.unlink n)
    (Knot.vertProj_deriv_ne_zero_of_flat (Knot.unlink n) (Knot.unlink_apply_two n))
    (Knot.sameParam_of_vertProj_eq_of_flat (Knot.unlink n) (Knot.unlink_apply_two n))

/-- The `i`-th curve of the diagram of disjoint circles is `t ↦ (3 i + cos t, sin t)`. -/
theorem splitCircles_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    splitCircles n i t = !₂[3 * (i : ℝ) + Real.cos t, Real.sin t] := by
  show vertProj (Knot.unlinkCurve i t) = _
  simp [vertProj, Knot.unlinkCurve]

/-- The diagram of disjoint circles has no crossing. -/
theorem crossings_splitCircles (n : ℕ) : (splitCircles n).crossings = ∅ :=
  PlaneDiagram.crossings_ofLinkInjective _ _ _

/-- The diagram of `n` disjoint circles is a diagram of the trivial link with `n` components. -/
theorem splitCircles_isDiagramOf_unlink (n : ℕ) : (splitCircles n).IsDiagramOf (Knot.unlink n) :=
  PlaneDiagram.isDiagramOf_ofLinkInjective _ _ _

/-! ### Two stacked circles -/

/-- The two circles of the stacked link: the `i`-th one is the unit circle with centre `(i, 0, i)`
in the horizontal plane `z = i`, for `i = 0, 1`. -/
def stackedCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(i : ℝ) + Real.cos t, Real.sin t, (i : ℝ)]

theorem contDiff_stackedCurve (i : Fin 2) : ContDiff ℝ ∞ (stackedCurve i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const.add Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

theorem periodic_stackedCurve (i : Fin 2) : Function.Periodic (stackedCurve i) (2 * Real.pi) := by
  intro t
  simp only [stackedCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_stackedCurve (i : Fin 2) (t : ℝ) :
    HasDerivAt (stackedCurve i) (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact (Real.hasDerivAt_cos t).const_add (i : ℝ)
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (i : ℝ)

theorem deriv_stackedCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (stackedCurve i) t ≠ 0 := by
  rw [(hasDerivAt_stackedCurve i t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := Real.sin_sq_add_cos_sq t
  nlinarith

theorem stackedCurve_injective {i j : Fin 2} {s t : ℝ} (h : stackedCurve i s = stackedCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (i : ℝ) + Real.cos s = (j : ℝ) + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (i : ℝ) = (j : ℝ) := congrFun (congrArg WithLp.ofLp h) 2
  have hij : i = j := Fin.ext (by exact_mod_cast h2)
  exact ⟨hij, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1⟩

/-- The stacked link: the unit circle in the plane `z = 0` and, above it in the plane `z = 1`, the
unit circle with centre `(1, 0, 1)`. -/
def stackedLink : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff stackedCurve contDiff_stackedCurve periodic_stackedCurve
    deriv_stackedCurve_ne_zero (fun _ _ _ _ h => stackedCurve_injective h)

theorem vertProj_stackedLink (i : Fin 2) (t : ℝ) :
    vertProj (stackedLink i t) = !₂[(i : ℝ) + Real.cos t, Real.sin t] := by
  show vertProj (stackedCurve i t) = _
  simp [vertProj, stackedCurve]

theorem vertProj_deriv_stackedLink (i : Fin 2) (t : ℝ) :
    vertProj (deriv (stackedLink i) t) = !₂[-Real.sin t, Real.cos t] := by
  have h : deriv (stackedLink i) t = !₂[-Real.sin t, Real.cos t, 0] :=
    (hasDerivAt_stackedCurve i t).deriv
  rw [h]
  simp [vertProj]

/-- The double points of the projection of the stacked link: they lie on different circles, at
parameters with the same nonzero sine and opposite nonzero cosines. -/
theorem stackedLink_double_point {i j : Fin 2} {s t : ℝ}
    (h : vertProj (stackedLink i s) = vertProj (stackedLink j t)) (hne : ¬ SameParam i j s t) :
    i ≠ j ∧ Real.sin t = Real.sin s ∧ Real.cos t = -Real.cos s ∧ Real.sin s ^ 2 = 3 / 4 ∧
      Real.cos s ^ 2 = 1 / 4 ∧ (i : ℝ) + Real.cos s = 1 / 2 := by
  rw [vertProj_stackedLink, vertProj_stackedLink] at h
  have h0 : (i : ℝ) + Real.cos s = (j : ℝ) + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  have hij : i ≠ j := by
    rintro rfl
    exact hne ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1⟩
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  rw [← h1] at ht
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, zero_add, Fin.mk_one,
      Nat.cast_one] at h0 ⊢
    have hc : Real.cos t = -(1 / 2) := by nlinarith
    have hc' : Real.cos s = 1 / 2 := by linarith
    refine ⟨hij, h1.symm, by linarith, by nlinarith, by nlinarith, hc'⟩
  · simp only [Fin.zero_eta, Fin.isValue, Nat.cast_zero, zero_add, Fin.mk_one,
      Nat.cast_one] at h0 ⊢
    have hc : Real.cos s = -(1 / 2) := by nlinarith
    have hc' : Real.cos t = 1 / 2 := by linarith
    refine ⟨hij, h1.symm, by linarith, by nlinarith, by nlinarith, by linarith⟩
  · exact absurd rfl hij

/-- The diagram of two stacked circles: the unit circle, and the unit circle with centre `(1, 0)`
passing over it at their two common points. -/
def stackedCircles : PlaneDiagram 2 :=
  PlaneDiagram.ofLink stackedLink
    (fun i t => by
      rw [vertProj_deriv_stackedLink]
      intro h
      have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
      have := Real.sin_sq_add_cos_sq t
      nlinarith)
    (fun i j s t h hne => by
      obtain ⟨-, hsin, hcos, hs2, hc2, -⟩ := stackedLink_double_point h hne
      rw [vertProj_deriv_stackedLink, vertProj_deriv_stackedLink, LinearIndependent.pair_iff]
      intro a b hab
      have h0 : a * -Real.sin s + b * -Real.sin t = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 0
      have h1 : a * Real.cos s + b * Real.cos t = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 1
      rw [hsin] at h0
      rw [hcos] at h1
      have hs0 : Real.sin s ≠ 0 := by
        intro h'
        rw [h'] at hs2
        norm_num at hs2
      have hc0 : Real.cos s ≠ 0 := by
        intro h'
        rw [h'] at hc2
        norm_num at hc2
      have e1 : (a + b) * Real.sin s = 0 := by linarith
      have e2 : (a - b) * Real.cos s = 0 := by linarith
      have e3 : a + b = 0 := (mul_eq_zero.1 e1).resolve_right hs0
      have e4 : a - b = 0 := (mul_eq_zero.1 e2).resolve_right hc0
      constructor <;> linarith)
    (fun i j k s t u h h' => by
      by_contra hcon
      have h1 : ¬ SameParam i j s t := fun hc => hcon (Or.inl hc)
      have h2 : ¬ SameParam j k t u := fun hc => hcon (Or.inr (Or.inl hc))
      have h3 : ¬ SameParam i k s u := fun hc => hcon (Or.inr (Or.inr hc))
      have e1 := (stackedLink_double_point h h1).1
      have e2 := (stackedLink_double_point h' h2).1
      have e3 := (stackedLink_double_point (h.trans h') h3).1
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at e1 e2 e3)

/-- The `i`-th curve of the diagram of stacked circles is `t ↦ (i + cos t, sin t)`. -/
theorem stackedCircles_apply (i : Fin 2) (t : ℝ) :
    stackedCircles i t = !₂[(i : ℝ) + Real.cos t, Real.sin t] :=
  vertProj_stackedLink i t

/-- The diagram of stacked circles is the vertical projection of the stacked link. -/
theorem stackedCircles_isProjectionOf : stackedCircles.IsProjectionOf stackedLink :=
  PlaneDiagram.isProjectionOf_ofLink _ _ _ _

/-- The two stacked circles pass through the point `(1/2, √3/2)`, the first at the parameter
`π / 3` and the second at the parameter `π - π / 3`. -/
theorem stackedCircles_meet :
    stackedCircles 0 (Real.pi / 3) = stackedCircles 1 (Real.pi - Real.pi / 3) := by
  rw [stackedCircles_apply, stackedCircles_apply, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three]
  norm_num

/-- The two stacked circles also pass through the point `(1/2, -√3/2)`. -/
theorem stackedCircles_meet_neg :
    stackedCircles 0 (-(Real.pi / 3)) = stackedCircles 1 (-(Real.pi - Real.pi / 3)) := by
  rw [stackedCircles_apply, stackedCircles_apply, Real.cos_neg, Real.cos_neg, Real.sin_neg,
    Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- The crossings of the diagram of stacked circles are the two common points of the circles. -/
theorem crossings_stackedCircles :
    stackedCircles.crossings = {!₂[1 / 2, Real.sqrt 3 / 2], !₂[1 / 2, -(Real.sqrt 3 / 2)]} := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    have h1' : vertProj (stackedLink i s) = p := h1
    have h2' : vertProj (stackedLink j t) = p := h2
    obtain ⟨-, -, -, hs2, -, hx⟩ := stackedLink_double_point (h1'.trans h2'.symm) hne
    rw [← h1', vertProj_stackedLink, hx]
    have hfac : (Real.sin s - Real.sqrt 3 / 2) * (Real.sin s + Real.sqrt 3 / 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.1 hfac with h | h
    · left
      have : Real.sin s = Real.sqrt 3 / 2 := by linarith
      rw [this]
    · right
      have : Real.sin s = -(Real.sqrt 3 / 2) := by linarith
      rw [this]
  · have hne : ∀ s t : ℝ, ¬ SameParam (0 : Fin 2) 1 s t := fun s t h => absurd h.1 (by decide)
    rintro (rfl | rfl)
    · refine ⟨0, 1, Real.pi / 3, Real.pi - Real.pi / 3, ?_, ?_, hne _ _⟩
      · rw [stackedCircles_apply, Real.cos_pi_div_three, Real.sin_pi_div_three]
        norm_num
      · rw [← stackedCircles_meet, stackedCircles_apply, Real.cos_pi_div_three,
          Real.sin_pi_div_three]
        norm_num
    · refine ⟨0, 1, -(Real.pi / 3), -(Real.pi - Real.pi / 3), ?_, ?_, hne _ _⟩
      · rw [stackedCircles_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
          Real.sin_pi_div_three]
        norm_num
      · rw [← stackedCircles_meet_neg, stackedCircles_apply, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_three, Real.sin_pi_div_three]
        norm_num

/-- The diagram of stacked circles has exactly two crossings. -/
theorem crossingNumber_stackedCircles : stackedCircles.crossingNumber = 2 := by
  rw [PlaneDiagram.crossingNumber, crossings_stackedCircles]
  refine Set.ncard_pair ?_
  intro h
  have h1 : Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

end PlaneExample

end Diagram

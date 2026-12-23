/-
Tests for plane diagrams: examples, curves that carry no diagram, crossings and writhes.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.RoughPlaneCurve
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for plane diagrams

The examples are the diagram of `n` disjoint round circles, the two diagrams carried by the
figure eight `t ↦ (cos t, sin 2t)`, a curve with one double point, and the two diagrams of linked
circles carried by two unit circles that cross twice; a diagram with three crossings on one curve
is the diagram of the trefoil, the curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t)`.  Curves
that carry no diagram: two circles that touch, an astroid (it has cusps), three circles through
one point, a straight line, a circle run through twice, an oval that is only once continuously
differentiable; an oval that is smooth and not analytic carries one.  A diagram with one component is a knot
diagram, and the curves of a diagram with `c` crossings carry exactly `2 ^ c` diagrams.

The tests rest on explicit plane curves and on lemmas about plane diagrams alone; tests that
involve links in space or codes of diagrams are with the notions that relate them to diagrams.
-/

namespace Diagram.PlaneDiagram.Sanity

open scoped ContDiff

variable {n : ℕ}

/-! ### Examples -/

/-- `n` unit circles in a row, the `i`-th with centre `(3 i, 0)`: a diagram without crossings. -/
noncomputable def circlesDiagram (n : ℕ) : PlaneDiagram n where
  toFun := PlaneCurve.circles n
  contDiff' := PlaneCurve.contDiff_circles n
  periodic' := PlaneCurve.periodic_circles n
  deriv_ne_zero' := PlaneCurve.deriv_circles_ne_zero n
  transversal' := PlaneCurve.transversal_of_injective (PlaneCurve.circles_injective n)
  no_triple' := PlaneCurve.no_triple_of_injective (PlaneCurve.circles_injective n)
  IsOver := fun _ _ => False
  isOver_periodic' := fun _ _ => Iff.rfl
  isOver_crossing' := fun _ _ h => h.elim
  isOver_xor' := fun i j s t h hne => absurd (PlaneCurve.circles_injective n i j s t h) hne

/-- The figure eight `t ↦ (cos t, sin 2t)`, which passes through the origin at the parameters
`π / 2` and `3π / 2`, with the branch through `π / 2` chosen as the overcrossing. -/
noncomputable def curl : PlaneDiagram 1 where
  toFun := PlaneCurve.eightFamily
  contDiff' := PlaneCurve.contDiff_eightFamily
  periodic' := PlaneCurve.periodic_eightFamily
  deriv_ne_zero' := PlaneCurve.deriv_eightFamily_ne_zero
  transversal' := PlaneCurve.transversal_eightFamily
  no_triple' := PlaneCurve.no_triple_eightFamily
  IsOver := fun _ s => Real.sin s = 1
  isOver_periodic' := fun _ t => by rw [Real.sin_add_two_pi]
  isOver_crossing' := PlaneCurve.eightFamily_over_crossing (Or.inl rfl)
  isOver_xor' := PlaneCurve.eightFamily_over_xor (Or.inl rfl)

/-- The figure eight with the branch through the parameter `3π / 2` chosen as the overcrossing. -/
noncomputable def curlNeg : PlaneDiagram 1 where
  toFun := PlaneCurve.eightFamily
  contDiff' := PlaneCurve.contDiff_eightFamily
  periodic' := PlaneCurve.periodic_eightFamily
  deriv_ne_zero' := PlaneCurve.deriv_eightFamily_ne_zero
  transversal' := PlaneCurve.transversal_eightFamily
  no_triple' := PlaneCurve.no_triple_eightFamily
  IsOver := fun _ s => Real.sin s = -1
  isOver_periodic' := fun _ t => by rw [Real.sin_add_two_pi]
  isOver_crossing' := PlaneCurve.eightFamily_over_crossing (Or.inr rfl)
  isOver_xor' := PlaneCurve.eightFamily_over_xor (Or.inr rfl)

/-- Two unit circles with centres `(0, 0)` and `(1, 0)`, which cross at the points `(1/2, √3/2)`
and `(1/2, -√3/2)`; the second circle passes over the first at the upper point and under it at the
lower point, so that the two circles are linked. -/
noncomputable def hopfNeg : PlaneDiagram 2 where
  toFun := PlaneCurve.crossedCircles
  contDiff' := PlaneCurve.contDiff_crossedCircles
  periodic' := PlaneCurve.periodic_crossedCircles
  deriv_ne_zero' := PlaneCurve.deriv_crossedCircles_ne_zero
  transversal' := PlaneCurve.transversal_crossedCircles
  no_triple' := PlaneCurve.no_triple_crossedCircles
  IsOver := PlaneCurve.crossedOver 1
  isOver_periodic' := PlaneCurve.crossedOver_periodic 1
  isOver_crossing' := PlaneCurve.crossedOver_crossing 1
  isOver_xor' := PlaneCurve.crossedOver_xor one_ne_zero

/-- The same two circles with the other choice at both crossings: the first circle passes over
the second at the upper point and under it at the lower point. -/
noncomputable def hopfPos : PlaneDiagram 2 where
  toFun := PlaneCurve.crossedCircles
  contDiff' := PlaneCurve.contDiff_crossedCircles
  periodic' := PlaneCurve.periodic_crossedCircles
  deriv_ne_zero' := PlaneCurve.deriv_crossedCircles_ne_zero
  transversal' := PlaneCurve.transversal_crossedCircles
  no_triple' := PlaneCurve.no_triple_crossedCircles
  IsOver := PlaneCurve.crossedOver (-1)
  isOver_periodic' := PlaneCurve.crossedOver_periodic (-1)
  isOver_crossing' := PlaneCurve.crossedOver_crossing (-1)
  isOver_xor' := PlaneCurve.crossedOver_xor (neg_ne_zero.2 one_ne_zero)

/-! ### Knot diagrams and the empty diagram -/

/-- There is exactly one diagram without components, the empty diagram. -/
theorem eq_of_zero (D D' : PlaneDiagram 0) : D = D' :=
  PlaneDiagram.ext (fun i => i.elim0) (fun i => i.elim0)

/-- On one circle, two parameters are the same point exactly when they differ by a multiple of
`2π`. -/
theorem sameParam_fin_one (i j : Fin 1) (s t : ℝ) :
    SameParam i j s t ↔ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  ⟨fun h => h.2, fun h => ⟨Subsingleton.elim i j, h⟩⟩

/-- A diagram with one component is a knot diagram and nothing more: a smooth closed curve `γ` of
period `2π` with nowhere vanishing velocity, whose only multiple points are transversal double
points, with one of the two branches chosen at each double point; and every such curve with such a
choice is the curve of a diagram with one component. -/
theorem exists_knotDiagram_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (over : ℝ → Prop) :
    (∃ D : PlaneDiagram 1, D 0 = γ ∧ D.IsOver 0 = over) ↔
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ t, deriv γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
        LinearIndependent ℝ ![deriv γ s, deriv γ t]) ∧
      (∀ s t u, γ s = γ t → γ t = γ u → (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        (∃ k : ℤ, t - u = k * (2 * Real.pi)) ∨ ∃ k : ℤ, s - u = k * (2 * Real.pi)) ∧
      (∀ t, over (t + 2 * Real.pi) ↔ over t) ∧
      (∀ s, over s → ∃ t, γ s = γ t ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ s t, γ s = γ t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) → (over s ↔ ¬ over t)) := by
  constructor
  · rintro ⟨D, rfl, rfl⟩
    refine ⟨D.contDiff 0, D.periodic 0, D.deriv_ne_zero 0, fun s t h hne => ?_,
      fun s t u h h' => ?_, D.isOver_periodic 0, fun s h => ?_, fun s t h hne => ?_⟩
    · exact D.transversal h fun h' => hne h'.2
    · rcases D.no_triple h h' with h1 | h1 | h1
      · exact Or.inl h1.2
      · exact Or.inr (Or.inl h1.2)
      · exact Or.inr (Or.inr h1.2)
    · obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact ⟨t, h1, fun h3 => h2 ⟨rfl, h3⟩⟩
    · exact D.isOver_xor h fun h' => hne h'.2
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨{ toFun := fun _ => γ
              contDiff' := fun _ => h1
              periodic' := fun _ => h2
              deriv_ne_zero' := fun _ => h3
              transversal' := fun i j s t h hne =>
                h4 s t h fun hk => hne ((sameParam_fin_one i j s t).2 hk)
              no_triple' := fun i j k s t u h h' => by
                simp only [sameParam_fin_one]
                exact h5 s t u h h'
              IsOver := fun _ => over
              isOver_periodic' := fun _ => h6
              isOver_crossing' := fun i s h => by
                obtain ⟨t, ht, hne⟩ := h7 s h
                exact ⟨i, t, ht, fun hk => hne hk.2⟩
              isOver_xor' := fun i j s t h hne =>
                h8 s t h fun hk => hne ((sameParam_fin_one i j s t).2 hk) }, rfl, rfl⟩

/-! ### Curves that carry no diagram -/

/-- Two circles that touch are not the curves of a diagram: their common point is not a
transversal double point. -/
theorem tangentCircles_not_diagram :
    ¬ ∃ D : PlaneDiagram 2, D.toFun = PlaneCurve.tangentCircles := by
  rintro ⟨D, hD⟩
  have e : ∀ i, D i = PlaneCurve.tangentCircles i := fun i => congrFun hD i
  have h := D.transversal (i := 0) (j := 1) (s := 0) (t := Real.pi)
    (by rw [e, e]; exact PlaneCurve.tangentCircles_tangent.1) (fun h => by simp [SameParam] at h)
  rw [e, e] at h
  exact PlaneCurve.tangentCircles_tangent.2 h

/-- The astroid is not the curve of a diagram: its velocity vanishes at its cusps. -/
theorem astroid_not_diagram : ¬ ∃ D : PlaneDiagram 1, D.toFun = PlaneCurve.astroidFamily := by
  rintro ⟨D, hD⟩
  have e : D 0 = PlaneCurve.astroid := congrFun hD 0
  have h := D.deriv_ne_zero 0 0
  rw [e] at h
  exact h PlaneCurve.deriv_astroid_zero

/-- Three circles through one point are not the curves of a diagram: the point is a triple
point. -/
theorem tripleCircles_not_diagram : ¬ ∃ D : PlaneDiagram 3, D.toFun = PlaneCurve.tripleCircles := by
  rintro ⟨D, hD⟩
  have e : ∀ i, D i = PlaneCurve.tripleCircles i := fun i => congrFun hD i
  obtain ⟨h0, h1, h2⟩ := PlaneCurve.tripleCircles_eq_zero
  have h := D.no_triple (i := 0) (j := 1) (k := 2) (s := Real.pi) (t := 0) (u := -(Real.pi / 2))
    (by rw [e, e, h0, h1]) (by rw [e, e, h1, h2])
  rcases h with h | h | h <;> exact absurd h.1 (by decide)

/-- A straight line is not the curve of a diagram: it is not closed. -/
theorem line_not_diagram : ¬ ∃ D : PlaneDiagram 1, ∀ t, D 0 t = !₂[t, 0] := by
  rintro ⟨D, hD⟩
  have h := D.periodic 0 0
  rw [hD, hD] at h
  have h0 : (0 : ℝ) + 2 * Real.pi = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  linarith [Real.pi_pos]

/-- The unit circle run through twice, `t ↦ (cos 2t, sin 2t)`, is not the curve of a diagram: the
two parameter points `0` and `π` of the circle have the same image and the same velocity. -/
theorem doubleCircle_not_diagram :
    ¬ ∃ D : PlaneDiagram 1, ∀ t, D 0 t = !₂[Real.cos (2 * t), Real.sin (2 * t)] := by
  rintro ⟨D, hD⟩
  have hper : ∀ t, D 0 (t + Real.pi) = D 0 t := fun t => by
    rw [hD, hD, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hne : ¬ SameParam (0 : Fin 1) 0 0 Real.pi := by
    rintro ⟨-, k, hk⟩
    have h1 : (k : ℝ) * 2 = -1 := by
      have := Real.pi_pos
      have h2 : Real.pi * ((k : ℝ) * 2 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 this.ne'
      · linarith
    have h2 : ((k * 2 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; exact h1
    have h3 : k * 2 = -1 := by exact_mod_cast h2
    omega
  have h := D.transversal (i := 0) (j := 0) (s := 0) (t := Real.pi)
    (by rw [← hper 0, zero_add]) hne
  have hd : deriv (D 0) Real.pi = deriv (D 0) 0 := by
    have h1 : (fun x => D 0 (x + Real.pi)) = D 0 := funext hper
    have h2 := deriv_comp_add_const (D 0) Real.pi 0
    rw [h1, zero_add] at h2
    exact h2.symm
  rw [hd, LinearIndependent.pair_iff] at h
  have := (h 1 (-1) (by simp)).1
  exact one_ne_zero this

/-- A closed curve without double points and with nowhere vanishing velocity that is only once
continuously differentiable is not the curve of a diagram: smooth means infinitely
differentiable. -/
theorem roughPlaneCurve_not_diagram :
    ¬ ∃ D : PlaneDiagram 1, ∀ t, D 0 t = !₂[Real.cos t, Real.sin t + Real.sin t * |Real.sin t|] := by
  rintro ⟨D, hD⟩
  have h : D 0 = roughPlaneCurve := funext hD
  exact not_contDiff_roughPlaneCurve (h ▸ D.contDiff 0)

/-- Smooth does not mean analytic: the oval `t ↦ (cos t, sin t + expNegInvGlue (sin t))`, whose
lower half is the lower half of the unit circle and whose upper half is not, is the curve of a
diagram. -/
theorem exists_diagram_flatOval :
    ∃ D : PlaneDiagram 1, ∀ t, D 0 t = !₂[Real.cos t, Real.sin t + expNegInvGlue (Real.sin t)] := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t => !₂[Real.cos t, Real.sin t + expNegInvGlue (Real.sin t)]
  have hg : deriv expNegInvGlue 0 = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
      show expNegInvGlue 0 ≤ expNegInvGlue x
      rw [expNegInvGlue.zero]
      exact expNegInvGlue.nonneg x)
  have hsmooth : ContDiff ℝ ∞ γ := by
    refine contDiff_piLp' (p := 2) fun i => ?_
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin.add (expNegInvGlue.contDiff.comp Real.contDiff_sin)
  have hinj : ∀ (i j : Fin 1) s t, γ s = γ t → SameParam i j s t := fun i j s t h => by
    have hmono : StrictMono fun x => x + expNegInvGlue x :=
      strictMono_id.add_monotone expNegInvGlue.monotone
    have h2 := hmono.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h) h2)
    exact ⟨Subsingleton.elim _ _, k, by linarith⟩
  have hd : ∀ t, deriv γ t ≠ 0 := by
    intro t h
    have hd : HasDerivAt γ (deriv γ t) t := ((hsmooth.differentiable (by simp)) t).hasDerivAt
    rw [h] at hd
    have hx : HasDerivAt (fun u => γ u 0) 0 t :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivAt t hd
    have hy : HasDerivAt (fun u => γ u 1) 0 t :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivAt t hd
    have hsin : Real.sin t = 0 := by linarith [hx.unique (Real.hasDerivAt_cos t)]
    have hg' : HasDerivAt expNegInvGlue 0 (Real.sin t) := by
      have e : HasDerivAt expNegInvGlue (deriv expNegInvGlue 0) 0 :=
        ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) 0).hasDerivAt
      rw [hsin]
      rwa [hg] at e
    have hc : Real.cos t = 0 := by
      simpa using (hy.unique ((Real.hasDerivAt_sin t).add
        (hg'.comp t (Real.hasDerivAt_sin t)))).symm
    have h1 := Real.sin_sq_add_cos_sq t
    rw [hsin, hc] at h1
    norm_num at h1
  exact ⟨{ toFun := fun _ => γ
           contDiff' := fun _ => hsmooth
           periodic' := fun _ t => by simp [γ]
           deriv_ne_zero' := fun _ => hd
           transversal' := fun i j s t h hne => absurd (hinj i j s t h) hne
           no_triple' := fun i j _ s t _ h _ => Or.inl (hinj i j s t h)
           IsOver := fun _ _ => False
           isOver_periodic' := fun _ _ => Iff.rfl
           isOver_crossing' := fun _ _ h => h.elim
           isOver_xor' := fun i j s t h hne => absurd (hinj i j s t h) hne }, fun _ => rfl⟩

/-- The circles in a row carry exactly one diagram: where there is no crossing, there is nothing
to choose. -/
theorem eq_circlesDiagram (D : PlaneDiagram n) (hD : D.toFun = PlaneCurve.circles n) :
    D = circlesDiagram n := by
  have e : ∀ i t, D i t = PlaneCurve.circles n i t := fun i t => congrFun (congrFun hD i) t
  refine PlaneDiagram.ext e fun i t => ⟨fun h => ?_, fun h => h.elim⟩
  obtain ⟨j, u, h1, h2⟩ := D.isOver_crossing h
  rw [e, e] at h1
  exact h2 (PlaneCurve.circles_injective n i j t u h1)

/-- The two diagrams on the figure eight are different. -/
theorem curl_ne_curlNeg : curl ≠ curlNeg := by
  intro h
  have h1 : curl.IsOver 0 (Real.pi / 2) := Real.sin_pi_div_two
  rw [h] at h1
  have h2 : Real.sin (Real.pi / 2) = -1 := h1
  rw [Real.sin_pi_div_two] at h2
  norm_num at h2

/-- The figure eight carries exactly two diagrams, one for each choice of the upper branch at its
double point. -/
theorem eq_curl_or_eq_curlNeg (D : PlaneDiagram 1) (hD : D.toFun = PlaneCurve.eightFamily) :
    D = curl ∨ D = curlNeg := by
  have e : ∀ i t, D i t = PlaneCurve.eightFamily i t := fun i t => congrFun (congrFun hD i) t
  have key : ∀ i j s t, Real.sin s = 1 → Real.sin t = -1 → (D.IsOver i s ↔ ¬ D.IsOver j t) := by
    intro i j s t hs ht
    have hcs := PlaneCurve.cos_eq_zero_of_sin (Or.inl rfl) hs
    have hct := PlaneCurve.cos_eq_zero_of_sin (Or.inr rfl) ht
    refine D.isOver_xor ?_ ?_
    · rw [e, e]
      exact PlaneCurve.eight_eq_iff.2 (Or.inr ⟨hcs, hct, by rw [hs, ht]⟩)
    · rintro ⟨-, k, hk⟩
      have h1 : s = t + k * (2 * Real.pi) := by linarith
      rw [h1, Real.sin_add_int_mul_two_pi, ht] at hs
      norm_num at hs
  have hsin : ∀ i s, D.IsOver i s → Real.sin s = 1 ∨ Real.sin s = -1 := by
    intro i s h
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
    rw [e, e] at h1
    exact PlaneCurve.sin_eq_one_or_neg_one (PlaneCurve.eightFamily_double h1 h2).1
  have hneg : Real.sin (-(Real.pi / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
  by_cases h0 : D.IsOver 0 (Real.pi / 2)
  · refine Or.inl (PlaneDiagram.ext e fun i t => ⟨fun h => ?_, fun h => ?_⟩)
    · rcases hsin i t h with h1 | h1
      · exact h1
      · exact absurd h ((key 0 i _ t Real.sin_pi_div_two h1).1 h0)
    · exact not_not.1 fun hn => hn ((key i 0 t _ h hneg).2 fun h2 =>
        (key 0 0 _ _ Real.sin_pi_div_two hneg).1 h0 h2)
  · refine Or.inr (PlaneDiagram.ext e fun i t => ⟨fun h => ?_, fun h => ?_⟩)
    · rcases hsin i t h with h1 | h1
      · exact absurd h fun h2 => h0 (not_not.1 fun hn =>
          (key i 0 t _ h1 hneg).1 h2 ((key 0 0 _ _ Real.sin_pi_div_two hneg).2.mt hn |> not_not.1))
      · exact h1
    · exact not_not.1 fun hn => h0 ((key 0 i _ t Real.sin_pi_div_two h).2 hn)

/-! ### Crossings and their number -/

/-- The circles in a row have no crossing. -/
theorem crossings_circlesDiagram (n : ℕ) : (circlesDiagram n).crossings = ∅ :=
  (crossings_eq_empty_iff _).2 fun i j s t h => PlaneCurve.circles_injective n i j s t h

/-- The only crossing of the figure eight is the origin. -/
theorem crossings_curl : curl.crossings = {0} :=
  Set.ext fun p => PlaneCurve.eightFamily_double_iff p

/-- The crossings do not depend on the choice of the overcrossings. -/
theorem crossings_curlNeg : curlNeg.crossings = {0} :=
  Set.ext fun p => PlaneCurve.eightFamily_double_iff p

/-- A diagram has finitely many crossings, so that their number is not a default value. -/
theorem crossings_finite (D : PlaneDiagram n) : D.crossings.Finite :=
  D.finite_crossings

/-- The circles in a row have crossing number zero. -/
theorem crossingNumber_circlesDiagram (n : ℕ) : (circlesDiagram n).crossingNumber = 0 := by
  rw [crossingNumber, crossings_circlesDiagram, Set.ncard_empty]

/-- The figure eight has one crossing. -/
theorem crossingNumber_curl : curl.crossingNumber = 1 := by
  rw [crossingNumber, crossings_curl, Set.ncard_singleton]

/-- A diagram has crossing number zero exactly when its curves are simple and pairwise
disjoint. -/
theorem crossingNumber_eq_zero_iff_injective (D : PlaneDiagram n) :
    D.crossingNumber = 0 ↔ ∀ i j s t, D i s = D j t → SameParam i j s t :=
  (crossingNumber_eq_zero_iff D).trans (crossings_eq_empty_iff D)

/-- Through a crossing pass exactly two branches, one over and one under: every parameter point
that lies over the crossing is one of these two.  So the image of a diagram has four ends at a
crossing. -/
theorem exists_two_branches (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) :
    ∃ i j s t, D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
      ∀ k u, D k u = p → SameParam k i u s ∨ SameParam k j u t := by
  obtain ⟨i, j, s, t, h1, h2, hne, ho, hu⟩ := D.exists_over_of_mem_crossings hp
  exact ⟨i, j, s, t, h1, h2, hne, ho, hu, fun k u hk =>
    D.sameParam_or_sameParam (h1.trans h2.symm) (hk.trans h1.symm) hne⟩

/-- The crossings of two different curves `i`, `j` of a diagram are of two kinds: those where the
curve `i` passes over the curve `j`, and those where the curve `j` passes over the curve `i`. -/
theorem crossings_inter_range_eq_union (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) :
    D.crossings ∩ (Set.range (D i) ∩ Set.range (D j)) =
      {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s} ∪
        {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver j t} := by
  have hne : ∀ s t, ¬ SameParam i j s t := fun s t h => hij h.1
  ext p
  constructor
  · rintro ⟨-, ⟨s, hs⟩, ⟨t, ht⟩⟩
    by_cases ho : D.IsOver i s
    · exact Or.inl ⟨s, t, hs, ht, ho⟩
    · refine Or.inr ⟨s, t, hs, ht, ?_⟩
      by_contra hj
      exact ho ((D.isOver_xor (hs.trans ht.symm) (hne s t)).2 hj)
  · rintro (⟨s, t, hs, ht, -⟩ | ⟨s, t, hs, ht, -⟩) <;>
      exact ⟨⟨i, j, s, t, hs, ht, hne s t⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩

/-- No crossing of two different curves is of both kinds. -/
theorem disjoint_over_under (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}
      {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver j t} := by
  have hne : ∀ s t, ¬ SameParam i j s t := fun s t h => hij h.1
  rw [Set.disjoint_left]
  rintro p ⟨s, t, hs, ht, ho⟩ ⟨s', t', hs', ht', ho'⟩
  have htt : SameParam j j t t' := by
    rcases D.no_triple (ht.trans hs.symm) (hs.trans ht'.symm) with h | h | h
    · exact absurd h.1 (Ne.symm hij)
    · exact absurd h.1 hij
    · exact h
  exact (D.isOver_xor (hs.trans ht.symm) (hne s t)).1 ho ((D.over_iff_of_sameParam htt).2 ho')

/-! ### The sign of a crossing and the writhe -/

/-- The velocity of the upper branch of `curl` at its crossing points down and to the left. -/
theorem deriv_curl_over : deriv (curl 0) (Real.pi / 2) = !₂[-1, -2] := by
  refine PlaneCurve.vec_ext ?_ ?_
  · show deriv PlaneCurve.eight (Real.pi / 2) 0 = -1
    rw [PlaneCurve.deriv_eight_apply_zero, Real.sin_pi_div_two]
  · show deriv PlaneCurve.eight (Real.pi / 2) 1 = -2
    have h : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [PlaneCurve.deriv_eight_apply_one, h, Real.cos_pi]
    norm_num

/-- The velocity of the lower branch of `curl` at its crossing points down and to the right: it
points to the left of the velocity of the upper branch. -/
theorem deriv_curl_under : deriv (curl 0) (3 * Real.pi / 2) = !₂[1, -2] := by
  have hs : Real.sin (3 * Real.pi / 2) = -1 := by
    have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
  refine PlaneCurve.vec_ext ?_ ?_
  · show deriv PlaneCurve.eight (3 * Real.pi / 2) 0 = 1
    rw [PlaneCurve.deriv_eight_apply_zero, hs]
    norm_num
  · show deriv PlaneCurve.eight (3 * Real.pi / 2) 1 = -2
    have h : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
    rw [PlaneCurve.deriv_eight_apply_one, h, Real.cos_add_two_pi, Real.cos_pi]
    norm_num

/-- The crossing of `curl` is positive. -/
theorem localWrithe_curl : curl.localWrithe 0 = 1 := by
  unfold localWrithe
  rw [if_pos]
  exact (PlaneCurve.eightFamily_pos_iff (Or.inl rfl) 0).2 ⟨rfl, rfl⟩

/-- The crossing of `curlNeg` is negative. -/
theorem localWrithe_curlNeg : curlNeg.localWrithe 0 = -1 := by
  unfold localWrithe
  split_ifs with h1 h2
  · have h3 := ((PlaneCurve.eightFamily_pos_iff (Or.inr rfl) 0).1 h1).2
    norm_num at h3
  · rfl
  · exact absurd ((PlaneCurve.eightFamily_neg_iff (Or.inr rfl) 0).2 ⟨rfl, rfl⟩) h2

/-- The local writhe vanishes away from the crossing. -/
theorem localWrithe_curl_of_ne {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    curl.localWrithe p = 0 :=
  localWrithe_eq_zero _ (by rw [crossings_curl]; exact hp)

/-- The local writhe at a crossing is `1` or `-1`, and it is `0` at every other point. -/
theorem localWrithe_mem (D : PlaneDiagram n) (p : EuclideanSpace ℝ (Fin 2)) :
    (p ∈ D.crossings ∧ (D.localWrithe p = 1 ∨ D.localWrithe p = -1)) ∨
      (p ∉ D.crossings ∧ D.localWrithe p = 0) := by
  by_cases hp : p ∈ D.crossings
  · exact Or.inl ⟨hp, localWrithe_eq_one_or_neg_one D hp⟩
  · exact Or.inr ⟨hp, localWrithe_eq_zero D hp⟩

/-- The circles in a row have writhe zero. -/
theorem writhe_circlesDiagram (n : ℕ) : (circlesDiagram n).writhe = 0 :=
  writhe_eq_zero_of_crossings_eq_empty _ (crossings_circlesDiagram n)

/-- The writhe of `curl` is `1`. -/
theorem writhe_curl : curl.writhe = 1 := by
  rw [writhe, crossings_curl, finsum_mem_singleton, localWrithe_curl]

/-- The writhe of `curlNeg` is `-1`. -/
theorem writhe_curlNeg : curlNeg.writhe = -1 := by
  rw [writhe, crossings_curlNeg, finsum_mem_singleton, localWrithe_curlNeg]

/-- The writhe is the number of positive crossings minus the number of negative crossings. -/
theorem writhe_eq_pos_sub_neg (D : PlaneDiagram n) :
    D.writhe = ({p ∈ D.crossings | D.localWrithe p = 1}.ncard : ℤ) -
      ({p ∈ D.crossings | D.localWrithe p = -1}.ncard : ℤ) :=
  writhe_eq_sub D

/-- The writhe is bounded by the number of crossings and has the same parity. -/
theorem writhe_bound_and_parity (D : PlaneDiagram n) :
    |D.writhe| ≤ D.crossingNumber ∧ D.writhe % 2 = (D.crossingNumber : ℤ) % 2 :=
  ⟨abs_writhe_le_crossingNumber D, writhe_emod_two D⟩

/-! ### The mirror image -/

/-- The mirror image of `curl` is `curlNeg`. -/
theorem mirror_curl : curl.mirror = curlNeg := by
  refine PlaneDiagram.ext (fun _ _ => rfl) fun i t => ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨j, u, h1, h2⟩, h3⟩
    rcases PlaneCurve.sin_eq_one_or_neg_one (PlaneCurve.eightFamily_double h1 h2).1 with h4 | h4
    · exact absurd h4 h3
    · exact h4
  · refine ⟨PlaneCurve.eightFamily_over_crossing (Or.inr rfl) i t h, fun h1 => ?_⟩
    have h2 : Real.sin t = -1 := h
    have h3 : Real.sin t = 1 := h1
    rw [h2] at h3
    norm_num at h3

/-- A diagram without crossings is its own mirror image. -/
theorem mirror_circlesDiagram (n : ℕ) : (circlesDiagram n).mirror = circlesDiagram n :=
  eq_circlesDiagram _ rfl

/-- The mirror image has the same curves and the same crossings, with all signs changed; taking
it twice gives the diagram back. -/
theorem mirror_properties (D : PlaneDiagram n) :
    (∀ i t, D.mirror i t = D i t) ∧ D.mirror.crossings = D.crossings ∧
      (∀ p, D.mirror.localWrithe p = -D.localWrithe p) ∧ D.mirror.writhe = -D.writhe ∧
      D.mirror.mirror = D :=
  ⟨fun _ _ => rfl, crossings_mirror D, localWrithe_mirror D, writhe_mirror D, mirror_mirror D⟩

/-- At a crossing, the upper branch of the mirror image is the lower branch of the diagram. -/
theorem mirror_isOver_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) : D.mirror.IsOver i s ↔ D.IsOver j t := by
  have h1 := D.isOver_xor h hne
  constructor
  · rintro ⟨-, h2⟩
    exact not_not.1 fun h3 => h2 (h1.2 h3)
  · intro h2
    exact ⟨⟨j, t, h, hne⟩, fun h3 => h1.1 h3 h2⟩

/-! ### Relabelling the components -/

/-- The `j`-th component of `D.reindex σ` is the `σ j`-th component of `D`. -/
theorem reindex_apply (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) :
    D.reindex σ j t = D (σ j) t := rfl

/-- Relabelling by the cyclic permutation `i ↦ i + 1` of three circles in a row: the component
with the label `0` is the circle with centre `(3, 0)`, which starts at the point `(4, 0)`. -/
theorem reindex_circlesDiagram : (circlesDiagram 3).reindex (finRotate 3) 0 0 = !₂[4, 0] := by
  refine PlaneCurve.vec_ext ?_ ?_
  · show 3 * (((finRotate 3 0 : Fin 3) : ℕ) : ℝ) + Real.cos 0 = 4
    rw [Real.cos_zero, show finRotate 3 (0 : Fin 3) = 1 from by decide]
    norm_num
  · show 0 + Real.sin 0 = 0
    rw [Real.sin_zero, add_zero]

/-- Relabelling by the identity changes nothing, and relabelling twice is relabelling by the
product. -/
theorem reindex_one_and_mul (D : PlaneDiagram n) (σ τ : Equiv.Perm (Fin n)) :
    D.reindex 1 = D ∧ (D.reindex σ).reindex τ = D.reindex (σ * τ) :=
  ⟨PlaneDiagram.ext (fun _ _ => rfl) fun _ _ => Iff.rfl,
    PlaneDiagram.ext (fun _ _ => rfl) fun _ _ => Iff.rfl⟩

/-- Relabelling changes neither the crossings, nor their signs, nor the writhe. -/
theorem reindex_invariants (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).crossings = D.crossings ∧
      (∀ p, (D.reindex σ).localWrithe p = D.localWrithe p) ∧ (D.reindex σ).writhe = D.writhe :=
  ⟨crossings_reindex D σ, localWrithe_reindex D σ, writhe_reindex D σ⟩

/-! ### Reversing components -/

/-- A component with `ε i = true` is run through backwards, the others are not changed. -/
theorem reorient_apply_cases (D : PlaneDiagram n) (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    D.reorient ε i t = if ε i = true then D i (-t) else D i t := by
  show D i (flipParam (ε i) t) = _
  cases ε i <;> simp [flipParam]

/-- The unit circle run through backwards is at the point `(0, -1)` at the parameter `π / 2`. -/
theorem reorient_circlesDiagram :
    (circlesDiagram 1).reorient (fun _ => true) 0 (Real.pi / 2) = !₂[0, -1] := by
  refine PlaneCurve.vec_ext ?_ ?_
  · show 3 * (((0 : Fin 1) : ℕ) : ℝ) + Real.cos (-(Real.pi / 2)) = 0
    rw [Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  · show 0 + Real.sin (-(Real.pi / 2)) = -1
    rw [Real.sin_neg, Real.sin_pi_div_two]
    norm_num

/-- Reversing no component changes nothing, and reversing the same components twice gives the
diagram back. -/
theorem reorient_false_and_twice (D : PlaneDiagram n) (ε : Fin n → Bool) :
    D.reorient (fun _ => false) = D ∧ (D.reorient ε).reorient ε = D :=
  ⟨PlaneDiagram.ext (fun _ _ => rfl) fun _ _ => Iff.rfl, reorient_reorient D ε⟩

/-- Reversing components twice, with any two choices of the components: in the end a component is
reversed exactly when one of the two reversals reverses it and the other does not. -/
theorem reorient_twice_xor (D : PlaneDiagram n) (ε δ : Fin n → Bool) :
    (D.reorient δ).reorient ε = D.reorient fun i => xor (ε i) (δ i) :=
  D.reorient_reorient_xor ε δ

/-- Reversing components does not change the crossings; it changes the sign of a crossing
exactly when one of its two branches is reversed and the other is not. -/
theorem reorient_crossings_and_signs (D : PlaneDiagram n) (ε : Fin n → Bool) :
    (D.reorient ε).crossings = D.crossings ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        (D.reorient ε).localWrithe (D i s) =
          (if ε i = ε j then 1 else -1) * D.localWrithe (D i s) :=
  ⟨crossings_reorient D ε, fun _ _ _ _ h hne => localWrithe_reorient D ε h hne⟩

/-- The writhe of a knot diagram does not depend on the direction of the knot. -/
theorem writhe_reorient_curl (ε : Fin 1 → Bool) : (curl.reorient ε).writhe = 1 := by
  rw [writhe_reorient_of_knot, writhe_curl]

/-- The reverse of a diagram runs through every component backwards. -/
theorem reverse_apply (D : PlaneDiagram n) (i : Fin n) (t : ℝ) : D.reverse i t = D i (-t) := rfl

/-- The reversed unit circle is at the point `(0, -1)` at the parameter `π / 2`. -/
theorem reverse_circlesDiagram : (circlesDiagram 1).reverse 0 (Real.pi / 2) = !₂[0, -1] :=
  reorient_circlesDiagram

/-- Reversing all components changes neither the signs of the crossings nor the writhe, and
reversing twice gives the diagram back. -/
theorem reverse_invariants (D : PlaneDiagram n) :
    (∀ p, D.reverse.localWrithe p = D.localWrithe p) ∧ D.reverse.writhe = D.writhe ∧
      D.reverse.reverse = D :=
  ⟨localWrithe_reverse D, writhe_reverse D, reverse_reverse D⟩

/-! ### Two linked circles -/

/-- The two crossing points of the linked circles are different. -/
theorem upper_ne_lower :
    (!₂[1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1 / 2, -(Real.sqrt 3 / 2)] := by
  intro h
  have h1 : Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2) :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  have h2 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- The linked circles cross at the points `(1/2, √3/2)` and `(1/2, -√3/2)`. -/
theorem crossings_hopfNeg :
    hopfNeg.crossings = {!₂[1 / 2, Real.sqrt 3 / 2], !₂[1 / 2, -(Real.sqrt 3 / 2)]} :=
  Set.ext fun p => PlaneCurve.crossedCircles_double_iff p

/-- The crossings do not depend on the choice of the overcrossings. -/
theorem crossings_hopfPos :
    hopfPos.crossings = {!₂[1 / 2, Real.sqrt 3 / 2], !₂[1 / 2, -(Real.sqrt 3 / 2)]} :=
  Set.ext fun p => PlaneCurve.crossedCircles_double_iff p

/-- The linked circles have two crossings. -/
theorem crossingNumber_hopfNeg : hopfNeg.crossingNumber = 2 := by
  rw [crossingNumber, crossings_hopfNeg]
  exact Set.ncard_pair upper_ne_lower

/-- On the two crossing circles, with the overcrossings chosen by the sign of `σ`, every crossing
has the sign opposite to the sign of `σ`. -/
theorem localWrithe_crossedCircles {D : PlaneDiagram 2} {σ : ℝ}
    (hD : D.toFun = PlaneCurve.crossedCircles)
    (ho : ∀ i s, D.IsOver i s ↔ PlaneCurve.crossedOver σ i s) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) : D.localWrithe p = if 0 < σ then -1 else 1 := by
  have e : ∀ i, D i = PlaneCurve.crossedCircles i := fun i => congrFun hD i
  obtain ⟨i, j, s, t, rfl, h2, hne, hover, -⟩ := D.exists_over_of_mem_crossings hp
  have h : D i s = D j t := h2.symm
  have h' : PlaneCurve.crossedCircles i s = PlaneCurve.crossedCircles j t := by rw [← e, ← e, h]
  have hdet : planeDet (deriv (D i) s) (deriv (D j) t) =
      -(Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) := by
    rw [e, e]
    exact PlaneCurve.det_deriv_crossedCircles h' hne
  have hpos := ((ho i s).1 hover).2
  rw [D.localWrithe_of_over h hne hover, hdet]
  by_cases hσ : 0 < σ
  · have h3 : 0 < Real.sin s * (2 * ((i : ℕ) : ℝ) - 1) := by
      by_contra h4
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hσ.le (not_lt.1 h4)))
    rw [if_pos hσ, if_neg (by linarith)]
  · have h3 : Real.sin s * (2 * ((i : ℕ) : ℝ) - 1) < 0 := by
      by_contra h4
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hσ) (not_lt.1 h4)))
    rw [if_neg hσ, if_pos (by linarith)]

/-- Both crossings of the linked circles `hopfNeg` are negative. -/
theorem localWrithe_hopfNeg :
    hopfNeg.localWrithe !₂[1 / 2, Real.sqrt 3 / 2] = -1 ∧
      hopfNeg.localWrithe !₂[1 / 2, -(Real.sqrt 3 / 2)] = -1 := by
  have key : ∀ p ∈ hopfNeg.crossings, hopfNeg.localWrithe p = -1 := fun p hp => by
    rw [localWrithe_crossedCircles (σ := 1) rfl (fun _ _ => Iff.rfl) hp, if_pos one_pos]
  rw [crossings_hopfNeg] at key
  exact ⟨key _ (Set.mem_insert _ _), key _ (Set.mem_insert_of_mem _ rfl)⟩

/-- Both crossings of the linked circles `hopfPos` are positive. -/
theorem localWrithe_hopfPos :
    hopfPos.localWrithe !₂[1 / 2, Real.sqrt 3 / 2] = 1 ∧
      hopfPos.localWrithe !₂[1 / 2, -(Real.sqrt 3 / 2)] = 1 := by
  have key : ∀ p ∈ hopfPos.crossings, hopfPos.localWrithe p = 1 := fun p hp => by
    rw [localWrithe_crossedCircles (σ := -1) rfl (fun _ _ => Iff.rfl) hp, if_neg (by norm_num)]
  rw [crossings_hopfPos] at key
  exact ⟨key _ (Set.mem_insert _ _), key _ (Set.mem_insert_of_mem _ rfl)⟩

/-- The writhe of the linked circles `hopfNeg` is `-2`. -/
theorem writhe_hopfNeg : hopfNeg.writhe = -2 := by
  rw [writhe, crossings_hopfNeg, finsum_mem_pair upper_ne_lower, localWrithe_hopfNeg.1,
    localWrithe_hopfNeg.2]
  rfl

/-- The writhe of the linked circles `hopfPos` is `2`. -/
theorem writhe_hopfPos : hopfPos.writhe = 2 := by
  rw [writhe, crossings_hopfPos, finsum_mem_pair upper_ne_lower, localWrithe_hopfPos.1,
    localWrithe_hopfPos.2]
  rfl

/-- The mirror image of `hopfNeg` is `hopfPos`. -/
theorem mirror_hopfNeg : hopfNeg.mirror = hopfPos := by
  refine PlaneDiagram.ext (fun _ _ => rfl) fun i s => ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨j, t, h1, h2⟩, h3⟩
    obtain ⟨-, -, -, hx, -⟩ := PlaneCurve.crossedCircles_double h1 h2
    have hne := PlaneCurve.sin_ne_zero_of_crossedCircles h1 h2
    have h4 : ¬ 0 < 1 * (Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) := fun h5 => h3 ⟨hx, h5⟩
    have h5 := lt_of_le_of_ne (not_lt.1 h4) (by rw [one_mul]; exact hne)
    exact ⟨hx, by linarith⟩
  · refine ⟨PlaneCurve.crossedOver_crossing (-1) i s h, fun h1 => ?_⟩
    have h2 : 0 < -1 * (Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) := h.2
    have h3 : 0 < 1 * (Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) := h1.2
    linarith

/-- For a link with two components the directions matter: reversing one of the two linked
circles changes the signs of both crossings, reversing both changes nothing. -/
theorem writhe_reorient_hopfNeg (ε : Fin 2 → Bool) :
    (hopfNeg.reorient ε).writhe = if ε 0 = ε 1 then -2 else 2 := by
  have key : ∀ p ∈ hopfNeg.crossings, (hopfNeg.reorient ε).localWrithe p =
      (if ε 0 = ε 1 then 1 else -1) * hopfNeg.localWrithe p := by
    rintro p ⟨i, j, s, t, rfl, h2, hne⟩
    have h : hopfNeg i s = hopfNeg j t := h2.symm
    have hij := (PlaneCurve.crossedCircles_double h hne).1
    rw [hopfNeg.localWrithe_reorient ε h hne]
    congr 1
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · by_cases h01 : ε 0 = ε 1
      · exact (if_pos h01.symm).trans (if_pos h01).symm
      · exact (if_neg fun h' => h01 h'.symm).trans (if_neg h01).symm
    · exact absurd rfl hij
  have key' := key
  rw [crossings_hopfNeg] at key'
  rw [writhe, crossings_reorient, crossings_hopfNeg, finsum_mem_pair upper_ne_lower,
    key' _ (Set.mem_insert _ _), key' _ (Set.mem_insert_of_mem _ rfl), localWrithe_hopfNeg.1,
    localWrithe_hopfNeg.2]
  split_ifs <;> rfl

/-- Reversing the second circle, or the first, turns the writhe `-2` of the linked circles into
`2`; the reverse diagram has writhe `-2` again. -/
theorem writhe_reorient_hopfNeg_cases :
    (hopfNeg.reorient ![false, true]).writhe = 2 ∧ (hopfNeg.reorient ![true, false]).writhe = 2 ∧
      hopfNeg.reverse.writhe = -2 :=
  ⟨(writhe_reorient_hopfNeg _).trans (if_neg (by decide)),
    (writhe_reorient_hopfNeg _).trans (if_neg (by decide)),
    (writhe_reorient_hopfNeg fun _ => true).trans (if_pos rfl)⟩

/-- Relabelling the two linked circles by the transposition: the component with the label `0` is
now the circle with centre `(1, 0)`, which starts at the point `(2, 0)`.  This is another diagram,
with the same writhe. -/
theorem reindex_swap_hopfNeg :
    hopfNeg.reindex (Equiv.swap 0 1) 0 0 = !₂[2, 0] ∧
      hopfNeg.reindex (Equiv.swap 0 1) ≠ hopfNeg ∧
      (hopfNeg.reindex (Equiv.swap 0 1)).writhe = -2 := by
  have h0 : hopfNeg.reindex (Equiv.swap 0 1) 0 0 = !₂[2, 0] := by
    refine PlaneCurve.vec_ext ?_ ?_
    · show (((Equiv.swap (0 : Fin 2) 1 0 : Fin 2) : ℕ) : ℝ) + Real.cos 0 = 2
      rw [Equiv.swap_apply_left, Real.cos_zero]
      norm_num
    · show 0 + Real.sin 0 = 0
      rw [Real.sin_zero, add_zero]
  refine ⟨h0, fun h => ?_, ?_⟩
  · rw [h] at h0
    have h1 : (((0 : Fin 2) : ℕ) : ℝ) + Real.cos 0 = 2 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h0
    rw [Real.cos_zero] at h1
    norm_num at h1
  · rw [writhe_reindex, writhe_hopfNeg]

/-! ### The trefoil -/

/-- The plane diagram of the trefoil is the curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t)`,
the projection of the trefoil curve of height `sin 3t`; its overcrossings are the points where
this height is `1`. -/
theorem trefoilPlane_apply_and_isOver (t : ℝ) :
    Example.trefoilPlane 0 t =
        !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t)] ∧
      (Example.trefoilPlane.IsOver 0 t ↔ Real.sin (3 * t) = 1) :=
  ⟨rfl, Iff.rfl⟩

/-- The plane diagram of the trefoil has three crossings. -/
theorem crossingNumber_trefoilPlane : Example.trefoilPlane.crossingNumber = 3 :=
  Example.trefoilPlane_crossingNumber

/-- Every crossing of the plane diagram of the trefoil is negative. -/
theorem localWrithe_trefoilPlane {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Example.trefoilPlane.crossings) : Example.trefoilPlane.localWrithe p = -1 := by
  obtain ⟨i, j, s, t, rfl, h2, hne, ho, hu⟩ := Example.trefoilPlane.exists_over_of_mem_crossings hp
  have hne' : ¬ ∃ k : ℤ, t - s = k * (2 * Real.pi) := fun ⟨k, hk⟩ =>
    hne ⟨Subsingleton.elim i j, -k, by push_cast; linarith⟩
  obtain ⟨h0, ⟨k, hk⟩, -, -⟩ := Example.trefoilPlaneCurve_double_point h2 hne'
  refine Example.trefoilPlane.localWrithe_eq_neg_one h2.symm ho hu ?_
  show planeDet (deriv Example.trefoilPlaneCurve s) (deriv Example.trefoilPlaneCurve t) < 0
  rw [Example.planeDet_deriv_trefoilPlaneCurve, TrefoilProjection.det_over_under h0 ho hk]
  norm_num

/-- The plane diagram of the trefoil has writhe `-3`, and its mirror image has writhe `3`. -/
theorem writhe_trefoilPlane :
    Example.trefoilPlane.writhe = -3 ∧ Example.trefoilPlane.mirror.writhe = 3 := by
  have h : Example.trefoilPlane.writhe = -3 := by
    rw [writhe_eq_sum, Finset.sum_congr rfl fun p hp =>
      localWrithe_trefoilPlane ((Set.Finite.mem_toFinset _).1 hp), Finset.sum_const,
      ← crossingNumber_eq_card, crossingNumber_trefoilPlane]
    rfl
  exact ⟨h, by rw [writhe_mirror, h]; rfl⟩

/-! ### The examples written out -/

/-- The `i`-th curve of `circlesDiagram n` is the unit circle with centre `(3 i, 0)`, run through
counterclockwise from the point `(3 i + 1, 0)`; no branch is chosen. -/
theorem circlesDiagram_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    circlesDiagram n i t = !₂[3 * ((i : ℕ) : ℝ) + Real.cos t, 0 + Real.sin t] ∧
      ¬ (circlesDiagram n).IsOver i t :=
  ⟨rfl, fun h => h⟩

/-- The curve of `curl` and of `curlNeg` is `t ↦ (cos t, sin 2t)`; the chosen branch is the one
through the parameters with `sin s = 1` for `curl` and with `sin s = -1` for `curlNeg`. -/
theorem curl_apply (s : ℝ) :
    curl 0 s = !₂[Real.cos s, Real.sin (2 * s)] ∧ curlNeg 0 s = !₂[Real.cos s, Real.sin (2 * s)] ∧
      (curl.IsOver 0 s ↔ Real.sin s = 1) ∧ (curlNeg.IsOver 0 s ↔ Real.sin s = -1) :=
  ⟨rfl, rfl, Iff.rfl, Iff.rfl⟩

/-- The curves of `hopfNeg` and of `hopfPos` are the unit circles with centres `(0, 0)` and
`(1, 0)`, both run through counterclockwise. -/
theorem hopfNeg_apply (i : Fin 2) (s : ℝ) :
    hopfNeg i s = !₂[((i : ℕ) : ℝ) + Real.cos s, 0 + Real.sin s] ∧ hopfPos i s = hopfNeg i s :=
  ⟨rfl, rfl⟩

/-- The upper crossing `(1/2, √3/2)` of the linked circles lies at the parameter `π / 3` of the
first circle and at the parameter `2π / 3` of the second.  In `hopfNeg` the second circle passes
over the first there, in `hopfPos` the first passes over the second. -/
theorem hopfNeg_isOver_upper :
    hopfNeg 0 (Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] ∧
      hopfNeg 1 (Real.pi - Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] ∧
      hopfNeg.IsOver 1 (Real.pi - Real.pi / 3) ∧ ¬ hopfNeg.IsOver 0 (Real.pi / 3) ∧
      hopfPos.IsOver 0 (Real.pi / 3) ∧ ¬ hopfPos.IsOver 1 (Real.pi - Real.pi / 3) := by
  have h0 : hopfNeg 0 (Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] := by
    refine PlaneCurve.vec_ext ?_ ?_
    · show (((0 : Fin 2) : ℕ) : ℝ) + Real.cos (Real.pi / 3) = 1 / 2
      rw [Real.cos_pi_div_three]
      norm_num
    · show 0 + Real.sin (Real.pi / 3) = Real.sqrt 3 / 2
      rw [Real.sin_pi_div_three, zero_add]
  have h1 : hopfNeg 1 (Real.pi - Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] := by
    refine PlaneCurve.vec_ext ?_ ?_
    · show (((1 : Fin 2) : ℕ) : ℝ) + Real.cos (Real.pi - Real.pi / 3) = 1 / 2
      rw [Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · show 0 + Real.sin (Real.pi - Real.pi / 3) = Real.sqrt 3 / 2
      rw [Real.sin_pi_sub, Real.sin_pi_div_three, zero_add]
  have hover : hopfNeg.IsOver 1 (Real.pi - Real.pi / 3) := by
    refine ⟨?_, ?_⟩
    · show (((1 : Fin 2) : ℕ) : ℝ) + Real.cos (Real.pi - Real.pi / 3) = 1 / 2
      rw [Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · show 0 < 1 * (Real.sin (Real.pi - Real.pi / 3) * (2 * (((1 : Fin 2) : ℕ) : ℝ) - 1))
      rw [Real.sin_pi_sub, Real.sin_pi_div_three]
      norm_num
  have hne : ¬ SameParam (0 : Fin 2) 1 (Real.pi / 3) (Real.pi - Real.pi / 3) := fun h =>
    absurd h.1 (by decide)
  have hx := hopfNeg.isOver_xor (h0.trans h1.symm) hne
  have hover' : hopfPos.IsOver 0 (Real.pi / 3) := by
    refine ⟨?_, ?_⟩
    · show (((0 : Fin 2) : ℕ) : ℝ) + Real.cos (Real.pi / 3) = 1 / 2
      rw [Real.cos_pi_div_three]
      norm_num
    · show 0 < -1 * (Real.sin (Real.pi / 3) * (2 * (((0 : Fin 2) : ℕ) : ℝ) - 1))
      rw [Real.sin_pi_div_three]
      norm_num
  have hx' := hopfPos.isOver_xor (i := 0) (j := 1) (h0.trans h1.symm) hne
  exact ⟨h0, h1, hover, fun h => hx.1 h hover, hover', hx'.1 hover'⟩

/-! ### The curves that carry no diagram, written out -/

/-- The unit circles with centres `(0, 0)` and `(2, 0)`, which touch at the point `(1, 0)`, are
not the curves of a diagram. -/
theorem tangentCircles_not_diagram_explicit :
    ¬ ∃ D : PlaneDiagram 2, ∀ i t, D i t = !₂[2 * ((i : ℕ) : ℝ) + Real.cos t, Real.sin t] := by
  rintro ⟨D, hD⟩
  refine tangentCircles_not_diagram ⟨D, funext fun i => funext fun t => ?_⟩
  rw [hD]
  show _ = !₂[2 * ((i : ℕ) : ℝ) + Real.cos t, 0 + Real.sin t]
  rw [zero_add]

/-- The astroid `t ↦ (cos³ t, sin³ t)`, a closed curve with four cusps, is not the curve of a
diagram. -/
theorem astroid_not_diagram_explicit :
    ¬ ∃ D : PlaneDiagram 1, ∀ t, D 0 t = !₂[Real.cos t ^ 3, Real.sin t ^ 3] := by
  rintro ⟨D, hD⟩
  refine astroid_not_diagram ⟨D, funext fun i => funext fun t => ?_⟩
  rw [Subsingleton.elim i 0, hD]
  rfl

/-- The unit circles with centres `(1, 0)`, `(-1, 0)` and `(0, 1)`, which all pass through the
origin, are not the curves of a diagram. -/
theorem tripleCircles_not_diagram_explicit :
    ¬ ∃ D : PlaneDiagram 3, ∀ t, D 0 t = !₂[1 + Real.cos t, Real.sin t] ∧
      D 1 t = !₂[-1 + Real.cos t, Real.sin t] ∧ D 2 t = !₂[Real.cos t, 1 + Real.sin t] := by
  rintro ⟨D, hD⟩
  refine tripleCircles_not_diagram ⟨D, funext fun i => funext fun t => ?_⟩
  fin_cases i
  · refine (hD t).1.trans ?_
    show _ = !₂[1 + Real.cos t, 0 + Real.sin t]
    rw [zero_add]
  · refine (hD t).2.1.trans ?_
    show _ = !₂[-1 + Real.cos t, 0 + Real.sin t]
    rw [zero_add]
  · refine (hD t).2.2.trans ?_
    show _ = !₂[0 + Real.cos t, 1 + Real.sin t]
    rw [zero_add]

/-- Reversing the single component `i`: that component is run through backwards and every other
component is kept. -/
theorem reorient_single (D : PlaneDiagram n) (i j : Fin n) (t : ℝ) :
    D.reorient (fun k => decide (k = i)) j t = if j = i then D i (-t) else D j t := by
  show D j (flipParam (decide (j = i)) t) = _
  by_cases h : j = i
  · subst h
    simp [flipParam]
  · simp [flipParam, h]

/-! ### The operations together -/

/-- The number of crossings is not changed by switching all crossings, by reversing all
components or by relabelling the components. -/
theorem crossingNumber_mirror_reverse_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    D.mirror.crossingNumber = D.crossingNumber ∧ D.reverse.crossingNumber = D.crossingNumber ∧
      (D.reindex σ).crossingNumber = D.crossingNumber :=
  ⟨crossingNumber_mirror D, crossingNumber_reorient D _, crossingNumber_reindex D σ⟩

/-- Switching all crossings and reversing all components commute. -/
theorem mirror_reverse (D : PlaneDiagram n) : D.reverse.mirror = D.mirror.reverse := by
  refine PlaneDiagram.ext (fun _ _ => rfl) fun i t => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, u, h1, h2⟩
    exact ⟨j, -u, h1, fun h3 => h2 ((sameParam_flipParam fun _ => true).1 h3)⟩
  · rintro ⟨j, u, h1, h2⟩
    refine ⟨j, -u, ?_, fun h3 => h2 ?_⟩
    · show D i (-t) = D j (- -u)
      rw [neg_neg]
      exact h1
    · have h4 := (sameParam_flipParam (i := i) (j := j) (s := t) (t := -u) fun _ => true).2 h3
      rwa [show flipParam true (-u) = u from neg_neg u] at h4

/-- Relabelling the components commutes with switching all crossings and with reversing all
components. -/
theorem reindex_mirror_and_reverse (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).mirror = D.mirror.reindex σ ∧ (D.reindex σ).reverse = D.reverse.reindex σ := by
  refine ⟨PlaneDiagram.ext (fun _ _ => rfl) fun j s => and_congr_left fun _ => ⟨?_, ?_⟩, rfl⟩
  · rintro ⟨k, t, h1, h2⟩
    exact ⟨σ k, t, h1, fun h3 => h2 (sameParam_of_apply h3)⟩
  · rintro ⟨k, t, h1, h2⟩
    refine ⟨σ.symm k, t, ?_, fun h3 => h2 ⟨?_, h3.2⟩⟩
    · show D (σ j) s = D (σ (σ.symm k)) t
      rw [Equiv.apply_symm_apply]
      exact h1
    · rw [h3.1, Equiv.apply_symm_apply]

/-- Relabelling by the inverse permutation undoes a relabelling. -/
theorem reindex_inv (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).reindex σ⁻¹ = D ∧ (D.reindex σ⁻¹).reindex σ = D := by
  refine ⟨?_, ?_⟩
  · rw [reindex_reindex, mul_inv_cancel, reindex_one]
  · rw [reindex_reindex, inv_mul_cancel, reindex_one]

/-- The crossing number counts the crossings of the given diagram, no minimum over diagrams being
taken, and it does not see the choice of the overcrossings: the second figure eight has one
crossing and the second pair of linked circles has two. -/
theorem crossingNumber_curlNeg_hopfPos :
    curlNeg.crossingNumber = 1 ∧ hopfPos.crossingNumber = 2 := by
  refine ⟨?_, ?_⟩
  · rw [crossingNumber, crossings_curlNeg, Set.ncard_singleton]
  · rw [crossingNumber, crossings_hopfPos]
    exact Set.ncard_pair upper_ne_lower

/-- The reverse of the linked circles `hopfNeg` has two crossings, and its mirror image is the
reverse of `hopfPos`. -/
theorem reverse_hopfNeg :
    hopfNeg.reverse.crossingNumber = 2 ∧ hopfNeg.reverse.mirror = hopfPos.reverse := by
  refine ⟨?_, ?_⟩
  · rw [(crossingNumber_mirror_reverse_reindex hopfNeg 1).2.1, crossingNumber_hopfNeg]
  · rw [mirror_reverse, mirror_hopfNeg]

/-- A diagram remembers the direction of its components: the reversed unit circle is another
diagram than the unit circle. -/
theorem reverse_circlesDiagram_ne : (circlesDiagram 1).reverse ≠ circlesDiagram 1 := by
  intro h
  have h1 := reverse_circlesDiagram
  rw [h] at h1
  have h2 : (0 : ℝ) + Real.sin (Real.pi / 2) = -1 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h1
  rw [Real.sin_pi_div_two] at h2
  norm_num at h2

/-- The mirror image of the diagram of the trefoil has three crossings and is another diagram:
its writhe is `3`, not `-3`. -/
theorem mirror_trefoilPlane :
    Example.trefoilPlane.mirror.crossingNumber = 3 ∧
      Example.trefoilPlane.mirror ≠ Example.trefoilPlane := by
  refine ⟨?_, fun h => ?_⟩
  · rw [crossingNumber_mirror, crossingNumber_trefoilPlane]
  · have h1 := writhe_trefoilPlane.2
    rw [h, writhe_trefoilPlane.1] at h1
    norm_num at h1

/-- The linked circles relabelled by the transposition and then reversed: the component with the
label `0` is the circle with centre `(1, 0)` run through backwards, which is at the point
`(1, -1)` at the parameter `π / 2`; the diagram still has two crossings. -/
theorem reverse_reindex_swap_hopfNeg :
    (hopfNeg.reindex (Equiv.swap 0 1)).reverse 0 (Real.pi / 2) = !₂[1, -1] ∧
      (hopfNeg.reindex (Equiv.swap 0 1)).reverse.crossingNumber = 2 := by
  refine ⟨?_, ?_⟩
  · refine PlaneCurve.vec_ext ?_ ?_
    · show (((Equiv.swap (0 : Fin 2) 1 0 : Fin 2) : ℕ) : ℝ) + Real.cos (-(Real.pi / 2)) = 1
      rw [Equiv.swap_apply_left, Real.cos_neg, Real.cos_pi_div_two]
      norm_num
    · show 0 + Real.sin (-(Real.pi / 2)) = -1
      rw [Real.sin_neg, Real.sin_pi_div_two, zero_add]
  · rw [(crossingNumber_mirror_reverse_reindex _ 1).2.1,
      (crossingNumber_mirror_reverse_reindex hopfNeg _).2.2, crossingNumber_hopfNeg]

/-! ### One free choice at every crossing -/

/-- The branch that passes over can be chosen freely at every crossing: for a diagram `D` and a
set `S` of points of the plane there is a diagram with the curves of `D` in which the other branch
passes over at the crossings in `S` and the same branch as in `D` at the crossings outside `S`. -/
theorem exists_changed_crossings (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ∃ D' : PlaneDiagram n, (∀ i t, D' i t = D i t) ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        (D'.IsOver i s ↔ (D.IsOver i s ↔ D i s ∉ S)) :=
  ⟨D.switch S, fun _ _ => rfl, fun i j s t h hne => by
    rw [switch_isOver_iff]
    exact and_iff_right (D.mem_crossings h hne)⟩

/-- There is no further choice: a diagram with the curves of `D` differs from `D` at the crossings
of exactly one set of crossings of `D`. -/
theorem existsUnique_changed_crossings (D D' : PlaneDiagram n) (h : ∀ i t, D' i t = D i t) :
    ∃! S, S ⊆ D.crossings ∧ ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D'.IsOver i s ↔ (D.IsOver i s ↔ D i s ∉ S)) := by
  obtain ⟨S, ⟨hS, hSD⟩, huniq⟩ := existsUnique_switch_eq h
  have key : ∀ T : Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        (D'.IsOver i s ↔ (D.IsOver i s ↔ D i s ∉ T))) → D.switch T = D' := by
    intro T hT
    refine ext (fun i t => (h i t).symm) fun i s => ?_
    rw [switch_isOver_iff]
    constructor
    · rintro ⟨hc, hiff⟩
      obtain ⟨j, t, hij, hne⟩ := D.apply_mem_crossings_iff.1 hc
      exact (hT i j s t hij hne).2 hiff
    · intro ho'
      obtain ⟨j, t, hij', hne⟩ := D'.isOver_crossing ho'
      have hij : D i s = D j t := (h i s).symm.trans (hij'.trans (h j t))
      exact ⟨D.mem_crossings hij hne, (hT i j s t hij hne).1 ho'⟩
  refine ⟨S, ⟨hS, fun i j s t hij hne => ?_⟩, fun T hT => huniq T ⟨hT.1, key T hT.2⟩⟩
  rw [← hSD, switch_isOver_iff]
  exact and_iff_right (D.mem_crossings hij hne)

/-- The curves of a diagram with `c` crossings carry exactly `2 ^ c` diagrams. -/
theorem ncard_diagrams_of_curves (D : PlaneDiagram n) :
    {D' : PlaneDiagram n | ∀ i t, D' i t = D i t}.ncard = 2 ^ D.crossingNumber :=
  D.ncard_setOf_apply_eq

/-- Changing one crossing of a diagram changes its writhe by two. -/
theorem exists_writhe_eq_sub_two (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) :
    ∃ D' : PlaneDiagram n, (∀ i t, D' i t = D i t) ∧
      (∀ i s, D i s ≠ p → (D'.IsOver i s ↔ D.IsOver i s)) ∧
      D'.writhe = D.writhe - 2 * D.localWrithe p ∧ (D'.writhe - D.writhe).natAbs = 2 := by
  refine ⟨D.switch {p}, fun _ _ => rfl, fun i s hne => D.switch_isOver_of_notMem hne,
    D.writhe_switch_singleton hp, ?_⟩
  rw [D.writhe_switch_singleton hp]
  rcases D.localWrithe_eq_one_or_neg_one hp with h | h <;> rw [h] <;> simp

/-- The figure eight carries exactly two diagrams, and the curve of the trefoil carries exactly
eight. -/
theorem ncard_diagrams_curl_and_trefoilPlane :
    {D' : PlaneDiagram 1 | ∀ i t, D' i t = curl i t}.ncard = 2 ∧
      {D' : PlaneDiagram 1 | ∀ i t, D' i t = Example.trefoilPlane i t}.ncard = 8 := by
  rw [ncard_diagrams_of_curves, ncard_diagrams_of_curves, crossingNumber_curl,
    crossingNumber_trefoilPlane]
  exact ⟨rfl, rfl⟩

end Diagram.PlaneDiagram.Sanity

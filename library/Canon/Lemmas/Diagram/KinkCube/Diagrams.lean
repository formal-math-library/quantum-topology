/-
The diagrams of the three links at the crossing of the kink.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.KinkCube.Curves
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# The diagrams of the three links at the crossing of the kink

The projection of the lifted figure-eight is a plane diagram of the code of the positive kink.  The
projections of the two other links have no crossings: they are diagrams of the codes without
crossings with one and with two loops.

## Main results

* `Diagram.KinkCube.crossPlane_isProjectionOf`, `Diagram.KinkCube.isMarking_crossPlane`.
* `Diagram.KinkCube.eq_crossPlane`: the knot has no other projection.
* `Diagram.KinkCube.exists_presents_oneKnot`, `Diagram.KinkCube.exists_presents_zeroLink`.
-/

open Set Real

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

/-- The plane diagram without crossings made of disjoint simple closed curves. -/
def PlaneDiagram.ofSimpleCurves {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2))
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hper : ∀ i, Function.Periodic (γ i) (2 * π))
    (hd : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → SameParam i j s t) : PlaneDiagram n where
  toFun := γ
  contDiff' := hγ
  periodic' := hper
  deriv_ne_zero' := hd
  transversal' i j s t h hne := absurd (hinj i j s t h) hne
  no_triple' i j _ s t _ h _ := Or.inl (hinj i j s t h)
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j s t h hne := absurd (hinj i j s t h) hne

/-- A diagram of disjoint simple closed curves has no crossings. -/
theorem PlaneDiagram.crossings_ofSimpleCurves {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2))
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hper : ∀ i, Function.Periodic (γ i) (2 * π))
    (hd : ∀ i t, deriv (γ i) t ≠ 0) (hinj : ∀ i j s t, γ i s = γ j t → SameParam i j s t) :
    (PlaneDiagram.ofSimpleCurves γ hγ hper hd hinj).crossings = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne (hinj i j s t (h1.trans h2.symm))

/-- The code without crossings with `k` loops is a code of a diagram of `k` disjoint simple closed
curves. -/
theorem PlaneDiagram.presents_unlink_ofSimpleCurves {n : ℕ}
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * π)) (hd : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → SameParam i j s t) (P : PD) (o : P.Orientation)
    (h0 : P.numCrossings = 0) (hl : P.loops = n) :
    P.Presents o (PlaneDiagram.ofSimpleCurves γ hγ hper hd hinj) := by
  have he : IsEmpty P.Crossing := by
    unfold PD.Crossing
    rw [h0]
    exact Fin.isEmpty
  have hdart : ∀ d : P.Dart, False := fun d => isEmptyElim d.1
  refine ⟨fun d => (hdart d).elim, fun d => (hdart d).elim, fun d => (hdart d).elim, fun c => isEmptyElim c,
    fun c => isEmptyElim c, fun c => isEmptyElim c, ?_, fun d => (hdart d).elim, ?_⟩
  · rw [PlaneDiagram.crossings_ofSimpleCurves]
    exact ⟨fun c _ => isEmptyElim c, fun c _ => isEmptyElim c, fun p hp => hp.elim⟩
  · rw [PlaneDiagram.crossings_ofSimpleCurves]
    simp [hl]

namespace KinkCube

open Example

/-- The projection of the lifted figure-eight. -/
def crossPlaneCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := vertProj (crossCurve t)

/-- The projected kink in coordinates. -/
theorem crossPlaneCurve_apply (t : ℝ) :
    crossPlaneCurve t = !₂[kinkU t, kinkU t * kinkQ t] := rfl

/-- Equal points of the projection are equal points of the figure-eight `(sin, sin cos)`. -/
theorem kinkCurve_eq_of_eq {s t : ℝ} (h : crossPlaneCurve s = crossPlaneCurve t) :
    kinkCurve s = kinkCurve t := by
  have hu : kinkU s = kinkU t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : kinkU s * kinkQ s = kinkU t * kinkQ t := congrFun (congrArg WithLp.ofLp h) 1
  have hs : sin s = sin t := by
    simp only [kinkU] at hu
    linarith
  refine (kinkCurve_eq_iff s t).2 ?_
  by_cases h0 : sin t = 0
  · exact Or.inr ⟨hs.trans h0, h0⟩
  · have hne : kinkU t ≠ 0 := mul_ne_zero two_ne_zero h0
    rw [hu] at h1
    exact Or.inl (exists_int_of_eq hu (mul_left_cancel₀ hne h1))

/-- The projection passes through the origin exactly at the zeros of the sine. -/
theorem crossPlaneCurve_eq_zero_iff (t : ℝ) : crossPlaneCurve t = 0 ↔ sin t = 0 := by
  constructor
  · intro h
    have hu : kinkU t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    simp only [kinkU] at hu
    linarith
  · intro h
    ext i
    fin_cases i <;> simp [crossPlaneCurve_apply, kinkU, h]

/-- At the zeros of the sine the rounded sign of the cosine is the cosine. -/
theorem kinkQ_eq_cos {t : ℝ} (h : sin t = 0) : kinkQ t = cos t := by
  rcases cos_eq_one_or_neg_one_of_sin_eq_zero h with hc | hc <;> rw [kinkQ, hc]
  · exact roundSign_of_pos (by norm_num) one_pos
  · exact roundSign_of_neg (by norm_num) (by norm_num)

/-- The velocity at the double point is twice that of the figure-eight `(sin, sin cos)`. -/
theorem deriv_crossPlaneCurve_of_sin_eq_zero {t : ℝ} (h : sin t = 0) :
    deriv crossPlaneCurve t = (2 : ℝ) • kinkVelocity t := by
  have hq := hasDerivAt_kinkQ_of_lt (τ := t) (by
    have := sin_sq_add_cos_sq t
    rw [h] at this
    linarith)
  ext i
  fin_cases i
  · exact (deriv_cross_apply_zero t).trans (by simp [kinkVelocity])
  · refine (deriv_cross_apply_one hq).trans ?_
    simp [kinkVelocity, kinkQ_eq_cos h, h]
    ring

/-- The plane diagram under the lifted figure-eight. -/
def crossPlane : PlaneDiagram 1 where
  toFun _ := crossPlaneCurve
  contDiff' _ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_kinkU
    · exact contDiff_kinkU.mul contDiff_kinkQ
  periodic' _ t := congrArg vertProj (periodic_crossCurve t)
  deriv_ne_zero' _ := deriv_vertProj_crossCurve_ne_zero
  transversal' i j s t h hne := by
    obtain ⟨hs, ht, hc, h1⟩ := kinkCurve_double_point (kinkCurve_eq_of_eq h)
      fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [deriv_crossPlaneCurve_of_sin_eq_zero hs, deriv_crossPlaneCurve_of_sin_eq_zero ht]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    have hdet := kinkVelocity_det hs ht hc
    rcases h1 with h1 | h1 <;> rw [h1] at hdet <;> intro h0 <;> linarith
  no_triple' i j k s t u h h' :=
    kinkPlane.no_triple (i := i) (j := j) (k := k) (kinkCurve_eq_of_eq h) (kinkCurve_eq_of_eq h')
  IsOver i t := kinkPlane.IsOver i t
  isOver_periodic' i t := kinkPlane.isOver_periodic i t
  isOver_crossing' i s h := by
    have hs : sin s = 0 := by
      have h3 := sin_sq_add_cos_sq s
      rw [show cos s = 1 from h] at h3
      nlinarith
    refine ⟨i, s + π, ?_, ?_⟩
    · rw [(crossPlaneCurve_eq_zero_iff s).2 hs, (crossPlaneCurve_eq_zero_iff _).2 (by simp [hs])]
    · rintro ⟨-, m, hm⟩
      have hcos : cos (s + π) = cos s := by
        rw [show s + π = s - (m : ℝ) * (2 * π) by linarith, cos_sub_int_mul_two_pi]
      rw [cos_add_pi, show cos s = 1 from h] at hcos
      norm_num at hcos
  isOver_xor' i j s t h hne := kinkPlane.isOver_xor (kinkCurve_eq_of_eq h) hne

/-- The curve of the diagram of the kink. -/
theorem crossPlane_apply (i : Fin 1) (t : ℝ) : crossPlane i t = crossPlaneCurve t := rfl

/-- The only crossing is the origin. -/
theorem crossPlane_crossings : crossPlane.crossings = {0} := by
  ext p
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨hs, -, -, -⟩ := kinkCurve_double_point (kinkCurve_eq_of_eq (h1.trans h2.symm))
      fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    rw [← h1]
    exact (crossPlaneCurve_eq_zero_iff s).2 hs
  · rintro rfl
    exact ⟨0, 0, 0, π, (crossPlaneCurve_eq_zero_iff 0).2 sin_zero,
      (crossPlaneCurve_eq_zero_iff π).2 sin_pi, not_sameParam_zero_pi 0 0⟩

/-- A point of the diagram is a crossing exactly at a zero of the sine. -/
theorem crossPlane_mem_crossings_iff (i : Fin 1) (t : ℝ) :
    crossPlane i t ∈ crossPlane.crossings ↔ sin t = 0 := by
  rw [crossPlane_crossings, mem_singleton_iff, crossPlane_apply, crossPlaneCurve_eq_zero_iff]

/-- The higher branch of the knot is the chosen one. -/
theorem crossPlane_isProjectionOf : crossPlane.IsProjectionOf crossKnot := by
  refine ⟨fun i t => rfl, fun i j s t h hne => ?_⟩
  obtain ⟨hs, ht, hc, h1⟩ := kinkCurve_double_point (kinkCurve_eq_of_eq h)
    fun hk => hne ⟨Subsingleton.elim i j, hk⟩
  show cos s = 1 ↔ crossCurve t 2 < crossCurve s 2
  rw [(crossCurve_apply s).2.2, (crossCurve_apply t).2.2, kinkQ_eq_cos hs, kinkQ_eq_cos ht,
    kinkU, kinkU, hs, ht, mul_zero, roundAbs_zero]
  constructor
  · intro h2
    linarith
  · intro h2
    rcases h1 with h1 | h1
    · exact h1
    · linarith

/-- The knot has no other projection. -/
theorem eq_crossPlane {D : PlaneDiagram 1} (h : D.IsProjectionOf crossKnot) : D = crossPlane := by
  have hD : ∀ i t, D i t = crossPlane i t := fun i t => (h.1 i t).trans
    (crossPlane_isProjectionOf.1 i t).symm
  refine PlaneDiagram.ext hD fun i t => ⟨fun ho => ?_, fun ho => ?_⟩
  · obtain ⟨j, u, hu, hne⟩ := D.isOver_crossing ho
    exact (crossPlane_isProjectionOf.2 i j t u (by rw [← hD, ← hD, hu]) hne).2
      ((h.2 i j t u hu hne).1 ho)
  · obtain ⟨j, u, hu, hne⟩ := crossPlane.isOver_crossing ho
    exact (h.2 i j t u (by rw [hD, hD, hu]) hne).2
      ((crossPlane_isProjectionOf.2 i j t u hu hne).1 ho)

/-- Between two passages through the origin the curve meets no crossing. -/
theorem crossPlane_not_mem_crossings (i : Fin 1) {x : ℝ} (hx : sin x = 0) :
    ∀ θ ∈ Ioo 0 π, crossPlane i (x + θ) ∉ crossPlane.crossings := by
  intro θ hθ
  have h := kinkPlane_not_mem_crossings i hx θ hθ
  rwa [kinkPlane_mem_crossings_iff, ← crossPlane_mem_crossings_iff i] at h

/-- The code of the positive kink, placed on the diagram: the darts `0`, `2` at the parameter `π`
and the darts `1`, `3` at the parameter `0`. -/
theorem isMarking_crossPlane :
    (kinkCode true).IsMarking (kinkCodeOrientation true) crossPlane (fun _ => 0) (kinkPar π 0) := by
  refine ⟨fun d => ⟨rfl, kinkPar_opp π 0 d⟩, fun c => ⟨?_, not_sameParam_pi_zero 0 0⟩,
    fun c => ⟨fun _ => kinkPlane_isOver_zero 0, fun _ => rfl⟩, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · show crossPlaneCurve π = crossPlaneCurve 0
    rw [(crossPlaneCurve_eq_zero_iff π).2 sin_pi, (crossPlaneCurve_eq_zero_iff 0).2 sin_zero]
  · refine ⟨fun h => absurd h (show ¬ (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) =
        decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 2)) by decide), fun h => absurd h ?_⟩
    show ¬ 0 < planeDet (deriv crossPlaneCurve π) (deriv crossPlaneCurve 0)
    rw [deriv_crossPlaneCurve_of_sin_eq_zero sin_pi, deriv_crossPlaneCurve_of_sin_eq_zero sin_zero]
    simp [planeDet, kinkVelocity]
  · have h0 : crossPlaneCurve π = 0 := (crossPlaneCurve_eq_zero_iff π).2 sin_pi
    show BijOn (fun _ : Fin 1 => crossPlaneCurve π) univ crossPlane.crossings
    rw [crossPlane_crossings]
    refine ⟨fun _ _ => h0, fun a _ b _ _ => Subsingleton.elim a b, fun p hp => ⟨0, mem_univ _, ?_⟩⟩
    rw [mem_singleton_iff.1 hp]
    exact h0
  · obtain ⟨c, i⟩ := d
    fin_cases c
    fin_cases i
    · exact absurd hd (by decide)
    · exact ⟨π, pi_pos, sameParam_pi_zero_add_pi, crossPlane_not_mem_crossings 0 sin_zero⟩
    · exact ⟨π, pi_pos, sameParam_zero_pi_add_pi, crossPlane_not_mem_crossings 0 sin_pi⟩
    · exact absurd hd (by decide)
  · have : IsEmpty {i : Fin 1 // ∀ t, crossPlane i t ∉ crossPlane.crossings} :=
      ⟨fun ⟨i, hi⟩ => hi 0 ((crossPlane_mem_crossings_iff i 0).2 sin_zero)⟩
    exact Nat.card_of_isEmpty.symm

/-- A code without crossings with one loop is the code of a projection of the band. -/
theorem exists_presents_oneKnot (P : PD) (o : P.Orientation) (h0 : P.numCrossings = 0)
    (hl : P.loops = 1) : ∃ D : PlaneDiagram 1, P.Presents o D ∧ D.IsProjectionOf oneKnot := by
  have hinj : ∀ (i j : Fin 1) (s t : ℝ), vertProj (oneCurve s) = vertProj (oneCurve t) →
      SameParam i j s t := fun i j s t h => ⟨Subsingleton.elim i j, vertProj_oneCurve_injective h⟩
  refine ⟨PlaneDiagram.ofSimpleCurves (fun _ t => vertProj (oneCurve t))
    (fun _ => vertProjL.contDiff.comp contDiff_oneCurve)
    (fun _ t => congrArg vertProj (periodic_oneCurve t))
    (fun _ => deriv_vertProj_oneCurve_ne_zero) hinj,
    PlaneDiagram.presents_unlink_ofSimpleCurves _ _ _ _ hinj P o h0 hl, fun i t => rfl,
    fun i j s t h hne => absurd (hinj i j s t h) hne⟩

/-- A code without crossings with two loops is the code of a projection of the two lobes. -/
theorem exists_presents_zeroLink (P : PD) (o : P.Orientation) (h0 : P.numCrossings = 0)
    (hl : P.loops = 2) : ∃ D : PlaneDiagram 2, P.Presents o D ∧ D.IsProjectionOf zeroLink := by
  have hinj : ∀ (i j : Fin 2) (s t : ℝ), vertProj (zeroCurve i s) = vertProj (zeroCurve j t) →
      SameParam i j s t := fun i j s t h => vertProj_zeroCurve_injective h
  exact ⟨PlaneDiagram.ofSimpleCurves (fun i t => vertProj (zeroCurve i t))
    (fun i => vertProjL.contDiff.comp (contDiff_zeroCurve i))
    (fun i t => congrArg vertProj (periodic_zeroCurve i t))
    deriv_vertProj_zeroCurve_ne_zero hinj,
    PlaneDiagram.presents_unlink_ofSimpleCurves _ _ _ _ hinj P o h0 hl, fun i t => rfl,
    fun i j s t h hne => absurd (hinj i j s t h) hne⟩

end KinkCube

end Diagram

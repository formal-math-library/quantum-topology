/-
The handedness of a chart of the plane around a disc, and how it reads the marked corners.
-/
import Canon.Lemmas.Diagram.MarkedOfPlane

/-!
# The handedness of a chart of the plane

Upper and lower branches of a marked diagram are read in a chart of the surface: at a vertex one
compares, by the determinant of the plane, the images in the chart of the two half-branches which
bound the marked corner.  This file collects what this reading needs, for a chart `e` of the
plane which is smooth with a smooth inverse and whose target contains the closed unit disc; the
preimage `e.symm '' Metric.closedBall 0 1` of that disc is the disc of the chart.

* `Diagram.MarkedDiagram.isAhead_iff_of_sameParam`: the marks are the same at two parameters of
  the same point of a circle.
* `Diagram.MarkedDiagram.not_sameParam_of_planeDet_pos`: the comparison is made between two
  different branches only.
* `Diagram.MarkedDiagram.jacobian`: the determinant of the differential of a map of the plane.
* `Diagram.MarkedDiagram.jacobian_pos_or_neg_of_contMDiffOn`: on its disc, the chart keeps the
  sense of rotation everywhere or reverses it everywhere.
* `Diagram.MarkedDiagram.planeDet_chart_ofPlane_pos_iff_isOver`: accordingly, at all the
  crossings in its disc of all plane diagrams, the chart reads the overcrossing as the upper
  branch, or at all of them it reads the undercrossing as the upper branch.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Diagram

namespace MarkedDiagram

/-! ### Parameters of the same point of a circle -/

section SameParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- The marks are the same at two parameters of the same point of a circle. -/
theorem isAhead_iff_of_sameParam (D : MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : D.IsAhead i s ↔ D.IsAhead j t := by
  obtain ⟨rfl, m, hm⟩ := h
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs]
  clear hm hs
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + ((k : ℤ) + 1 : ℤ) * (2 * Real.pi) = t + (k : ℤ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast
      ring
    rw [h, D.isAhead_periodic]
    exact ih
  | pred k ih =>
    have h : t + (-(k : ℤ) : ℤ) * (2 * Real.pi) =
        t + (-(k : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast
      ring
    rw [h, D.isAhead_periodic] at ih
    exact ih

/-- The sign recording the mark is the same at two parameters of the same point of a circle. -/
theorem aheadSign_eq_of_sameParam (D : MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : D.aheadSign i s = D.aheadSign j t := by
  have hiff := D.isAhead_iff_of_sameParam h
  unfold aheadSign
  by_cases h1 : D.IsAhead i s
  · rw [if_pos h1, if_pos (hiff.1 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (hiff.2 h2)]

/-- Read in a chart, the half-branches which bound the marked corner are compared at two
different branches only: if the determinant of the half-branch at `(i, s)` and the half-branch
at `(j, t)` is positive, then `(i, s)` and `(j, t)` are different points of the circles. -/
theorem not_sameParam_of_planeDet_pos {D : MarkedDiagram J F n} {e : F → EuclideanSpace ℝ (Fin 2)}
    {i j : Fin n} {s t : ℝ}
    (h : 0 < planeDet (D.aheadSign i s • deriv (fun u => e (D i u)) s)
      (D.aheadSign j t • deriv (fun u => e (D j u)) t)) : ¬ SameParam i j s t := by
  intro hs
  have hA := D.aheadSign_eq_of_sameParam hs
  obtain ⟨rfl, m, hm⟩ := hs
  have hst : s = t + m * (2 * Real.pi) := by linarith
  have hper : ∀ u, e (D i (u + m * (2 * Real.pi))) = e (D i u) := fun u =>
    congrArg e ((D.periodic i).int_mul m u)
  have hd : deriv (fun u => e (D i u)) s = deriv (fun u => e (D i u)) t := by
    rw [hst, ← deriv_comp_add_const (fun u => e (D i u)) (m * (2 * Real.pi)) t]
    exact congrArg (fun f => deriv f t) (funext hper)
  rw [hA, hd] at h
  simp only [planeDet] at h
  linarith

end SameParam

/-! ### The handedness of a chart -/

section Handedness

variable {n : ℕ}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}

/-- The determinant of the differential of the map `f` of the plane at the point `x`: the
determinant of the images of the two vectors of the standard basis.  It is positive where `f`
keeps the sense of rotation and negative where `f` reverses it. -/
def jacobian (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planeDet (fderiv ℝ f x (EuclideanSpace.single 0 1)) (fderiv ℝ f x (EuclideanSpace.single 1 1))

/-- A smooth chart of the plane is differentiable at the points of its source. -/
theorem hasFDerivAt_of_contMDiffOn
    (h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e.source) : HasFDerivAt e (fderiv ℝ e x) x :=
  (((contMDiffOn_iff_contDiffOn.1 h1).differentiableOn (by simp)).differentiableAt
    (e.open_source.mem_nhds hx)).hasFDerivAt

/-- The differential of a smooth chart of the plane with a smooth inverse is invertible: its
determinant does not vanish on the source of the chart. -/
theorem jacobian_ne_zero_of_contMDiffOn
    (h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e.symm
      e.target)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e.source) : jacobian e x ≠ 0 := by
  have hy : e x ∈ e.target := e.map_source hx
  have d1 := hasFDerivAt_of_contMDiffOn h1 hx
  have d2 : HasFDerivAt e.symm (fderiv ℝ e.symm (e x)) (e x) :=
    (((contMDiffOn_iff_contDiffOn.1 h2).differentiableOn (by simp)).differentiableAt
      (e.open_target.mem_nhds hy)).hasFDerivAt
  have d3 : HasFDerivAt (e.symm ∘ e) ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) x :=
    d2.comp x d1
  have d4 : HasFDerivAt (e.symm ∘ e)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact e.left_inv hz
  have hcomp := d3.unique d4
  have hL : ∀ v, fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v := fun v =>
    congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v) hcomp
  intro h0
  have key := planeDet_map (fderiv ℝ e.symm (e x)) (fderiv ℝ e x (EuclideanSpace.single 0 1))
    (fderiv ℝ e x (EuclideanSpace.single 1 1))
  unfold jacobian at h0
  rw [hL, hL, h0, mul_zero] at key
  simp [planeDet] at key

/-- **A chart has one handedness on its disc.**  Let `e` be a smooth chart of the plane with a
smooth inverse whose target contains the closed unit disc.  The determinant of the differential
of `e` has the same sign at all points of the preimage of that disc: the chart keeps the sense
of rotation on the whole disc, or reverses it on the whole disc. -/
theorem jacobian_pos_or_neg_of_contMDiffOn
    (h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e.symm
      e.target)
    (h3 : Metric.closedBall 0 1 ⊆ e.target) :
    (∀ x ∈ e.symm '' Metric.closedBall 0 1, 0 < jacobian e x) ∨
      ∀ x ∈ e.symm '' Metric.closedBall 0 1, jacobian e x < 0 := by
  have hfd : ContinuousOn (fderiv ℝ e) e.source :=
    (contMDiffOn_iff_contDiffOn.1 h1).continuousOn_fderiv_of_isOpen e.open_source (by simp)
  have hcomp : ContinuousOn (fun y => fderiv ℝ e (e.symm y)) e.target :=
    hfd.comp e.continuousOn_symm fun y hy => e.map_target hy
  have hw : ∀ w : EuclideanSpace ℝ (Fin 2),
      ContinuousOn (fun y => fderiv ℝ e (e.symm y) w) e.target := fun w =>
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) w).continuous.comp_continuousOn hcomp
  have hg : ContinuousOn (fun y => jacobian e (e.symm y)) (Metric.closedBall 0 1) :=
    (continuous_planeDet.comp_continuousOn ((hw _).prodMk (hw _))).mono h3
  have hne : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      jacobian e (e.symm y) ≠ 0 := fun y hy =>
    jacobian_ne_zero_of_contMDiffOn h1 h2 (e.map_target (h3 hy))
  have hconn : IsPreconnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall 0 1).isPreconnected
  by_cases hpos : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 < jacobian e (e.symm y)
  · left
    rintro x ⟨y, hy, rfl⟩
    exact hpos y hy
  · right
    obtain ⟨y₀, hy₀, h0⟩ : ∃ y₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        jacobian e (e.symm y₀) ≤ 0 := by
      by_contra hcon
      exact hpos fun y hy => not_le.1 fun hle => hcon ⟨y, hy, hle⟩
    rintro x ⟨y, hy, rfl⟩
    by_contra hcon
    have hmem : (0 : ℝ) ∈ Icc (jacobian e (e.symm y₀)) (jacobian e (e.symm y)) :=
      ⟨h0, not_lt.1 hcon⟩
    obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value hy₀ hy hg hmem
    exact hne z hz hz0

/-- The curves of a marked diagram in the plane are differentiable. -/
theorem differentiable_apply
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    Differentiable ℝ (D i) :=
  (contMDiff_iff_contDiff.1 (D.contMDiff i)).differentiable (by simp)

/-- In a smooth chart of the plane, the velocity of a curve of a marked diagram in the plane at
a point of the source of the chart is the image of its velocity under the differential of the
chart. -/
theorem deriv_chart_comp
    (h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n)
    (s : ℝ) (hx : D i s ∈ e.source) :
    deriv (fun u => e (D i u)) s = fderiv ℝ e (D i s) (deriv (D i) s) :=
  ((hasFDerivAt_of_contMDiffOn h1 hx).comp_hasDerivAt s
    (D.differentiable_apply i s).hasDerivAt).deriv

/-- Read in a smooth chart of the plane, the determinant of the two half-branches which bound
the marked corner of a vertex of a marked diagram in the plane is their determinant in the
plane, multiplied by the determinant of the differential of the chart. -/
theorem planeDet_chart
    (h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    {D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hx : D i s ∈ e.source) :
    planeDet (D.aheadSign i s • deriv (fun u => e (D i u)) s)
        (D.aheadSign j t • deriv (fun u => e (D j u)) t) =
      jacobian e (D i s) * planeDet (D.aheadSign i s • deriv (D i) s)
        (D.aheadSign j t • deriv (D j) t) := by
  rw [deriv_chart_comp h1 D i s hx, deriv_chart_comp h1 D j t (h ▸ hx), ← h,
    ← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_smul, planeDet_map]
  rfl

/-- Read in a smooth chart of the plane, the determinant of the two half-branches which bound
the marked corner of a crossing of the marked diagram of a plane diagram is their determinant in
the plane, multiplied by the determinant of the differential of the chart. -/
theorem planeDet_chart_ofPlane
    (h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    {P : PlaneDiagram n} {i j : Fin n} {s t : ℝ} (h : P i s = P j t) (hx : P i s ∈ e.source) :
    planeDet ((ofPlane P).aheadSign i s • deriv (fun u => e (ofPlane P i u)) s)
        ((ofPlane P).aheadSign j t • deriv (fun u => e (ofPlane P j u)) t) =
      jacobian e (P i s) * planeDet ((ofPlane P).aheadSign i s • deriv (P i) s)
        ((ofPlane P).aheadSign j t • deriv (P j) t) :=
  planeDet_chart (D := ofPlane P) h1 h hx

/-- **Charts of either handedness.**  Let `e` be a smooth chart of the plane with a smooth
inverse whose target contains the closed unit disc.  The chart reads all the crossings in the
preimage of that disc in the same way: either, at every such crossing of every plane diagram,
the determinant in the chart of the half-branches which bound the marked corner is positive
exactly if the first branch is the overcrossing, or at every such crossing it is positive
exactly if the second branch is the overcrossing. -/
theorem planeDet_chart_ofPlane_pos_iff_isOver
    (h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e.symm
      e.target)
    (h3 : Metric.closedBall 0 1 ⊆ e.target) :
    (∀ (n : ℕ) (P : PlaneDiagram n) (i j : Fin n) (s t : ℝ), P i s = P j t →
        ¬ SameParam i j s t → P i s ∈ e.symm '' Metric.closedBall 0 1 →
        (0 < planeDet ((ofPlane P).aheadSign i s • deriv (fun u => e (ofPlane P i u)) s)
          ((ofPlane P).aheadSign j t • deriv (fun u => e (ofPlane P j u)) t) ↔ P.IsOver i s)) ∨
      ∀ (n : ℕ) (P : PlaneDiagram n) (i j : Fin n) (s t : ℝ), P i s = P j t →
        ¬ SameParam i j s t → P i s ∈ e.symm '' Metric.closedBall 0 1 →
        (0 < planeDet ((ofPlane P).aheadSign i s • deriv (fun u => e (ofPlane P i u)) s)
          ((ofPlane P).aheadSign j t • deriv (fun u => e (ofPlane P j u)) t) ↔ P.IsOver j t) := by
  have hsub : e.symm '' Metric.closedBall 0 1 ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (h3 hy)
  rcases jacobian_pos_or_neg_of_contMDiffOn h1 h2 h3 with hJ | hJ
  · left
    intro n P i j s t h hne hd
    rw [planeDet_chart_ofPlane h1 h (hsub hd), ← planeDet_aheadSign_ofPlane_pos_iff h hne]
    exact mul_pos_iff_of_pos_left (hJ _ hd)
  · right
    intro n P i j s t h hne hd
    have hne' : ¬ SameParam j i t s := fun hs => hne hs.symm
    rw [planeDet_chart_ofPlane h1 h (hsub hd), ← planeDet_aheadSign_ofPlane_pos_iff h.symm hne',
      planeDet_swap ((ofPlane P).aheadSign i s • deriv (P i) s)]
    have hneg := hJ _ hd
    generalize planeDet ((ofPlane P).aheadSign i s • deriv (P i) s)
      ((ofPlane P).aheadSign j t • deriv (P j) t) = d
    constructor
    · intro hpos
      by_contra hcon
      have h1 : 0 ≤ d := by linarith
      have h2 := mul_nonpos_of_nonpos_of_nonneg hneg.le h1
      linarith
    · intro hpos
      exact mul_pos_of_neg_of_neg hneg (by linarith)

end Handedness

end MarkedDiagram

end Diagram

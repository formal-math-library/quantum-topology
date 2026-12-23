/-
Tests for marked diagrams on a surface.
-/
import Canon.Diagram.Marked
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.Diagram.MarkedImageUnique
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Manifold.CubicLine
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.Manifold.TwoOriginLine
import Canon.Lemmas.Diagram.RoughPlaneCurve

/-!
# Tests for marked diagrams

* Examples in the plane: the round circle (no vertices), the figure-eight curve with each of
  the four corners of its vertex marked, and two overlapping circles (two components, two
  vertices).  Every smooth Hausdorff surface carries the marked diagram without components.
* Things that are not marked diagrams: a circle run through twice, a constant curve, a
  three-petal rose (a triple point), a straight line (not closed), a circle that touches the
  boundary of a half-plane, and any family of curves, the empty one included, on the
  line, on the plane with a doubled line (not Hausdorff) and on a plane whose charts are not
  smoothly compatible; a diagram on the round circle has no mark.
* A marked diagram has finitely many vertices.
* The Tait number: its value for every marking of the figure-eight curve, its vanishing on
  components without self-crossings (for instance on both overlapping circles), its independence
  of the direction of the component, and the finiteness of the sum.
* The sign of the Tait number against the right-hand rule: the Tait number of a marked diagram
  with one component in the plane is the writhe, in the sense of `Diagram.PlaneDiagram.writhe`,
  of the plane diagram which its marked corners stand for; on the figure-eight the crossing is
  computed from the velocities of the two branches.
* The other form of a link diagram: the union of the curves of a marked diagram on a Hausdorff
  surface is a link diagram in the sense of `Skein.SurfaceDiagram`, with the same vertices and
  the same marked corners.
* The opposite corner: a marked corner and the opposite corner stand for the same crossing.
  Marking the opposite corner at some vertices changes neither the Tait numbers nor the link
  diagram in the sense of `Skein.SurfaceDiagram`, which is determined by the marked diagram.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-! ### Examples -/

/-- The marked diagram in the plane given by plane curves `c i` and a marking `A`, when these
satisfy the conditions of a marked diagram stated with ordinary derivatives. -/
def ofPlaneCurve (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hp : ∀ i, Function.Periodic (c i) (2 * Real.pi)) (hd : ∀ i t, deriv (c i) t ≠ 0)
    (ht : ∀ i j s t, c i s = c j t → ¬ SameParam i j s t →
      LinearIndependent ℝ ![deriv (c i) s, deriv (c j) t])
    (h3 : ∀ i j k s t u, c i s = c j t → c j t = c k u →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)
    (A : Fin n → ℝ → Prop) (hA : ∀ i t, A i (t + 2 * Real.pi) ↔ A i t)
    (hA' : ∀ i s, A i s → ∃ j t, c i s = c j t ∧ ¬ SameParam i j s t) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n where
  toFun := c
  finrank_eq_two' := by simp
  contMDiff' i := (hc i).contMDiff
  periodic' := hp
  interior' _ _ := BoundarylessManifold.isInteriorPoint
  mfderiv_ne_zero' i t h := by
    refine hd i t ?_
    rw [← mfderiv_curve_apply_one, h]
    rfl
  transversal' i j s t h hne := by
    have := ht i j s t h hne
    rwa [← mfderiv_curve_apply_one, ← mfderiv_curve_apply_one] at this
  no_triple' := h3
  IsAhead := A
  isAhead_periodic' := hA
  isAhead_crossing' := hA'

/-- The round circle as a marked diagram with one component and no vertices. -/
noncomputable def circle :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 :=
  ofPlaneCurve (fun _ => circleCurve) (fun _ => contDiff_circleCurve)
    (fun _ => periodic_circleCurve) (fun _ => deriv_circleCurve_ne_zero)
    (fun i j _ _ h hne => (hne ⟨Subsingleton.elim i j, circleCurve_injective h⟩).elim)
    (fun i j _ _ _ _ h _ => Or.inl ⟨Subsingleton.elim i j, circleCurve_injective h⟩)
    (fun _ _ => False) (fun _ _ => Iff.rfl) (fun _ _ h => h.elim)

/-- The figure-eight curve as a marked diagram with one component and one vertex, the origin,
passed at the parameters `0` and `π` (where the sine vanishes and the cosine is `1` and `-1`).
The marked corner is bounded by the half-branch ahead of the parameter `0` exactly if `a` is
true, and by the half-branch ahead of the parameter `π` exactly if `b` is true. -/
noncomputable def eight (a b : Bool) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 :=
  ofPlaneCurve (fun _ => eightCurve) (fun _ => contDiff_eightCurve)
    (fun _ => periodic_eightCurve) (fun _ => deriv_eightCurve_ne_zero)
    (fun i j _ _ h hne => by
      obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) h hne
      exact eightCurve_transversal hs ht hc)
    (fun i j k _ _ _ h h' => by
      rcases eightCurve_no_triple h h' with h1 | h1 | h1
      · exact Or.inl ⟨Subsingleton.elim i j, h1⟩
      · exact Or.inr (Or.inl ⟨Subsingleton.elim j k, h1⟩)
      · exact Or.inr (Or.inr ⟨Subsingleton.elim i k, h1⟩))
    (fun _ s => Real.sin s = 0 ∧ (Real.cos s = 1 ∧ a = true ∨ Real.cos s = -1 ∧ b = true))
    (fun _ t => by simp only [Real.sin_add_two_pi, Real.cos_add_two_pi])
    (fun i s h => ⟨i, s + Real.pi, by
      rw [eightCurve_of_sin_eq_zero h.1, eightCurve_of_sin_eq_zero (by simp [h.1])],
      not_sameParam_add_pi i i s⟩)

/-- Two overlapping circles as a marked diagram with two components: the unit circles with centres
`(0, 0)` and `(1, 0)`, which cross at the two points `(1/2, ±√3/2)`.  At both vertices the marked
corner is bounded by the half-branch ahead on the first circle and by the half-branch behind on
the second circle. -/
noncomputable def twoCircles :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 :=
  ofPlaneCurve (fun i => PlaneExample.stackedCircles i)
    (fun i => PlaneExample.stackedCircles.contDiff i)
    (fun i => PlaneExample.stackedCircles.periodic i)
    (fun i t => PlaneExample.stackedCircles.deriv_ne_zero i t)
    (fun _ _ _ _ h hne => PlaneExample.stackedCircles.transversal h hne)
    (fun _ _ _ _ _ _ h h' => PlaneExample.stackedCircles.no_triple h h')
    (fun i s => i = 0 ∧ Real.cos s = 1 / 2)
    (fun i t => by simp only [Real.cos_add_two_pi])
    (fun i s h => ⟨1, Real.pi - s, by
      obtain ⟨rfl, hc⟩ := h
      rw [PlaneExample.stackedCircles_apply, PlaneExample.stackedCircles_apply, Real.cos_pi_sub,
        Real.sin_pi_sub, hc]
      norm_num, fun h' => by
      obtain ⟨rfl, -⟩ := h
      exact absurd h'.1 (by decide)⟩)

/-- The round circle is a marked diagram: its component is `t ↦ (cos t, sin t)`. -/
theorem circle_apply (t : ℝ) : circle 0 t = !₂[Real.cos t, Real.sin t] := rfl

/-- The round circle has no vertex, hence no mark. -/
theorem circle_not_isAhead (t : ℝ) : ¬ circle.IsAhead 0 t := fun h => h

/-- The figure-eight curve is a marked diagram: its component is `t ↦ (sin t, sin 2t)`. -/
theorem eight_apply (a b : Bool) (t : ℝ) :
    eight a b 0 t = !₂[Real.sin t, Real.sin (2 * t)] := rfl

/-- The figure-eight has a vertex at the origin: it passes there at the parameters `0` and `π`,
which are different points of the circle. -/
theorem eight_vertex (a b : Bool) :
    eight a b 0 0 = 0 ∧ eight a b 0 Real.pi = 0 ∧ ¬ SameParam (0 : Fin 1) 0 0 Real.pi :=
  eightCurve_zero_pi 0 0

/-- At the parameter `0` of the figure-eight the half-branch ahead bounds the marked corner
exactly if `a` is true. -/
theorem eight_isAhead_zero (a b : Bool) : (eight a b).IsAhead 0 0 ↔ a = true := by
  change Real.sin 0 = 0 ∧ (Real.cos 0 = 1 ∧ a = true ∨ Real.cos 0 = -1 ∧ b = true) ↔ a = true
  rw [Real.sin_zero, Real.cos_zero]
  norm_num

/-- At the parameter `π` of the figure-eight the half-branch ahead bounds the marked corner
exactly if `b` is true.  With the previous test: the four choices of `a` and `b` mark the four
corners of the vertex. -/
theorem eight_isAhead_pi (a b : Bool) : (eight a b).IsAhead 0 Real.pi ↔ b = true := by
  change Real.sin Real.pi = 0 ∧
    (Real.cos Real.pi = 1 ∧ a = true ∨ Real.cos Real.pi = -1 ∧ b = true) ↔ b = true
  rw [Real.sin_pi, Real.cos_pi]
  norm_num

/-- Each of the four corners at the vertex of the figure-eight can be marked. -/
theorem exists_eight (a b : Bool) :
    ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      D 0 = eightCurve ∧ (D.IsAhead 0 0 ↔ a = true) ∧ (D.IsAhead 0 Real.pi ↔ b = true) :=
  ⟨eight a b, rfl, eight_isAhead_zero a b, eight_isAhead_pi a b⟩

/-- Every smooth Hausdorff surface carries the marked diagram without components; the surface need
be neither orientable nor compact, and may have a boundary. -/
theorem nonempty_zero [IsManifold J ∞ F] [T2Space F] (hE : Module.finrank ℝ E = 2) :
    Nonempty (MarkedDiagram J F 0) :=
  ⟨{ toFun := finZeroElim
     finrank_eq_two' := hE
     contMDiff' := finZeroElim
     periodic' := finZeroElim
     interior' := finZeroElim
     mfderiv_ne_zero' := finZeroElim
     transversal' := finZeroElim
     no_triple' := finZeroElim
     IsAhead := finZeroElim
     isAhead_periodic' := finZeroElim
     isAhead_crossing' := finZeroElim }⟩

/-- The components of the two overlapping circles are `t ↦ (cos t, sin t)` and
`t ↦ (1 + cos t, sin t)`. -/
theorem twoCircles_apply (i : Fin 2) (t : ℝ) :
    twoCircles i t = !₂[(i : ℝ) + Real.cos t, Real.sin t] :=
  PlaneExample.stackedCircles_apply i t

/-- The two circles cross: the first passes at the parameter `π / 3` through the point that the
second passes at the parameter `π - π / 3`, and this vertex carries a mark, ahead on the first
circle and behind on the second. -/
theorem twoCircles_vertex :
    twoCircles 0 (Real.pi / 3) = twoCircles 1 (Real.pi - Real.pi / 3) ∧
      twoCircles.IsAhead 0 (Real.pi / 3) ∧ ¬ twoCircles.IsAhead 1 (Real.pi - Real.pi / 3) :=
  ⟨PlaneExample.stackedCircles_meet, ⟨rfl, Real.cos_pi_div_three⟩, fun h => absurd h.1 (by decide)⟩

/-- There is a marked diagram without components on the plane. -/
theorem nonempty_plane_zero :
    Nonempty (MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0) :=
  ⟨ofPlaneCurve (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0)⟩

/-! ### Non-examples -/

/-- A circle run through twice is not a component of a marked diagram: opposite points of the
parameter circle have the same image but parallel velocities. -/
theorem not_exists_doubleCircle :
    ¬ ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      D 0 = doubleCircleCurve := by
  rintro ⟨D, hD⟩
  have h1 : D 0 0 = D 0 (0 + Real.pi) := by rw [hD, doubleCircleCurve_add_pi]
  have h2 := D.transversal h1 (not_sameParam_add_pi 0 0 0)
  rw [mfderiv_curve_apply_one, mfderiv_curve_apply_one, hD] at h2
  exact not_linearIndependent_deriv_doubleCircleCurve 0 h2

/-- A constant curve is not a component of a marked diagram: its velocity vanishes. -/
theorem not_exists_const (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      D 0 = fun _ => x := by
  rintro ⟨D, hD⟩
  refine D.mfderiv_ne_zero' 0 0 ?_
  rw [hD]
  exact mfderiv_const

/-- An oval that is only once continuously differentiable is not a component of a marked diagram:
smooth means infinitely differentiable. -/
theorem not_exists_roughOval :
    ¬ ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      ∀ t, D 0 t = !₂[Real.cos t, Real.sin t + Real.sin t * |Real.sin t|] := by
  rintro ⟨D, hD⟩
  have h : D 0 = roughPlaneCurve := funext hD
  exact not_contDiff_roughPlaneCurve (h ▸ (D.contMDiff 0).contDiff)

/-- A curve with a triple point is not a component of a marked diagram: the three-petal rose
`t ↦ cos (3t/2) (cos (t/2), sin (t/2))`, that is `t ↦ ((cos t + cos 2t) / 2, (sin 2t - sin t) / 2)`,
passes through the origin at the parameters `π / 3`, `π` and `-π / 3`, three different points of
the circle. -/
theorem not_exists_rose :
    ¬ ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      ∀ t, D 0 t =
        !₂[(Real.cos t + Real.cos (2 * t)) / 2, (Real.sin (2 * t) - Real.sin t) / 2] := by
  rintro ⟨D, hD⟩
  have hc : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * (Real.pi / 3)) = Real.sin (Real.pi / 3) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  have h1 : D 0 (Real.pi / 3) = 0 := by
    rw [hD, hc, hs, Real.cos_pi_div_three]
    ext k
    fin_cases k <;> simp
  have h2 : D 0 Real.pi = 0 := by
    rw [hD, Real.cos_pi, Real.cos_two_pi, Real.sin_two_pi, Real.sin_pi]
    ext k
    fin_cases k <;> simp
  have h3 : D 0 (-(Real.pi / 3)) = 0 := by
    rw [hD, show 2 * -(Real.pi / 3) = -(2 * (Real.pi / 3)) by ring, Real.cos_neg, Real.cos_neg,
      Real.sin_neg, Real.sin_neg, hc, hs, Real.cos_pi_div_three]
    ext k
    fin_cases k <;> simp
  have hne : ∀ {a b : ℝ} (q : ℝ), a - b = q * (2 * Real.pi) → (∀ k : ℤ, (k : ℝ) ≠ q) →
      ¬ SameParam (0 : Fin 1) 0 a b := by
    rintro a b q hq hk ⟨-, k, hk'⟩
    rw [hq] at hk'
    exact hk k (mul_right_cancel₀ (by positivity) hk').symm
  have hthird : ∀ (m : ℤ) (k : ℤ), (k : ℝ) ≠ m / 3 ∨ (3 : ℤ) ∣ m := by
    intro m k
    by_cases h : (k : ℝ) = m / 3
    · right
      have h' : (m : ℝ) = ((3 * k : ℤ) : ℝ) := by push_cast; linarith
      exact ⟨k, by exact_mod_cast h'⟩
    · exact Or.inl h
  rcases D.no_triple (h1.trans h2.symm) (h2.trans h3.symm) with h | h | h
  · refine hne (-1 / 3) (by ring) (fun k => ?_) h
    rcases hthird (-1) k with h' | h'
    · simpa using h'
    · omega
  · refine hne (2 / 3) (by ring) (fun k => ?_) h
    rcases hthird 2 k with h' | h'
    · simpa using h'
    · omega
  · refine hne (1 / 3) (by ring) (fun k => ?_) h
    rcases hthird 1 k with h' | h'
    · simpa using h'
    · omega

/-- The components are closed curves: the straight line `t ↦ (t, 0)` is smooth and has no double
point, but it is not a component of a marked diagram. -/
theorem not_exists_straightLine :
    ¬ ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      ∀ t, D 0 t = !₂[t, 0] := by
  rintro ⟨D, hD⟩
  have h := D.periodic 0 0
  rw [zero_add, hD, hD] at h
  have h0 : 2 * Real.pi = 0 := congrFun (congrArg WithLp.ofLp h) 0
  linarith [Real.pi_pos]

/-- The components avoid the boundary of the surface: on the closed half-plane the circle with
centre `(1, 0)` and radius `1`, which touches the boundary line, is not a component. -/
theorem not_exists_tangentCircle :
    ¬ ∃ D : MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) 1,
      ∀ t, (D 0 t).val = !₂[1 + Real.cos t, Real.sin t] := by
  rintro ⟨D, hD⟩
  have h := D.interior' 0 Real.pi
  rw [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply,
    interior_range_modelWithCornersEuclideanHalfSpace] at h
  have h0 : (0 : ℝ) < (D 0 Real.pi).val 0 := h
  rw [hD] at h0
  simp at h0

/-- Marked diagrams live on surfaces only: there is none on the real line, not even the one
without components. -/
theorem not_nonempty_line (n : ℕ) : ¬ Nonempty (MarkedDiagram 𝓘(ℝ, ℝ) ℝ n) := by
  rintro ⟨D⟩
  have h := D.finrank_eq_two'
  simp at h

/-- Marked diagrams live on Hausdorff surfaces only: the product of the line with two origins
and the line, a plane with one line doubled, is a smooth two-dimensional manifold, but it carries
no marked diagram, not even the one without components. -/
theorem not_nonempty_doubledLinePlane (n : ℕ) :
    ¬ Nonempty (MarkedDiagram (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ))
      (TwoOriginLine × ℝ) n) := by
  rintro ⟨D⟩
  have := D.t2Space
  exact TwoOriginLine.not_t2Space (isEmbedding_prodMkLeft (0 : ℝ)).t2Space

/-- Marked diagrams live on smooth surfaces only: on the plane with the two global charts
`(x, y) ↦ (x, y)` and `(x, y) ↦ (x ^ 3, y)`, which are not smoothly compatible, there is no marked
diagram, not even the one without components. -/
theorem not_nonempty_cubicPlane (n : ℕ) :
    ¬ Nonempty (MarkedDiagram (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Manifold.CubicLine × ℝ) n) := by
  rintro ⟨D⟩
  have h := D.isManifold.toHasGroupoid.compatible
    (e := Manifold.cubicLineCube.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ))
    (e' := Manifold.cubicLineId.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ))
    ⟨_, Manifold.cubicLineCube_mem_atlas, _, rfl, rfl⟩
    ⟨_, Manifold.cubicLineId_mem_atlas, _, rfl, rfl⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (Manifold.cubing.symm q.1, q.2)) Set.univ := by
    have h2 := h.1
    simp only [contDiffPregroupoid, mfld_simps] at h2
    rw [Function.comp_def, Function.comp_def, Set.range_eq_univ.2
      (Function.surjective_id.prodMap Function.surjective_id)] at h2
    exact h2
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => Manifold.cubing.symm x) :=
    contDiff_fst.comp ((contDiffOn_univ.1 h1).comp (contDiff_prodMk_left (0 : ℝ)))
  exact Manifold.not_differentiableAt_cubing_symm (h2.differentiable (by simp) 0)

/-! ### General properties -/

/-- The velocity of a component of a marked diagram vanishes nowhere. -/
theorem velocity_ne_zero (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) J (D i) t (1 : ℝ) : E) ≠ 0 := by
  intro h
  exact D.mfderiv_ne_zero' i t (ContinuousLinearMap.ext_ring h)

/-- A vertex is passed exactly twice: a third passage through a vertex is one of the two. -/
theorem sameParam_of_vertex (D : MarkedDiagram J F n) {i j k : Fin n} {s t u : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) (h' : D k u = D i s) :
    SameParam k i u s ∨ SameParam k j u t := by
  rcases D.no_triple h' h with h1 | h1 | h1
  · exact Or.inl h1
  · exact (hne h1).elim
  · exact Or.inr h1

/-- The marks are the same at parameters which differ by a multiple of `2π`. -/
theorem isAhead_add_int_mul (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ) (k : ℤ) :
    D.IsAhead i (t + k * (2 * Real.pi)) ↔ D.IsAhead i t := by
  induction k using Int.induction_on with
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

/-- A marked diagram has finitely many vertices. -/
theorem finite_vertices (D : MarkedDiagram J F n) :
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.Finite :=
  have := D.t2Space
  finite_doublePoints_of_contMDiff Real.two_pi_pos (fun i => (D.contMDiff i).of_le (by simp))
    D.periodic D.mfderiv_ne_zero' fun _ _ _ _ h hne => D.transversal h hne

/-- A marked diagram whose curve is the round circle has no mark: marks sit at vertices only. -/
theorem not_isAhead_of_circle
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = circleCurve) (t : ℝ) : ¬ D.IsAhead 0 t := by
  intro h
  obtain ⟨j, u, h1, h2⟩ := D.isAhead_crossing h
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [hD] at h1
  exact h2 ⟨rfl, circleCurve_injective h1⟩

/-! ### The Tait number -/

/-- The sign of a point through which the `i`-th curve does not pass twice is zero. -/
theorem selfSign_eq_zero (D : MarkedDiagram J F n) (i : Fin n) (x : F)
    (h : ∀ s t, D i s = x → D i t = x → SameParam i i s t) : D.selfSign i x = 0 := by
  unfold selfSign
  rw [if_neg, if_neg]
  · rintro ⟨s, t, hs, ht, hne⟩
    exact hne (h s t hs ht)
  · rintro ⟨s, t, hs, ht, hne, -⟩
    exact hne (h s t hs ht)

/-- A component which does not cross itself has Tait number zero, whatever the other components
do. -/
theorem tait_eq_zero (D : MarkedDiagram J F n) (i : Fin n)
    (h : ∀ s t, D i s = D i t → SameParam i i s t) : D.tait i = 0 := by
  unfold tait
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro x
  exact selfSign_eq_zero D i x fun s t hs ht => h s t (hs.trans ht.symm)

/-- A marked diagram whose curve is the round circle has Tait number zero. -/
theorem tait_of_circle
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = circleCurve) : D.tait 0 = 0 :=
  tait_eq_zero D 0 fun s t h => ⟨rfl, circleCurve_injective (by rwa [hD] at h)⟩

/-- The round circle has Tait number zero. -/
theorem tait_circle : circle.tait 0 = 0 := tait_of_circle circle rfl

open Classical in
/-- The signs of the points of the plane for a marked diagram on the figure-eight curve: the
origin has sign `1` if the marked corner is bounded by two half-branches ahead or by two
half-branches behind, and `-1` otherwise; all other points have sign zero. -/
theorem selfSign_of_eight
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = eightCurve) (x : EuclideanSpace ℝ (Fin 2)) :
    D.selfSign 0 x =
      if x = 0 then (if (D.IsAhead 0 0 ↔ D.IsAhead 0 Real.pi) then 1 else -1) else 0 := by
  have hv := eightCurve_zero_pi 0 0
  have key : ∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t →
      D 0 s = 0 ∧ ((D.IsAhead 0 s ↔ D.IsAhead 0 t) ↔
        (D.IsAhead 0 0 ↔ D.IsAhead 0 Real.pi)) := by
    intro s t h hne
    rw [hD] at h
    have hs0 : D 0 s = 0 := by
      rw [hD]
      exact eightCurve_of_sin_eq_zero (eightCurve_eq_of_not_sameParam rfl h hne).1
    refine ⟨hs0, ?_⟩
    rcases eightCurve_param_cases h (fun hk => hne ⟨rfl, hk⟩) with
      ⟨m, n, rfl, rfl⟩ | ⟨m, n, rfl, rfl⟩
    · have h1 := isAhead_add_int_mul D 0 0 m
      rw [zero_add] at h1
      rw [h1, isAhead_add_int_mul D 0 Real.pi n]
    · have h1 := isAhead_add_int_mul D 0 0 n
      rw [zero_add] at h1
      rw [h1, isAhead_add_int_mul D 0 Real.pi m]
      exact iff_comm
  have h0 : D 0 0 = 0 := by rw [hD]; exact hv.1
  have hpi : D 0 Real.pi = 0 := by rw [hD]; exact hv.2.1
  unfold selfSign
  by_cases hx : x = 0
  · subst hx
    by_cases hab : (D.IsAhead 0 0 ↔ D.IsAhead 0 Real.pi)
    · rw [if_pos, if_pos rfl, if_pos hab]
      exact ⟨0, Real.pi, h0, hpi, hv.2.2, hab⟩
    · rw [if_neg, if_pos, if_pos rfl, if_neg hab]
      · exact ⟨0, Real.pi, h0, hpi, hv.2.2⟩
      · rintro ⟨s, t, hs, ht, hne, h⟩
        exact hab ((key s t (hs.trans ht.symm) hne).2.1 h)
  · rw [if_neg, if_neg, if_neg hx]
    · rintro ⟨s, t, hs, ht, hne⟩
      exact hx (hs.symm.trans (key s t (hs.trans ht.symm) hne).1)
    · rintro ⟨s, t, hs, ht, hne, -⟩
      exact hx (hs.symm.trans (key s t (hs.trans ht.symm) hne).1)

open Classical in
/-- The Tait number of a marked diagram on the figure-eight curve is `1` if the marked corner is
bounded by two half-branches ahead or by two half-branches behind (the smoothing joining the
marked corner to the opposite corner then respects the direction of the curve), and `-1` if it
is bounded by one half-branch ahead and one behind. -/
theorem tait_of_eight
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = eightCurve) :
    D.tait 0 = if (D.IsAhead 0 0 ↔ D.IsAhead 0 Real.pi) then 1 else -1 := by
  unfold tait
  rw [finsum_eq_single _ (0 : EuclideanSpace ℝ (Fin 2))]
  · rw [selfSign_of_eight D hD, if_pos rfl]
  · intro x hx
    rw [selfSign_of_eight D hD, if_neg hx]

/-- The Tait number of the figure-eight with the marking given by `a` and `b`. -/
theorem tait_eight (a b : Bool) : (eight a b).tait 0 = if a = b then 1 else -1 := by
  rw [tait_of_eight (eight a b) rfl, eight_isAhead_zero, eight_isAhead_pi]
  cases a <;> cases b <;> simp

/-- The two values of the Tait number of the figure-eight. -/
theorem tait_eight_values :
    (eight true true).tait 0 = 1 ∧ (eight false false).tait 0 = 1 ∧
      (eight true false).tait 0 = -1 ∧ (eight false true).tait 0 = -1 := by
  simp [tait_eight]

/-- A value for a diagram with two components: the two overlapping circles cross each other, but
neither crosses itself, so both Tait numbers are zero.  The vertices where different components
meet do not count. -/
theorem tait_twoCircles (i : Fin 2) : twoCircles.tait i = 0 := by
  refine tait_eq_zero twoCircles i fun s t h => ⟨rfl, ?_⟩
  rw [twoCircles_apply, twoCircles_apply] at h
  have h0 : (i : ℝ) + Real.cos s = (i : ℝ) + Real.cos t := by
    simpa using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := by
    simpa using congrFun (congrArg WithLp.ofLp h) 1
  refine circleCurve_injective ?_
  unfold circleCurve
  rw [add_left_cancel h0, h1]

/-- The same for every marking of the two overlapping circles: whatever corners are marked at the
two vertices, where the first circle meets the second, both Tait numbers are zero. -/
theorem tait_of_twoCircles
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2)
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + Real.cos t, Real.sin t]) (i : Fin 2) : D.tait i = 0 := by
  refine tait_eq_zero D i fun s t h => ⟨rfl, circleCurve_injective ?_⟩
  rw [hD, hD] at h
  have h0 : (i : ℝ) + Real.cos s = (i : ℝ) + Real.cos t := by
    simpa using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := by
    simpa using congrFun (congrArg WithLp.ofLp h) 1
  unfold circleCurve
  rw [add_left_cancel h0, h1]

open Classical in
/-- The Tait number does not depend on the direction in which a component is run through.  Let
the `i`-th curve of `D'` be the `i`-th curve of `D` run through backwards, with the same corners
marked at its self-crossings: along the reversed curve the half-branch ahead of a vertex is the
one that was behind it, so the marks at these parameters are negated.  Then the `i`-th components
of `D'` and `D` have the same Tait number. -/
theorem tait_eq_of_reversed (D D' : MarkedDiagram J F n) (i : Fin n)
    (hcurve : ∀ t, D' i t = D i (-t))
    (hmark : ∀ s t, D i s = D i t → ¬ SameParam i i s t →
      (D'.IsAhead i (-s) ↔ ¬ D.IsAhead i s)) :
    D'.tait i = D.tait i := by
  have hneg : ∀ s t, SameParam i i (-s) (-t) ↔ SameParam i i s t := by
    intro s t
    constructor
    · rintro ⟨-, k, hk⟩
      exact ⟨rfl, -k, by push_cast; linarith⟩
    · rintro ⟨-, k, hk⟩
      exact ⟨rfl, -k, by push_cast; linarith⟩
  have key : ∀ s t, D i s = D i t → ¬ SameParam i i s t →
      ((D'.IsAhead i (-s) ↔ D'.IsAhead i (-t)) ↔ (D.IsAhead i s ↔ D.IsAhead i t)) := by
    intro s t h hne
    have hne' : ¬ SameParam i i t s := fun h' => hne ⟨rfl, by
      obtain ⟨k, hk⟩ := h'.2
      exact ⟨-k, by push_cast; linarith⟩⟩
    rw [hmark s t h hne, hmark t s h.symm hne', not_iff_not]
  unfold tait
  congr 1
  funext x
  unfold selfSign
  refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
  · rintro ⟨s, t, hs, ht, hne, h⟩
    rw [hcurve] at hs ht
    have hne' : ¬ SameParam i i (-s) (-t) := fun h' => hne ((hneg s t).1 h')
    refine ⟨-s, -t, hs, ht, hne', (key (-s) (-t) (hs.trans ht.symm) hne').1 ?_⟩
    rwa [neg_neg, neg_neg]
  · rintro ⟨s, t, hs, ht, hne, h⟩
    refine ⟨-s, -t, ?_, ?_, fun h' => hne ((hneg s t).1 h'), ?_⟩
    · rw [hcurve, neg_neg, hs]
    · rw [hcurve, neg_neg, ht]
    · exact (key s t (hs.trans ht.symm) hne).2 h
  · rintro ⟨s, t, hs, ht, hne⟩
    rw [hcurve] at hs ht
    exact ⟨-s, -t, hs, ht, fun h' => hne ((hneg s t).1 h')⟩
  · rintro ⟨s, t, hs, ht, hne⟩
    refine ⟨-s, -t, ?_, ?_, fun h' => hne ((hneg s t).1 h')⟩
    · rw [hcurve, neg_neg, hs]
    · rw [hcurve, neg_neg, ht]

/-- A component of a marked diagram crosses itself in finitely many points only: finitely many
points have a non-zero sign. -/
theorem finite_support_selfSign (D : MarkedDiagram J F n) (i : Fin n) :
    (Function.support (D.selfSign i)).Finite := by
  have := D.t2Space
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin := Manifold.finite_crossingParams (I := J) hT (n := ∞) (by simp) D.toFun D.contMDiff
    D.periodic D.mfderiv_ne_zero' fun _ _ _ _ h hne => D.transversal h hne
  refine (hfin.image fun x : Fin n × ℝ => D x.1 x.2).subset fun x hx => ?_
  by_contra hcon
  refine hx (selfSign_eq_zero D i x fun s t hs ht => ?_)
  by_contra hne
  have hs0 := toIcoMod_mem_Ico hT 0 s
  rw [zero_add] at hs0
  have h1 := self_sub_toIcoDiv_zsmul hT 0 s
  have es : D i (toIcoMod hT 0 s) = D i s := by rw [← h1, (D.periodic i).sub_zsmul_eq]
  refine hcon ⟨(i, toIcoMod hT 0 s), ⟨hs0, i, t, es.trans (hs.trans ht.symm), ?_⟩, es.trans hs⟩
  rintro ⟨-, k, hk⟩
  refine hne ⟨rfl, k + toIcoDiv hT 0 s, ?_⟩
  simp only [zsmul_eq_mul] at h1
  have hk' : toIcoMod hT 0 s - t = k * (2 * Real.pi) := hk
  push_cast
  linarith

/-- The Tait number is an honest finite sum, over the finitely many points with a non-zero sign:
the value that a sum with infinite support would be given is never used. -/
theorem tait_eq_sum (D : MarkedDiagram J F n) (i : Fin n) :
    D.tait i = ∑ x ∈ (finite_support_selfSign D i).toFinset, D.selfSign i x :=
  finsum_eq_sum _ (finite_support_selfSign D i)

/-! ### The Tait number and the writhe -/

/-- The marks are the same at the same point of a circle. -/
theorem isAhead_iff_isAhead_of_sameParam (D : MarkedDiagram J F n) {i : Fin n} {s t : ℝ}
    (h : SameParam i i s t) : D.IsAhead i s ↔ D.IsAhead i t := by
  obtain ⟨-, k, hk⟩ := h
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs, isAhead_add_int_mul]

open Classical in
/-- The sign of a vertex at which a component crosses itself, from the two parameters of the
vertex: `1` if the marked corner is bounded by two half-branches ahead or by two half-branches
behind, and `-1` otherwise. -/
theorem selfSign_of_vertex (D : MarkedDiagram J F n) {i : Fin n} {s t : ℝ} (h : D i s = D i t)
    (hne : ¬ SameParam i i s t) :
    D.selfSign i (D i s) = if (D.IsAhead i s ↔ D.IsAhead i t) then 1 else -1 := by
  unfold selfSign
  by_cases hab : (D.IsAhead i s ↔ D.IsAhead i t)
  · rw [if_pos ⟨s, t, rfl, h.symm, hne, hab⟩, if_pos hab]
  · rw [if_neg, if_pos ⟨s, t, rfl, h.symm, hne⟩, if_neg hab]
    rintro ⟨s', t', hs', ht', hne', hab'⟩
    rcases sameParam_of_vertex D h hne hs' with h1 | h1 <;>
      rcases sameParam_of_vertex D h hne ht' with h2 | h2
    · exact hne' (h1.trans h2.symm)
    · rw [isAhead_iff_isAhead_of_sameParam D h1, isAhead_iff_isAhead_of_sameParam D h2] at hab'
      exact hab hab'
    · rw [isAhead_iff_isAhead_of_sameParam D h1, isAhead_iff_isAhead_of_sameParam D h2] at hab'
      exact hab hab'.symm
    · exact hne' (h1.trans h2.symm)

open Classical in
/-- The sign recording a mark is `1` or `-1`, and two such signs have the product `1` exactly
when the two marks agree. -/
theorem aheadSign_mul_eq_ite (D : MarkedDiagram J F n) (i : Fin n) (s t : ℝ) :
    D.aheadSign i s * D.aheadSign i t = if (D.IsAhead i s ↔ D.IsAhead i t) then 1 else -1 := by
  unfold aheadSign
  by_cases hs : D.IsAhead i s <;> by_cases ht : D.IsAhead i t <;> simp [hs, ht]

open Classical in
/-- **The Tait number is the writhe of the plane diagram which the marked corners stand for.**
Let `D` be a marked diagram with one component in the plane and let `P` be a plane diagram on the
same curve such that at every vertex the branch passing over is the one whose half-branch on the
boundary of the marked corner is turned onto the other half-branch on that boundary
counterclockwise, through the marked corner: the marked corner and the opposite corner are the
two corners which the upper branch sweeps when it is turned counterclockwise onto the lower
branch.  Then the Tait number of `D` is the writhe of `P`, i.e. the count of positive crossings of `P`
minus the count of negative ones, for the right-hand rule. -/
theorem tait_eq_writhe
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (P : PlaneDiagram 1) (hP : ∀ t, P 0 t = D 0 t)
    (hover : ∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t →
      (P.IsOver 0 s ↔ 0 < planeDet (D.aheadSign 0 s • deriv (D 0) s)
        (D.aheadSign 0 t • deriv (D 0) t))) :
    D.tait 0 = P.writhe := by
  have hfun : P 0 = D 0 := funext hP
  have hdet : ∀ (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)),
      planeDet (a • v) (b • w) = a * b * planeDet v w := fun a b v w => by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  unfold tait PlaneDiagram.writhe
  rw [finsum_mem_inter_support_eq' _ P.crossings Set.univ fun x hx => by
    simp only [Set.mem_univ, iff_true]
    by_contra hc
    exact hx (P.localWrithe_eq_zero hc), finsum_mem_univ]
  refine finsum_congr fun x => ?_
  by_cases hx : x ∈ P.crossings
  · obtain ⟨i, j, s, t, hs, ht, hne⟩ := hx
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hst : D 0 s = D 0 t := by rw [← hP, ← hP, hs, ht]
    have hPst : P 0 s = P 0 t := hs.trans ht.symm
    have hd := P.planeDet_deriv_ne_zero hPst hne
    have ho := hover s t hst hne
    rw [hdet, aheadSign_mul_eq_ite, ← hfun] at ho
    have hx : x = D 0 s := by rw [← hP, hs]
    rw [hx, selfSign_of_vertex D hst hne]
    by_cases hover_s : P.IsOver 0 s
    · rw [← hP s, P.localWrithe_of_over hPst hne hover_s]
      have hpos := ho.1 hover_s
      by_cases hab : (D.IsAhead 0 s ↔ D.IsAhead 0 t)
      · rw [if_pos hab] at hpos ⊢
        rw [if_pos (by linarith)]
      · rw [if_neg hab] at hpos ⊢
        rw [if_neg (by linarith)]
    · have hover_t : P.IsOver 0 t := not_not.1 fun hu => hover_s ((P.isOver_xor hPst hne).2 hu)
      have hne' : ¬ SameParam (0 : Fin 1) 0 t s := fun h => hne h.symm
      have hneg : ¬ 0 < (if (D.IsAhead 0 s ↔ D.IsAhead 0 t) then (1 : ℝ) else -1) *
          planeDet (deriv (P 0) s) (deriv (P 0) t) := fun h => hover_s (ho.2 h)
      rw [← hP s, hPst, P.localWrithe_of_over hPst.symm hne' hover_t,
        planeDet_swap (deriv (P 0) s) (deriv (P 0) t)]
      by_cases hab : (D.IsAhead 0 s ↔ D.IsAhead 0 t)
      · rw [if_pos hab] at hneg ⊢
        have h1 : planeDet (deriv (P 0) s) (deriv (P 0) t) < 0 :=
          lt_of_le_of_ne (by linarith) hd
        rw [if_pos (by linarith)]
      · rw [if_neg hab] at hneg ⊢
        have h1 : 0 < planeDet (deriv (P 0) s) (deriv (P 0) t) :=
          lt_of_le_of_ne (by linarith) (Ne.symm hd)
        rw [if_neg (by linarith)]
  · rw [P.localWrithe_eq_zero hx]
    refine selfSign_eq_zero D 0 x fun s t hs ht => ?_
    by_contra hne
    exact hx ⟨0, 0, s, t, (hP s).trans hs, (hP t).trans ht, hne⟩

/-- The figure-eight curve as a plane diagram: at its crossing, the origin, the branch through
the parameter `0` passes over the branch through the parameter `π` if `a = b`, and the branch
through `π` passes over the branch through `0` otherwise. -/
noncomputable def eightPlane (a b : Bool) : PlaneDiagram 1 where
  toFun := fun _ => eightCurve
  contDiff' := fun _ => contDiff_eightCurve
  periodic' := fun _ => periodic_eightCurve
  deriv_ne_zero' := fun _ => deriv_eightCurve_ne_zero
  transversal' := eightCurve_transversal_fin
  no_triple' := eightCurve_no_triple_fin
  IsOver := fun _ s => Real.sin s = 0 ∧ (Real.cos s = 1 ∧ a = b ∨ Real.cos s = -1 ∧ a ≠ b)
  isOver_periodic' := fun _ t => by simp only [Real.sin_add_two_pi, Real.cos_add_two_pi]
  isOver_crossing' := fun i _ h => eightCurve_vertex_fin i h.1
  isOver_xor' := fun i j s t h hne => by
    obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) h hne
    rcases exists_int_of_sin_eq_zero hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h2 : Real.cos t = -1 := by linarith
      have h3 : ¬ (1 : ℝ) = -1 := by norm_num
      have h4 : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [hs, ht, h1, h2, h3, h4]
    · have h2 : Real.cos t = 1 := by linarith
      have h3 : ¬ (1 : ℝ) = -1 := by norm_num
      have h4 : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [hs, ht, h1, h2, h3, h4]

/-- The curve of the plane diagram `eightPlane a b` is the figure-eight curve. -/
theorem eightPlane_apply (a b : Bool) (t : ℝ) :
    eightPlane a b 0 t = !₂[Real.sin t, Real.sin (2 * t)] := rfl

/-- The plane diagram `eightPlane a b` is the one which the marked corner of `eight a b` stands
for: at the vertex, the branch passing over is the one whose half-branch on the boundary of the
marked corner is turned counterclockwise, through the marked corner, onto the half-branch of the
other branch on that boundary. -/
theorem isOver_eightPlane_iff (a b : Bool) {s t : ℝ} (h : eightCurve s = eightCurve t)
    (hne : ¬ SameParam (0 : Fin 1) 0 s t) :
    (eightPlane a b).IsOver 0 s ↔
      0 < planeDet ((eight a b).aheadSign 0 s • deriv eightCurve s)
        ((eight a b).aheadSign 0 t • deriv eightCurve t) := by
  obtain ⟨hs, ht, hc⟩ := eightCurve_eq_of_not_sameParam rfl h hne
  have h3 : ¬ (1 : ℝ) = -1 := by norm_num
  have h4 : ¬ (-1 : ℝ) = 1 := by norm_num
  have hA : ∀ u, (eight a b).IsAhead 0 u ↔
      Real.sin u = 0 ∧ (Real.cos u = 1 ∧ a = true ∨ Real.cos u = -1 ∧ b = true) := fun _ => Iff.rfl
  have hO : (eightPlane a b).IsOver 0 s ↔
      Real.sin s = 0 ∧ (Real.cos s = 1 ∧ a = b ∨ Real.cos s = -1 ∧ a ≠ b) := Iff.rfl
  rw [hO, deriv_eightCurve_of_sin_eq_zero hs, deriv_eightCurve_of_sin_eq_zero ht]
  unfold aheadSign
  simp only [hA, planeDet, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rcases exists_int_of_sin_eq_zero hs with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h2 : Real.cos t = -1 := by linarith
    cases a <;> cases b <;> simp [hs, ht, h1, h2, h3, h4]
  · have h2 : Real.cos t = 1 := by linarith
    cases a <;> cases b <;> simp [hs, ht, h1, h2, h3, h4]

/-- The Tait number of the figure-eight with any marking is the writhe of the plane diagram which
the marking stands for. -/
theorem tait_eight_eq_writhe (a b : Bool) : (eight a b).tait 0 = (eightPlane a b).writhe :=
  tait_eq_writhe (eight a b) (eightPlane a b) (fun _ => rfl) fun _ _ h hne =>
    isOver_eightPlane_iff a b h hne

/-- The only crossing of the plane diagram `eightPlane a b` is the origin. -/
theorem crossings_eightPlane (a b : Bool) : (eightPlane a b).crossings = {0} := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    have h : eightCurve s = eightCurve t := hs.trans ht.symm
    exact hs.symm.trans
      (eightCurve_of_sin_eq_zero (eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) h hne).1)
  · rintro rfl
    have hv := eightCurve_zero_pi (0 : Fin 1) 0
    exact ⟨0, 0, 0, Real.pi, hv.1, hv.2.1, hv.2.2⟩

/-- The velocities of the two branches of the figure-eight at its crossing: `(1, 2)` at the
parameter `0` and `(-1, 2)` at the parameter `π`, which points to the left of the first. -/
theorem deriv_eightPlane (a b : Bool) :
    deriv (eightPlane a b 0) 0 = !₂[1, 2] ∧ deriv (eightPlane a b 0) Real.pi = !₂[-1, 2] ∧
      planeDet (deriv (eightPlane a b 0) 0) (deriv (eightPlane a b 0) Real.pi) = 4 := by
  have h0 : deriv (eightPlane a b 0) 0 = !₂[1, 2] := by
    have h := deriv_eightCurve_of_sin_eq_zero Real.sin_zero
    rwa [Real.cos_zero] at h
  have hpi : deriv (eightPlane a b 0) Real.pi = !₂[-1, 2] := by
    have h := deriv_eightCurve_of_sin_eq_zero Real.sin_pi
    rwa [Real.cos_pi] at h
  refine ⟨h0, hpi, ?_⟩
  rw [h0, hpi]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **A positive kink, computed on the plane diagram alone.**  In `eightPlane a a` the branch
through the parameter `0` passes over the branch through `π`, whose velocity points to the left
of the velocity of the upper branch: the crossing is positive for the right-hand rule and the
writhe is `1`.  This is the plane diagram of the markings `eight true true` and
`eight false false`, whose marked corner lies between the two half-branches ahead of the vertex
or between the two half-branches behind it. -/
theorem writhe_eightPlane_of_eq (a : Bool) :
    (eightPlane a a).IsOver 0 0 ∧ ¬ (eightPlane a a).IsOver 0 Real.pi ∧
      (eightPlane a a).localWrithe 0 = 1 ∧ (eightPlane a a).writhe = 1 := by
  have hv := eightCurve_zero_pi (0 : Fin 1) 0
  have ho : (eightPlane a a).IsOver 0 0 := ⟨Real.sin_zero, Or.inl ⟨Real.cos_zero, rfl⟩⟩
  have h : eightPlane a a 0 0 = eightPlane a a 0 Real.pi := hv.1.trans hv.2.1.symm
  have hu : ¬ (eightPlane a a).IsOver 0 Real.pi := ((eightPlane a a).isOver_xor h hv.2.2).1 ho
  have hl : (eightPlane a a).localWrithe 0 = 1 := by
    have h1 := (eightPlane a a).localWrithe_of_over h hv.2.2 ho
    rw [(deriv_eightPlane a a).2.2, if_pos (by norm_num)] at h1
    rw [← h1]
    exact congrArg _ hv.1.symm
  exact ⟨ho, hu, hl, by
    rw [PlaneDiagram.writhe, crossings_eightPlane, finsum_mem_singleton, hl]⟩

/-- **A negative kink, computed on the plane diagram alone.**  In `eightPlane a b` with `a ≠ b`
the branch through the parameter `π` passes over the branch through `0`, whose velocity points to
the right of the velocity of the upper branch: the crossing is negative and the writhe is `-1`.
This is the plane diagram of the markings `eight true false` and `eight false true`, whose marked
corner lies between a half-branch ahead of the vertex and a half-branch behind it. -/
theorem writhe_eightPlane_of_ne {a b : Bool} (hab : a ≠ b) :
    (eightPlane a b).IsOver 0 Real.pi ∧ ¬ (eightPlane a b).IsOver 0 0 ∧
      (eightPlane a b).localWrithe 0 = -1 ∧ (eightPlane a b).writhe = -1 := by
  have hv := eightCurve_zero_pi (0 : Fin 1) 0
  have hne : ¬ SameParam (0 : Fin 1) 0 Real.pi 0 := fun h => hv.2.2 h.symm
  have ho : (eightPlane a b).IsOver 0 Real.pi := ⟨Real.sin_pi, Or.inr ⟨Real.cos_pi, hab⟩⟩
  have h : eightPlane a b 0 Real.pi = eightPlane a b 0 0 := hv.2.1.trans hv.1.symm
  have hu : ¬ (eightPlane a b).IsOver 0 0 := ((eightPlane a b).isOver_xor h hne).1 ho
  have hl : (eightPlane a b).localWrithe 0 = -1 := by
    have h1 := (eightPlane a b).localWrithe_of_over h hne ho
    rw [planeDet_swap, (deriv_eightPlane a b).2.2, if_neg (by norm_num)] at h1
    rw [← h1]
    exact congrArg _ hv.2.1.symm
  exact ⟨ho, hu, hl, by
    rw [PlaneDiagram.writhe, crossings_eightPlane, finsum_mem_singleton, hl]⟩

/-! ### The diagram as a subset of the surface -/

/-- **A marked diagram gives a link diagram in the sense of `Skein.SurfaceDiagram`**, the form of
the definition which records the image of the curves and the germ of the marked pair of opposite
corners at each vertex.  For a marked diagram `D` on a Hausdorff surface `S`, possibly with
boundary, and a set `B` of marked points there is such a diagram whose underlying set is the
union of the curves of `D`, whose crossings are the vertices of `D`, and whose marked pair of
corners at each vertex is the corner which `D` marks together with the opposite corner: for
every way of writing the vertex as `D i s = D j t` there are smooth local coordinates in which
the marked pair is the open first and third quadrants and the positive half-axes are the
half-branches of the `i`-th and of the `j`-th curve which `D` records as bounding its marked
corner. -/
theorem exists_surfaceDiagram_eq_iUnion_range {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ}
    (D : MarkedDiagram (𝓡∂ 2) S n) (B : Set S) :
    ∃ K : Skein.SurfaceDiagram B,
      K.carrier = ⋃ k, Set.range (D k) ∧
      K.crossings = {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t} ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
          Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
          K.mark (D i s) =
            ((fun q => 0 < e q 0 * e q 1 : S → Prop) : Filter.Germ (nhds (D i s)) Prop) ∧
          ∀ᶠ τ in nhds (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
            e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] :=
  D.exists_surfaceDiagram B

/-! ### The opposite corner -/

open Classical in
/-- The Tait numbers do not depend on which of two opposite corners is marked.  Let `D'` have
the curves of `D`, and let its marks at the two parameters of each vertex be both the marks of
`D` or both the other ones, so that at each vertex `D'` marks the corner which `D` marks or the
opposite corner.  Then `D'` and `D` have the same Tait numbers. -/
theorem tait_eq_of_opposite (D D' : MarkedDiagram J F n) (hcurve : ∀ i t, D' i t = D i t)
    (hmark : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ((D'.IsAhead i s ↔ D.IsAhead i s) ↔ (D'.IsAhead j t ↔ D.IsAhead j t))) (i : Fin n) :
    D'.tait i = D.tait i := by
  have key : ∀ s t, D i s = D i t → ¬ SameParam i i s t →
      ((D'.IsAhead i s ↔ D'.IsAhead i t) ↔ (D.IsAhead i s ↔ D.IsAhead i t)) := by
    intro s t h hne
    have h1 := hmark i i s t h hne
    tauto
  unfold tait
  congr 1
  funext x
  unfold selfSign
  refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
  · rintro ⟨s, t, hs, ht, hne, h⟩
    rw [hcurve] at hs ht
    exact ⟨s, t, hs, ht, hne, (key s t (hs.trans ht.symm) hne).1 h⟩
  · rintro ⟨s, t, hs, ht, hne, h⟩
    exact ⟨s, t, (hcurve i s).trans hs, (hcurve i t).trans ht, hne,
      (key s t (hs.trans ht.symm) hne).2 h⟩
  · rintro ⟨s, t, hs, ht, hne⟩
    rw [hcurve] at hs ht
    exact ⟨s, t, hs, ht, hne⟩
  · rintro ⟨s, t, hs, ht, hne⟩
    exact ⟨s, t, (hcurve i s).trans hs, (hcurve i t).trans ht, hne⟩

/-- **The marked corner and the opposite corner stand for the same crossing.**  Let `D` and `D'`
be marked diagrams on a surface `S` with the same curves, and let the marks of `D'` at the two
parameters of each vertex be both the marks of `D` or both the other ones, so that at each vertex
`D'` marks the corner which `D` marks or the opposite corner.  Then a link diagram `K` in the
sense of `Skein.SurfaceDiagram` which has the marked corners of `D`, in the sense of
`exists_surfaceDiagram_eq_iUnion_range`, has the marked corners of `D'` as well: if for every
way of writing a vertex as `D i s = D j t` the marked pair of corners of `K` is the pair of the
open first and third quadrants in smooth local coordinates in which the positive half-axes are
the half-branches recorded by `D` as bounding its marked corner, then the same holds for `D'`.
So `D` and `D'` have the same link diagrams. -/
theorem surfaceDiagram_mark_of_opposite {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}
    (D D' : MarkedDiagram (𝓡∂ 2) S n) (hcurve : ∀ i t, D' i t = D i t)
    (hmark : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ((D'.IsAhead i s ↔ D.IsAhead i s) ↔ (D'.IsAhead j t ↔ D.IsAhead j t)))
    {B : Set S} (K : Skein.SurfaceDiagram B)
    (hK : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
        Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
        K.mark (D i s) =
          ((fun q => 0 < e q 0 * e q 1 : S → Prop) : Filter.Germ (nhds (D i s)) Prop) ∧
        ∀ᶠ τ in nhds (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ]) :
    ∀ i j s t, D' i s = D' j t → ¬ SameParam i j s t →
      ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
        Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ D' i s ∈ e.source ∧
        K.mark (D' i s) =
          ((fun q => 0 < e q 0 * e q 1 : S → Prop) : Filter.Germ (nhds (D' i s)) Prop) ∧
        ∀ᶠ τ in nhds (0 : ℝ), e (D' i (s + D'.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (D' j (t + D'.aheadSign j t * τ)) = !₂[0, τ] := by
  classical
  intro i j s t h hne
  rw [hcurve i s, hcurve j t] at h
  obtain ⟨e, he, hmem, hm, hev⟩ := hK i j s t h hne
  have hsign : ∀ (k : Fin n) (u : ℝ), (D'.IsAhead k u ↔ D.IsAhead k u) →
      D'.aheadSign k u = D.aheadSign k u := by
    intro k u hku
    unfold aheadSign
    exact if_congr hku rfl rfl
  have hsign' : ∀ (k : Fin n) (u : ℝ), ¬ (D'.IsAhead k u ↔ D.IsAhead k u) →
      D'.aheadSign k u = -D.aheadSign k u := by
    intro k u hku
    unfold aheadSign
    by_cases h1 : D.IsAhead k u
    · have h2 : ¬ D'.IsAhead k u := fun h2 => hku ⟨fun _ => h1, fun _ => h2⟩
      rw [if_pos h1, if_neg h2]
    · have h2 : D'.IsAhead k u := by
        by_contra h2
        exact hku ⟨fun h3 => (h2 h3).elim, fun h3 => (h1 h3).elim⟩
      rw [if_neg h1, if_pos h2, neg_neg]
  rw [hcurve i s]
  by_cases hc : D'.IsAhead i s ↔ D.IsAhead i s
  · refine ⟨e, he, hmem, hm, ?_⟩
    filter_upwards [hev] with τ hτ
    rw [hcurve, hcurve, hsign i s hc, hsign j t ((hmark i j s t h hne).1 hc)]
    exact hτ
  · have hc' : ¬ (D'.IsAhead j t ↔ D.IsAhead j t) := fun h' => hc ((hmark i j s t h hne).2 h')
    refine ⟨e.transHomeomorph (ContinuousLinearEquiv.neg ℝ).toHomeomorph, he.transLinear _, hmem,
      ?_, ?_⟩
    · rw [hm]
      congr 1
      funext q
      show (0 < e q 0 * e q 1) = (0 < (-e q) 0 * (-e q) 1)
      simp
    · have hneg : Filter.Tendsto (fun τ : ℝ => -τ) (nhds 0) (nhds 0) := by
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      filter_upwards [hneg.eventually hev] with τ hτ
      rw [hcurve, hcurve, hsign' i s hc, hsign' j t hc']
      constructor
      · show -(e (D i (s + -D.aheadSign i s * τ))) = _
        rw [neg_mul, ← mul_neg, hτ.1]
        ext k
        fin_cases k <;> simp
      · show -(e (D j (t + -D.aheadSign j t * τ))) = _
        rw [neg_mul, ← mul_neg, hτ.2]
        ext k
        fin_cases k <;> simp

/-- **Opposite corners give the same link diagram, and the link diagram of a marked diagram is
unique.**  Let `D` and `D'` be marked diagrams on a surface `S` with the same curves, and let the
marks of `D'` at the two parameters of each vertex be both the marks of `D` or both the other
ones, so that at each vertex `D'` marks the corner which `D` marks or the opposite corner.  Let
`K` be a link diagram of `D` and `K'` a link diagram of `D'`, in the sense of
`exists_surfaceDiagram_eq_iUnion_range`: the underlying set is the union of the curves, the
crossings are the vertices, and the marked pairs of corners are given by the marked corners.
Then `K = K'`.  For `D' = D` this says that the link diagram of a marked diagram is unique. -/
theorem surfaceDiagram_eq_of_opposite {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}
    (D D' : MarkedDiagram (𝓡∂ 2) S n) (hcurve : ∀ i t, D' i t = D i t)
    (hmark : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ((D'.IsAhead i s ↔ D.IsAhead i s) ↔ (D'.IsAhead j t ↔ D.IsAhead j t)))
    {B : Set S} (K K' : Skein.SurfaceDiagram B)
    (hc : K.carrier = ⋃ k, Set.range (D k)) (hc' : K'.carrier = ⋃ k, Set.range (D' k))
    (hx : K.crossings = {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t})
    (hx' : K'.crossings = {x | ∃ i j s t, D' i s = x ∧ D' j t = x ∧ ¬ SameParam i j s t})
    (hm : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
        Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
        K.mark (D i s) =
          ((fun q => 0 < e q 0 * e q 1 : S → Prop) : Filter.Germ (nhds (D i s)) Prop) ∧
        ∀ᶠ τ in nhds (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ])
    (hm' : ∀ i j s t, D' i s = D' j t → ¬ SameParam i j s t →
      ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
        Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ D' i s ∈ e.source ∧
        K'.mark (D' i s) =
          ((fun q => 0 < e q 0 * e q 1 : S → Prop) : Filter.Germ (nhds (D' i s)) Prop) ∧
        ∀ᶠ τ in nhds (0 : ℝ), e (D' i (s + D'.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (D' j (t + D'.aheadSign j t * τ)) = !₂[0, τ]) :
    K = K' := by
  have hmark' : ∀ i j s t, D' i s = D' j t → ¬ SameParam i j s t →
      ((D.IsAhead i s ↔ D'.IsAhead i s) ↔ (D.IsAhead j t ↔ D'.IsAhead j t)) := by
    intro i j s t h hne
    rw [hcurve, hcurve] at h
    rw [iff_comm (a := D.IsAhead i s), iff_comm (a := D.IsAhead j t)]
    exact hmark i j s t h hne
  have hm'' := surfaceDiagram_mark_of_opposite D' D (fun i t => (hcurve i t).symm) hmark' K' hm'
  have hfun : ∀ i, D' i = D i := fun i => funext (hcurve i)
  refine D.eq_of_surfaceDiagram ?_ hx ?_ hm hm''
  · rw [hc, hc']
    exact Set.iUnion_congr fun k => by rw [hfun k]
  · rw [hx']
    ext x
    simp only [Set.mem_ofPred_eq, hcurve]

end MarkedDiagram

end Diagram

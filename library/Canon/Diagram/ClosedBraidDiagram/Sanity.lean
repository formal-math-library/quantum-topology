/-
Tests for closed braid diagrams, winding numbers one and nested curves.
-/
import Canon.Diagram.ClosedBraidDiagram
import Canon.Lemmas.Diagram.ClosedBraid.CircleAngle
import Canon.Lemmas.Diagram.DoubleTurn
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneNested
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlanePictures
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `IsClosedBraidDiagram`, `WindsOnceAround` and `IsNestedFamily`

* The round circle is a closed 1-braid diagram about its centre, and the curve
  `t ↦ (2 + cos t) (cos 2t, sin 2t)`, with one crossing, a closed 2-braid diagram.
* The circle run clockwise, and the circle seen from an outside point, are no closed braid
  diagrams; the double turn does not wind once.
* Two concentric circles are a closed 2-braid diagram with two components; the number of strands
  of a closed braid diagram is unique, and the empty diagram has none.
* Two concentric circles are nested, two circles side by side are not, also not inside a third
  one; nested curves are disjoint and every subfamily of a nested family is nested.  A curve with
  a double point, a torn one and a line are no nested family; the set enclosed by a simple closed
  curve is its interior, and the interiors of nested curves increase.
* Winding once depends neither on the angle nor on the homotopy class of the curve off the point;
  a unit circle winds once exactly around the points inside it, and a closed braid diagram of a
  knot winds once exactly when it has one strand.
-/

noncomputable section

namespace Diagram

open scoped ContDiff

open Set Example

namespace ClosedBraidDiagramSanity

/-! ### Polar coordinates -/

theorem polarPoint_apply_zero (O : EuclideanSpace ℝ (Fin 2)) (r φ : ℝ) :
    polarPoint O r φ 0 = O 0 + r * Real.cos φ := by
  simp [polarPoint]

theorem polarPoint_apply_one (O : EuclideanSpace ℝ (Fin 2)) (r φ : ℝ) :
    polarPoint O r φ 1 = O 1 + r * Real.sin φ := by
  simp [polarPoint]

/-- Value. A point of the plane other than `O` has one distance from `O`, and one angle up to
`2π`. -/
theorem polarPoint_inj {O : EuclideanSpace ℝ (Fin 2)} {r r' a b : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : polarPoint O r a = polarPoint O r' b) :
    r = r' ∧ ∃ k : ℤ, a - b = k * (2 * Real.pi) :=
  polar_inj hr hr' (add_left_cancel h)

/-- Property. Two continuous polar angles along one curve differ by a constant. -/
theorem angle_sub_const {O : EuclideanSpace ℝ (Fin 2)} {ρ ρ' θ θ' : ℝ → ℝ} (hθ : Continuous θ)
    (hθ' : Continuous θ') (hρ : ∀ t, 0 < ρ t) (hρ' : ∀ t, 0 < ρ' t)
    (h : ∀ t, polarPoint O (ρ t) (θ t) = polarPoint O (ρ' t) (θ' t)) (t : ℝ) :
    θ t - θ' t = θ 0 - θ' 0 :=
  polar_angle_sub_const hθ hθ' hρ hρ' (fun u => add_left_cancel (h u)) t

/-- The round circle in polar coordinates about its centre. -/
theorem roundCurve_eq_polarPoint (t : ℝ) : roundCurve t = polarPoint 0 1 t := by
  simp [polarPoint, roundCurve]

/-! ### The round circle -/

/-- Example. The round circle is a closed 1-braid diagram about its centre. -/
theorem isClosedBraidDiagram_roundPlane : Example.roundPlane.IsClosedBraidDiagram 0 1 := by
  refine ⟨fun i => ⟨fun _ => 1, id, continuous_id, strictMono_id,
    fun t => ⟨one_pos, roundCurve_eq_polarPoint t⟩⟩, fun φ _ => ?_⟩
  have hset : {q | (∃ r, 0 < r ∧ q = polarPoint 0 r φ) ∧ ∃ i t, Example.roundPlane i t = q} =
      {polarPoint 0 1 φ} := by
    ext q
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
      rw [Example.roundPlane_apply, roundCurve_eq_polarPoint] at ht
      rw [mem_singleton_iff, (polarPoint_inj one_pos hr ht).1]
    · rintro rfl
      exact ⟨⟨1, one_pos, rfl⟩, 0, φ, by rw [Example.roundPlane_apply, roundCurve_eq_polarPoint]⟩
  rw [hset, Set.encard_singleton]
  rfl

/-- Non-example. The round circle is not a closed 2-braid diagram about its centre. -/
theorem not_isClosedBraidDiagram_roundPlane_two :
    ¬ Example.roundPlane.IsClosedBraidDiagram 0 2 := by
  intro h
  have hφ : ∀ r, 0 < r → polarPoint 0 r 0 ∉ Example.roundPlane.crossings := fun r _ => by
    rw [Example.roundPlane_crossings]
    exact notMem_empty _
  have h1 := (isClosedBraidDiagram_roundPlane.2 0 hφ).symm.trans (h.2 0 hφ)
  norm_num at h1

/-- Example. The round circle winds once around its centre. -/
theorem windsOnceAround_roundCurve : WindsOnceAround roundCurve 0 :=
  ⟨contDiff_roundCurve.continuous, periodic_roundCurve, fun _ => 1, id, continuous_id, fun _ => rfl, fun t => ⟨one_pos, roundCurve_eq_polarPoint t⟩⟩

/-- Non-example. The round circle run clockwise is no closed braid diagram about its centre and
does not wind once counterclockwise around it. -/
theorem not_isClosedBraidDiagram_clockwise (n : ℕ) :
    ¬ Example.roundPlane.reverse.IsClosedBraidDiagram 0 n ∧
      ¬ WindsOnceAround (fun t => roundCurve (-t)) 0 := by
  have key : ∀ (ρ θ : ℝ → ℝ), Continuous θ → (∀ t, 0 < ρ t ∧ roundCurve (-t) =
      polarPoint 0 (ρ t) (θ t)) → ∀ t, θ t = θ 0 - t := by
    intro ρ θ hc h t
    have := angle_sub_const (ρ' := fun _ => 1) hc continuous_neg (fun t => (h t).1)
      (fun _ => one_pos) (fun t => (h t).2.symm.trans (roundCurve_eq_polarPoint (-t))) t
    simp at this
    linarith
  constructor
  · intro h
    obtain ⟨ρ, θ, hc, hm, hp⟩ := h.1 0
    have h1 := key ρ θ hc (fun t => ⟨(hp t).1, (hp t).2⟩) 1
    have h2 := hm (show (0 : ℝ) < 1 from one_pos)
    linarith
  · rintro ⟨-, -, ρ, θ, hc, hper, hp⟩
    have h1 := key ρ θ hc hp (0 + 2 * Real.pi)
    have h2 := hper 0
    have := Real.pi_pos
    linarith

/-- Non-example. Seen from the point `(2, 0)` outside, the round circle is no closed braid
diagram, and does not wind once around that point. -/
theorem not_isClosedBraidDiagram_outside (n : ℕ) :
    ¬ Example.roundPlane.IsClosedBraidDiagram !₂[2, 0] n ∧
      ¬ WindsOnceAround roundCurve !₂[2, 0] := by
  have key : ∀ (ρ θ : ℝ → ℝ), Continuous θ →
      (∀ t, 0 < ρ t ∧ roundCurve t = polarPoint !₂[2, 0] (ρ t) (θ t)) →
      ∀ t, θ 0 + 2 * Real.pi ≤ θ t → 0 ≤ t → False := by
    intro ρ θ hc h t hle ht
    have hneg : ∀ u, Real.cos (θ u) < 0 := by
      intro u
      have h0 := congrFun (congrArg WithLp.ofLp (h u).2) 0
      change roundCurve u 0 = polarPoint !₂[2, 0] (ρ u) (θ u) 0 at h0
      rw [roundCurve_apply_zero, polarPoint_apply_zero] at h0
      simp at h0
      by_contra hcon
      have := mul_nonneg (h u).1.le (not_lt.1 hcon)
      linarith [Real.cos_le_one u]
    set m : ℤ := ⌈θ 0 / (2 * Real.pi)⌉ with hm
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 : θ 0 ≤ m * (2 * Real.pi) := (div_le_iff₀ hpi).1 (Int.le_ceil _)
    have h2 : (m : ℝ) * (2 * Real.pi) < θ 0 + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (θ 0 / (2 * Real.pi))) hpi
      rwa [add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc ht hc.continuousOn
      (show (m : ℝ) * (2 * Real.pi) ∈ Icc (θ 0) (θ t) from ⟨h1, by linarith⟩)
    have := hneg u
    rw [hu, Real.cos_int_mul_two_pi] at this
    linarith
  constructor
  · intro h
    obtain ⟨ρ, θ, hc, hm, hp⟩ := h.1 0
    have hp' : ∀ t, 0 < ρ t ∧ roundCurve t = polarPoint !₂[2, 0] (ρ t) (θ t) :=
      fun t => ⟨(hp t).1, (hp t).2⟩
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have e : polarPoint !₂[2, 0] (ρ (0 + 2 * Real.pi)) (θ (0 + 2 * Real.pi)) =
        polarPoint !₂[2, 0] (ρ 0) (θ 0) := by
      rw [← (hp' _).2, ← (hp' 0).2]
      exact periodic_roundCurve 0
    obtain ⟨k, hk⟩ := (polarPoint_inj (hp' _).1 (hp' 0).1 e).2
    have h3 := hm hpi
    simp only [zero_add] at hk
    have hk0 : (0 : ℝ) < k := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hpi.le
      linarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k from Int.cast_pos.1 hk0)
    exact key ρ θ hc hp' _ (by nlinarith) hpi.le
  · rintro ⟨-, -, ρ, θ, hc, hper, hp⟩
    exact key ρ θ hc hp (0 + 2 * Real.pi) (hper 0).ge (by positivity)

/-- Example. The round circle with the angle `t + 2 sin t`, which is not monotone, still winds
once around its centre. -/
theorem windsOnceAround_wobble :
    WindsOnceAround (fun t => roundCurve (t + 2 * Real.sin t)) 0 :=
  ⟨contDiff_roundCurve.continuous.comp (by fun_prop), fun t => by
      simp only [Real.sin_add_two_pi]
      rw [show t + 2 * Real.pi + 2 * Real.sin t = t + 2 * Real.sin t + 2 * Real.pi by ring]
      exact periodic_roundCurve _, fun _ => 1, fun t => t + 2 * Real.sin t, by fun_prop,
    fun t => by simp only [Real.sin_add_two_pi]; ring,
    fun t => ⟨one_pos, roundCurve_eq_polarPoint _⟩⟩

/-! ### A closed braid diagram with two strands -/

theorem doubleCurve_eq_polarPoint (t : ℝ) :
    doubleCurve t = polarPoint 0 (2 + Real.cos t) (2 * t) := by
  simp [doubleCurve, polarPoint, roundCurve]

/-- Example. The curve `t ↦ (2 + cos t) (cos 2t, sin 2t)` is a closed 2-braid diagram about the
origin, with one crossing, at `(-2, 0)`. -/
theorem isClosedBraidDiagram_doublePlane :
    doublePlane.IsClosedBraidDiagram 0 2 ∧ !₂[-2, 0] ∈ doublePlane.crossings := by
  refine ⟨⟨fun i => ⟨fun t => 2 + Real.cos t, fun t => 2 * t, continuous_const.mul continuous_id,
    strictMono_id.const_mul two_pos, fun t => ⟨two_add_cos_pos t, doubleCurve_eq_polarPoint t⟩⟩,
    fun φ hφ => ?_⟩, ?_⟩
  · have hset : {q | (∃ r, 0 < r ∧ q = polarPoint 0 r φ) ∧ ∃ i t, doublePlane i t = q} =
        {doubleCurve (φ / 2), doubleCurve (φ / 2 + Real.pi)} := by
      ext q
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
        rw [doublePlane_apply] at ht
        have ht' := ht
        rw [doubleCurve_eq_polarPoint] at ht'
        obtain ⟨-, k, hk⟩ := polarPoint_inj (two_add_cos_pos t) hr ht'
        rw [← ht]
        rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · left
          rw [show t = φ / 2 + j * (2 * Real.pi) by push_cast at hk; linarith]
          exact (doublePlane.periodic 0).int_mul j (φ / 2)
        · right
          rw [mem_singleton_iff,
            show t = φ / 2 + Real.pi + j * (2 * Real.pi) by push_cast at hk; linarith]
          exact (doublePlane.periodic 0).int_mul j (φ / 2 + Real.pi)
      · rintro (rfl | rfl)
        · exact ⟨⟨_, two_add_cos_pos (φ / 2), by rw [doubleCurve_eq_polarPoint]; ring_nf⟩, 0, _, rfl⟩
        · refine ⟨⟨_, two_add_cos_pos (φ / 2 + Real.pi), ?_⟩, 0, _, rfl⟩
          rw [doubleCurve_eq_polarPoint, mul_add, show 2 * (φ / 2) = φ by ring]
          simp [polarPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hne : doubleCurve (φ / 2) ≠ doubleCurve (φ / 2 + Real.pi) := by
      intro he
      refine hφ _ (two_add_cos_pos (φ / 2)) ⟨0, 0, φ / 2, φ / 2 + Real.pi, ?_, ?_,
        fun hp => not_exists_add_pi _ hp.2⟩
      · rw [doublePlane_apply, doubleCurve_eq_polarPoint]; ring_nf
      · rw [doublePlane_apply, ← he, doubleCurve_eq_polarPoint]; ring_nf
    rw [hset, Set.encard_pair hne]
    rfl
  · have e : !₂[(-2 : ℝ), 0] = polarPoint 0 2 Real.pi := by
      rw [polarPoint, zero_add]; ext i; fin_cases i <;> simp
    refine ⟨0, 0, Real.pi / 2, Real.pi / 2 + Real.pi, ?_, ?_, fun hp => not_exists_add_pi _ hp.2⟩
    · rw [doublePlane_apply, doubleCurve_eq_polarPoint, Real.cos_pi_div_two, e]; ring_nf
    · rw [doublePlane_apply, doubleCurve_eq_polarPoint, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero, e, mul_add, show 2 * (Real.pi / 2) = Real.pi by ring]
      simp [polarPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Non-example. The double turn does not wind once around the origin. -/
theorem not_windsOnceAround_doubleCurve : ¬ WindsOnceAround doubleCurve 0 := by
  rintro ⟨-, -, ρ, θ, hc, hper, hp⟩
  have h := angle_sub_const (ρ' := fun t => 2 + Real.cos t) (θ' := fun t => 2 * t) hc
    (continuous_const.mul continuous_id) (fun t => (hp t).1) two_add_cos_pos
    (fun t => (hp t).2.symm.trans (doubleCurve_eq_polarPoint t)) (0 + 2 * Real.pi)
  have := hper 0
  have := Real.pi_pos
  simp at h
  linarith [hper 0, show θ (2 * Real.pi) = θ (0 + 2 * Real.pi) by rw [zero_add]]

/-- Non-example. Winding once is weaker than turning steadily: the angle `t + 2 sin t` of
`windsOnceAround_wobble` does not increase. -/
theorem not_angleIncreases_wobble :
    ¬ AngleIncreases (fun t => roundCurve (t + 2 * Real.sin t)) 0 := by
  rintro ⟨ρ, θ, hc, hm, hp⟩
  have h := angle_sub_const (ρ' := fun _ => 1) (θ' := fun t => t + 2 * Real.sin t) hc
    (by fun_prop) (fun t => (hp t).1) (fun _ => one_pos)
    (fun t => (hp t).2.symm.trans (roundCurve_eq_polarPoint _))
  have h1 := h (Real.pi / 2)
  have h2 := h Real.pi
  have h3 := hm (show Real.pi / 2 < Real.pi by linarith [Real.pi_pos])
  simp at h1 h2
  linarith [Real.pi_le_four]

/-! ### A circle about another centre -/

/-- Example. A circle about any centre `c` is a closed 1-braid diagram about `c` and winds once
around it. -/
theorem isClosedBraidDiagram_movedRoundPlane (c : EuclideanSpace ℝ (Fin 2)) :
    (movedRoundPlane c).IsClosedBraidDiagram c 1 ∧
      WindsOnceAround (fun t => c + roundCurve t) c := by
  have e : ∀ t, c + roundCurve t = polarPoint c 1 t := fun t => by simp [polarPoint, roundCurve]
  refine ⟨⟨fun _ => ⟨fun _ => 1, id, continuous_id, strictMono_id, fun t => ⟨one_pos, e t⟩⟩,
    fun φ _ => ?_⟩, ⟨continuous_const.add contDiff_roundCurve.continuous,
      fun t => by simp only [periodic_roundCurve t], fun _ => 1, id, continuous_id, fun _ => rfl, fun t => ⟨one_pos, e t⟩⟩⟩
  have hset : {q | (∃ r, 0 < r ∧ q = polarPoint c r φ) ∧ ∃ i t, movedRoundPlane c i t = q} =
      {polarPoint c 1 φ} := by
    ext q
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
      rw [movedRoundPlane_apply, e] at ht
      rw [mem_singleton_iff, (polarPoint_inj one_pos hr ht).1]
    · rintro rfl
      exact ⟨⟨1, one_pos, rfl⟩, 0, φ, by rw [movedRoundPlane_apply, e]⟩
  rw [hset, Set.encard_singleton]
  rfl

/-! ### Several components and the number of strands -/

/-- Example. Two concentric circles, a diagram with two components, are a closed 2-braid diagram
about their centre. -/
theorem isClosedBraidDiagram_nestedPlane :
    Example.nestedPlane.IsClosedBraidDiagram 0 2 := by
  have e : ∀ (i : Fin 2) t, nestedCurve i t = polarPoint 0 ((i : ℝ) + 1) t := fun i t => by
    simp [nestedCurve, polarPoint, roundCurve]
  refine ⟨fun i => ⟨fun _ => (i : ℝ) + 1, id, continuous_id, strictMono_id,
    fun t => ⟨by positivity, e i t⟩⟩, fun φ _ => ?_⟩
  have hset : {q | (∃ r, 0 < r ∧ q = polarPoint 0 r φ) ∧ ∃ i t, Example.nestedPlane i t = q} =
      {polarPoint 0 1 φ, polarPoint 0 2 φ} := by
    ext q
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
      have ht' : nestedCurve i t = polarPoint 0 r φ := ht
      rw [e] at ht'
      rw [← (polarPoint_inj (by positivity) hr ht').1]
      fin_cases i
      · left; norm_num
      · right; norm_num
    · rintro (rfl | rfl)
      · refine ⟨⟨1, one_pos, rfl⟩, 0, φ, ?_⟩
        show nestedCurve 0 φ = _
        rw [e]; norm_num
      · refine ⟨⟨2, two_pos, rfl⟩, 1, φ, ?_⟩
        show nestedCurve 1 φ = _
        rw [e]; norm_num
  have hne : polarPoint 0 1 φ ≠ polarPoint 0 2 φ := fun h =>
    absurd (polarPoint_inj one_pos two_pos h).1 (by norm_num)
  rw [hset, Set.encard_pair hne]
  rfl

/-- Property. Some ray from `O` avoids all crossings of a diagram, of which there are finitely
many. -/
theorem exists_ray {k : ℕ} (D : PlaneDiagram k) (O : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, ∀ r, 0 < r → polarPoint O r φ ∉ D.crossings := by
  have hfin : (⋃ p ∈ D.crossings,
      {φ ∈ Ico (0 : ℝ) Real.pi | ∃ r, 0 < r ∧ polarPoint O r φ = p}).Finite := by
    refine D.finite_crossings.biUnion fun p _ => Set.Subsingleton.finite ?_
    rintro a ⟨ha, r, hr, rfl⟩ b ⟨hb, r', hr', h⟩
    obtain ⟨-, n, hn⟩ := polarPoint_inj hr' hr h
    have hn0 : n = 0 := by
      have h1 : (-1 : ℝ) < n := by nlinarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos]
      have h2 : (n : ℝ) < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < 1 := by exact_mod_cast h2
      omega
    rw [hn0] at hn
    simp at hn
    linarith
  obtain ⟨φ, hφ, hφ'⟩ := (Set.Ico_infinite Real.pi_pos).exists_notMem_finset hfin.toFinset
  rw [Set.Finite.mem_toFinset] at hφ'
  exact ⟨φ, fun r hr hp => hφ' (mem_biUnion hp ⟨hφ, r, hr, rfl⟩)⟩

/-- Property. A closed braid diagram about `O` has only one number of strands. -/
theorem strands_unique {k : ℕ} {D : PlaneDiagram k} {O : EuclideanSpace ℝ (Fin 2)} {n n' : ℕ}
    (h : D.IsClosedBraidDiagram O n) (h' : D.IsClosedBraidDiagram O n') : n = n' := by
  obtain ⟨φ, hφ⟩ := exists_ray D O
  exact_mod_cast (h.2 φ hφ).symm.trans (h'.2 φ hφ)

/-- Value. The empty diagram is a closed 0-braid diagram. -/
theorem isClosedBraidDiagram_empty (D : PlaneDiagram 0) (O : EuclideanSpace ℝ (Fin 2)) :
    D.IsClosedBraidDiagram O 0 :=
  ⟨fun i => i.elim0, fun φ _ => by simp⟩

/-! ### Nesting -/

/-- Property. A point inside the circle of radius `R` about the origin is enclosed by it. -/
theorem mem_enclosedBy_of_norm_lt {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hγ : ∀ y, ‖y‖ = R → y ∈ range γ) (hγ' : ∀ t, ‖γ t‖ = R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ < R) : x ∈ enclosedBy γ := by
  refine ⟨fun ⟨t, ht⟩ => hx.ne (ht ▸ hγ' t), (Metric.isBounded_closedBall (x := 0) (r := R)).subset
    fun y hy => ?_⟩
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  have hxc : x ∈ (range γ)ᶜ := fun ⟨t, ht⟩ => hx.ne (ht ▸ hγ' t)
  obtain ⟨z, hz, hz'⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hxc) hy continuous_norm.continuousOn ⟨hx.le, (not_le.1 hlt).le⟩
  exact connectedComponentIn_subset _ _ hz (hγ z hz')

/-- Property. A point from which a half-line avoids the curve is not enclosed by it. -/
theorem not_mem_enclosedBy_of_ray {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (h : ∀ c : ℝ, 0 ≤ c → x + c • v ∉ range γ) :
    x ∉ enclosedBy γ := by
  rintro ⟨-, hb⟩
  have hsub : (fun c : ℝ => x + c • v) '' Ici 0 ⊆ connectedComponentIn (range γ)ᶜ x :=
    (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨0, mem_Ici.2 le_rfl, by simp⟩ (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)
  obtain ⟨C, hC⟩ := (hb.subset hsub).exists_norm_le
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set c : ℝ := (|C| + ‖x‖ + 1) / ‖v‖
  have hc : 0 ≤ c := by positivity
  have h1 := hC _ ⟨c, hc, rfl⟩
  have h2 : ‖c • v‖ ≤ ‖x + c • v‖ + ‖x‖ := by
    simpa using norm_sub_le (x + c • v) x
  rw [norm_smul, Real.norm_of_nonneg hc, div_mul_cancel₀ _ hv'.ne'] at h2
  linarith [le_abs_self C]

theorem exists_roundCurve_eq {y : EuclideanSpace ℝ (Fin 2)} (h : ‖y‖ = 1) :
    ∃ t, roundCurve t = y := by
  have h1 := plane_norm_sq y
  rw [h] at h1
  obtain ⟨t, hc, hs⟩ := Knot.exists_cos_eq_sin_eq (x := y 0) (y := y 1) (by linarith)
  refine ⟨t, ?_⟩
  ext i
  fin_cases i
  · exact hc
  · exact hs

/-- Property. A map that repeats a point only after whole periods is injective on one period. -/
theorem injOn_period {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    InjOn γ (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht e
  obtain ⟨k, hk⟩ := h s t e
  have h1 : (-1 : ℝ) < k := by nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
  have h2 : (k : ℝ) < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  rw [show k = 0 by omega] at hk
  simp at hk
  linarith

/-- Example. A circle of any positive radius about any centre is a simple closed curve. -/
theorem isSimpleClosedCurve_circle (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    IsSimpleClosedCurve (fun t => R • roundCurve t + c) :=
  ⟨(contDiff_roundCurve.continuous.const_smul R).add continuous_const,
    fun t => by simp only [periodic_roundCurve t],
    injOn_period fun _ _ h => (Example.polar_inj hR hR (add_right_cancel h)).2⟩

/-- Example. Each of two concentric circles is a simple closed curve. -/
theorem isSimpleClosedCurve_nestedCurve (i : Fin 2) : IsSimpleClosedCurve (nestedCurve i) := by
  have e : nestedCurve i = fun t => ((i : ℝ) + 1) • roundCurve t + 0 := by
    funext t
    simp [nestedCurve]
  rw [e]
  exact isSimpleClosedCurve_circle 0 (by positivity)

/-- Example. Two concentric circles are nested. -/
theorem isNestedFamily_concentric : IsNestedFamily nestedCurve := by
  have hsub : range (nestedCurve 0) ⊆ enclosedBy (nestedCurve 1) := by
    rintro _ ⟨t, rfl⟩
    refine mem_enclosedBy_of_norm_lt (R := 2) (fun y hy => ?_) (fun t => ?_) ?_
    · obtain ⟨u, hu⟩ := exists_roundCurve_eq (y := (1 / 2 : ℝ) • y) (by
        rw [norm_smul, hy]; norm_num)
      refine ⟨u, ?_⟩
      rw [nestedCurve, hu, smul_smul]
      norm_num
    · rw [norm_nestedCurve]; norm_num
    · rw [norm_nestedCurve]; norm_num
  refine ⟨isSimpleClosedCurve_nestedCurve, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl hsub
  · exact Or.inr hsub
  · exact absurd rfl hij

/-- Non-example. Two circles side by side are not nested. -/
theorem not_isNestedFamily_sideBySide :
    ¬ IsNestedFamily (fun (i : Fin 2) t => roundCurve t + !₂[3 * (i : ℝ), 0]) := by
  intro h
  rcases h.2 0 1 (by decide) with h1 | h1
  · refine not_mem_enclosedBy_of_ray (x := !₂[-1, 0]) (v := !₂[-1, 0]) ?_ ?_ (h1 ⟨Real.pi, ?_⟩)
    · intro h0
      simpa using congrFun (congrArg WithLp.ofLp h0) 0
    · rintro c hc ⟨t, ht⟩
      have := congrFun (congrArg WithLp.ofLp ht) 0
      simp [roundCurve] at this
      linarith [Real.neg_one_le_cos t]
    · ext i
      fin_cases i <;> simp [roundCurve]
  · refine not_mem_enclosedBy_of_ray (x := !₂[4, 0]) (v := !₂[1, 0]) ?_ ?_ (h1 ⟨0, ?_⟩)
    · intro h0
      simpa using congrFun (congrArg WithLp.ofLp h0) 0
    · rintro c hc ⟨t, ht⟩
      have := congrFun (congrArg WithLp.ofLp ht) 0
      simp [roundCurve] at this
      linarith [Real.cos_le_one t]
    · ext i
      fin_cases i <;> norm_num [roundCurve]

/-- Property. The curves of a nested family are disjoint. -/
theorem isNestedFamily_disjoint {m : ℕ} {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNestedFamily γ) {i j : Fin m} (hij : i ≠ j) : Disjoint (range (γ i)) (range (γ j)) := by
  rcases h.2 i j hij with h1 | h1
  · exact Set.disjoint_left.2 fun _ hx => (h1 hx).1
  · exact Set.disjoint_right.2 fun _ hx => (h1 hx).1

/-- Property. Every subfamily of a nested family is nested. -/
theorem isNestedFamily_comp {m l : ℕ} {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNestedFamily γ) {f : Fin l → Fin m} (hf : Function.Injective f) :
    IsNestedFamily (γ ∘ f) :=
  ⟨fun i => h.1 (f i), fun _ _ hij => h.2 _ _ (hf.ne hij)⟩

/-- Two circles side by side and a large circle around both. -/
def aroundTwo : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  Fin.snoc (fun (i : Fin 2) t => roundCurve t + !₂[3 * (i : ℝ), 0])
    fun t => (6 : ℝ) • roundCurve t

/-- Non-example. A large circle around two circles that lie side by side: it encloses both, but
the three curves are not nested. -/
theorem not_isNestedFamily_aroundTwo :
    (∀ i : Fin 2, range (aroundTwo i.castSucc) ⊆ enclosedBy (aroundTwo (Fin.last 2))) ∧
      ¬ IsNestedFamily aroundTwo := by
  constructor
  · intro i
    rintro _ ⟨t, rfl⟩
    simp only [aroundTwo, Fin.snoc_castSucc, Fin.snoc_last]
    refine mem_enclosedBy_of_norm_lt (R := 6) (fun y hy => ?_) (fun u => ?_) ?_
    · obtain ⟨u, hu⟩ := exists_roundCurve_eq (y := (1 / 6 : ℝ) • y) (by
        rw [norm_smul, hy]; norm_num)
      exact ⟨u, by simp [hu, smul_smul]⟩
    · rw [norm_smul, norm_roundCurve]; norm_num
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_roundCurve]
      have hn : ‖(!₂[3 * (i : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 3 := by
        rw [← Real.sqrt_sq (norm_nonneg _), plane_norm_sq, Real.sqrt_le_iff]
        fin_cases i <;> norm_num
      linarith
  · intro h
    refine not_isNestedFamily_sideBySide ?_
    have h2 := isNestedFamily_comp h (Fin.castSucc_injective 2)
    simp only [aroundTwo, Function.comp_def, Fin.snoc_castSucc] at h2
    exact h2


/-! ### The winding number -/

/-- Property. A map to the plane without a point `O`, from a simply connected space, has a
continuous polar angle about `O`. -/
theorem exists_angle {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (a₀ : A) {f : A → EuclideanSpace ℝ (Fin 2)}
    {O : EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (hO : ∀ a, f a ≠ O) :
    ∃ θ : A → ℝ, Continuous θ ∧ ∀ a, f a = polarPoint O ‖f a - O‖ (θ a) := by
  set z : A → ℂ := fun a => Complex.orthonormalBasisOneI.repr.symm (f a - O) with hz
  have hz0 : ∀ a, z a ≠ 0 := fun a h =>
    hO a (sub_eq_zero.1 ((LinearIsometryEquiv.map_eq_zero_iff _).1 h))
  have hzc : Continuous z := by fun_prop
  let d : C(A, _root_.Circle) := ⟨fun a => ⟨z a / ‖z a‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hz0 a))])⟩,
    Continuous.subtype_mk (hzc.div (Complex.continuous_ofReal.comp hzc.norm)
      fun a => by simpa using hz0 a) _⟩
  obtain ⟨e₀, he₀⟩ := _root_.Circle.exp_surjective (d a₀)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := _root_.Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    d a₀ e₀ he₀
  refine ⟨θ, θ.continuous, fun a => ?_⟩
  apply sub_left_injective (b := O)
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [repr_symm_polarPoint_sub, ← Complex.orthonormalBasisOneI.repr.symm.norm_map,
    show _root_.Circle.exp (θ a) = d a from congrFun hθ a]
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hz0 a)))).symm

/-- Property. Along a closed curve every continuous angle gains a fixed whole number of turns. -/
theorem exists_turns {O : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Function.Periodic γ (2 * Real.pi)) {ρ θ : ℝ → ℝ} (hθ : Continuous θ)
    (hp : ∀ t, 0 < ρ t ∧ γ t = polarPoint O (ρ t) (θ t)) :
    ∃ d : ℤ, ∀ t, θ (t + 2 * Real.pi) = θ t + d * (2 * Real.pi) := by
  have h : ∀ t, polarPoint O (ρ (t + 2 * Real.pi)) (θ (t + 2 * Real.pi)) =
      polarPoint O (ρ t) (θ t) := fun t => by rw [← (hp _).2, ← (hp t).2, hγ t]
  obtain ⟨d, hd⟩ := (polarPoint_inj (hp _).1 (hp 0).1 (h 0)).2
  refine ⟨d, fun t => ?_⟩
  have := angle_sub_const (θ := fun t => θ (t + 2 * Real.pi)) (by fun_prop) hθ (fun t => (hp _).1)
    (fun t => (hp t).1) h t
  simp only [zero_add] at this hd ⊢
  linarith

/-- Property. Whether a closed curve winds once does not depend on the angle chosen: it does so
exactly when any one continuous angle along it gains `2π` in a period. -/
theorem windsOnceAround_iff_angle {O : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ)
    (hγp : Function.Periodic γ (2 * Real.pi)) {ρ θ : ℝ → ℝ} (hθ : Continuous θ)
    (hp : ∀ t, 0 < ρ t ∧ γ t = polarPoint O (ρ t) (θ t)) :
    WindsOnceAround γ O ↔ ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi := by
  refine ⟨?_, fun h => ⟨hγ, hγp, ρ, θ, hθ, h, hp⟩⟩
  rintro ⟨-, -, ρ', θ', hθ', hper, hp'⟩ t
  have h := angle_sub_const hθ hθ' (fun u => (hp u).1) (fun u => (hp' u).1)
    (fun u => (hp u).2.symm.trans (hp' u).2)
  linarith [hper t, h t, h (t + 2 * Real.pi)]

/-- Property. Winding once is invariant under homotopies of closed curves that avoid the point. -/
theorem windsOnceAround_of_homotopy {O : EuclideanSpace ℝ (Fin 2)}
    {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (hH : Continuous fun p : ℝ × ℝ => H p.1 p.2)
    (hper : ∀ s, Function.Periodic (H s) (2 * Real.pi))
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s t ≠ O) :
    WindsOnceAround (H 0) O ↔ WindsOnceAround (H 1) O := by
  set π₀ : ℝ → ℝ := fun s => max 0 (min 1 s) with hπ₀
  have hc : Continuous fun p : ℝ × ℝ => H (π₀ p.1) p.2 :=
    hH.comp (((continuous_const.max (continuous_const.min continuous_fst))).prodMk continuous_snd)
  have hne : ∀ p : ℝ × ℝ, H (π₀ p.1) p.2 ≠ O := fun p =>
    hO _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ _
  obtain ⟨θ, hθ, hpol⟩ := exists_angle (0, 0) hc hne
  have hdir : ∀ p : ℝ × ℝ, _root_.Circle.exp (θ (p.1, p.2 + 2 * Real.pi)) =
      _root_.Circle.exp (θ p) := fun p => by
    have e := hpol (p.1, p.2 + 2 * Real.pi)
    simp only [hper _ p.2] at e
    exact (polarPoint_eq_polarPoint (norm_pos_iff.2 (sub_ne_zero.2 (hne p)))
      (norm_pos_iff.2 (sub_ne_zero.2 (hne p))) (e.symm.trans (hpol p))).2
  obtain ⟨k, hk⟩ := _root_.Circle.exists_int_of_exp_eq (A := ℝ × ℝ)
    (F := fun p => θ (p.1, p.2 + 2 * Real.pi)) (G := θ) (by fun_prop) hθ hdir
  have key : ∀ s ∈ Icc (0 : ℝ) 1, (WindsOnceAround (H s) O ↔
      ∀ t : ℝ, θ (s, t + 2 * Real.pi) = θ (s, t) + 2 * Real.pi) := by
    intro s hs
    have hs' : π₀ s = s := by simp [hπ₀, hs.1, hs.2]
    refine windsOnceAround_iff_angle (γ := H s) (ρ := fun t => ‖H s t - O‖)
      (hH.comp (f := fun t : ℝ => (s, t)) (by fun_prop)) (hper s)
      (θ := fun t => θ (s, t)) (by fun_prop)
      fun t => ⟨norm_pos_iff.2 (sub_ne_zero.2 (hO s hs t)), ?_⟩
    have := hpol (s, t)
    simp only [hs'] at this
    exact this
  rw [key 0 ⟨le_rfl, zero_le_one⟩, key 1 ⟨zero_le_one, le_rfl⟩]
  constructor <;> intro h t
  · linarith [hk (0, t), hk (1, t), h t]
  · linarith [hk (0, t), hk (1, t), h t]

/-- Value. The unit circle about `c` winds once around `O` exactly when `O` lies inside it. -/
theorem windsOnceAround_circle_iff (c O : EuclideanSpace ℝ (Fin 2)) :
    WindsOnceAround (fun t => c + roundCurve t) O ↔ ‖O - c‖ < 1 := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    obtain ⟨hO, hb⟩ := h.isBounded_connectedComponentIn h.1 h.2.1
    have hv : O - c ≠ 0 := fun h0 => by norm_num [h0] at hle
    rcases hle.lt_or_eq with hlt | heq
    · refine not_mem_enclosedBy_of_ray hv ?_ ⟨hO, hb⟩
      rintro a ha ⟨t, ht⟩
      have e : roundCurve t = (1 + a) • (O - c) := by
        have ht' : c + roundCurve t = O + a • (O - c) := ht
        rw [add_smul, one_smul, eq_sub_of_add_eq' ht']
        abel
      have := congrArg norm e
      rw [norm_roundCurve, norm_smul, Real.norm_of_nonneg (by linarith)] at this
      nlinarith
    · obtain ⟨t, ht⟩ := exists_roundCurve_eq heq.symm
      exact hO ⟨t, by simp only [ht]; abel⟩
  · intro hlt
    have h := windsOnceAround_of_homotopy (O := O)
      (H := fun s t => O + s • (c - O) + roundCurve t)
      (by
        have := contDiff_roundCurve.continuous
        fun_prop)
      (fun s t => by simp only [periodic_roundCurve t]) fun s hs t he => ?_
    · rw [← show (fun t => c + roundCurve t) = fun t => O + (1 : ℝ) • (c - O) + roundCurve t by
        funext t; simp] at h
      refine h.1 ?_
      simpa using (isClosedBraidDiagram_movedRoundPlane O).2
    · have e : roundCurve t = s • (O - c) := by
        rw [← sub_eq_zero] at he ⊢
        rw [← he]
        module
      have := congrArg norm e
      rw [norm_roundCurve, norm_smul, Real.norm_of_nonneg hs.1] at this
      nlinarith [hs.2, norm_nonneg (O - c)]

/-- Property. A closed curve that winds once around `O` encloses it. -/
theorem mem_enclosedBy_of_windsOnceAround {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {O : EuclideanSpace ℝ (Fin 2)} (h : WindsOnceAround γ O) : O ∈ enclosedBy γ :=
  h.isBounded_connectedComponentIn h.1 h.2.1

/-- Property. Every component of a closed 1-braid diagram winds once around the axis point. -/
theorem windsOnceAround_of_isClosedBraidDiagram_one {k : ℕ} {D : PlaneDiagram k}
    {O : EuclideanSpace ℝ (Fin 2)} (h : D.IsClosedBraidDiagram O 1) (i : Fin k) :
    WindsOnceAround (D i) O := by
  obtain ⟨ρ, θ, hc, hm, hp⟩ := h.1 i
  obtain ⟨d, hd⟩ := exists_turns (D.periodic i) hc hp
  refine ⟨(D.contDiff i).continuous, D.periodic i, ρ, θ, hc, ?_, hp⟩
  have hd1 : (1 : ℤ) ≤ d := by
    have h0 : (0 : ℝ) < (d : ℝ) := by
      have := hm (show (0 : ℝ) < 0 + 2 * Real.pi by linarith [Real.pi_pos])
      nlinarith [hd 0, Real.pi_pos]
    exact_mod_cast h0
  rcases hd1.eq_or_lt with he | hlt
  · intro t
    rw [hd t, ← he]
    simp
  · exfalso
    obtain ⟨φ, hφ⟩ := exists_ray D O
    have hpi := Real.two_pi_pos
    set m : ℤ := ⌈(θ 0 - φ) / (2 * Real.pi)⌉ with hm'
    have h1 : θ 0 ≤ φ + m * (2 * Real.pi) := by
      have := (div_le_iff₀ hpi).1 (Int.le_ceil ((θ 0 - φ) / (2 * Real.pi)))
      linarith
    have h2 : φ + m * (2 * Real.pi) < θ 0 + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((θ 0 - φ) / (2 * Real.pi))) hpi
      rw [add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
      linarith
    have h3 : θ 0 + 2 * (2 * Real.pi) ≤ θ (2 * Real.pi) := by
      have := hd 0
      rw [zero_add] at this
      rw [this]
      have : (2 : ℝ) ≤ d := by exact_mod_cast hlt
      nlinarith
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hpi.le hc.continuousOn
      (show φ + m * (2 * Real.pi) ∈ Icc (θ 0) (θ (2 * Real.pi)) from ⟨h1, by linarith⟩)
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hpi.le hc.continuousOn
      (show φ + (m + 1 : ℤ) * (2 * Real.pi) ∈ Icc (θ 0) (θ (2 * Real.pi)) by
        push_cast; constructor <;> linarith)
    push_cast at hu'
    have hsu : s < u := hm.lt_iff_lt.1 (by rw [hs', hu']; linarith)
    have hu2 : u < 2 * Real.pi := hm.lt_iff_lt.1 (by rw [hu']; linarith)
    have hmem : ∀ w (j : ℤ), θ w = φ + j * (2 * Real.pi) →
        D i w ∈ {q | (∃ r, 0 < r ∧ q = polarPoint O r φ) ∧ ∃ i t, D i t = q} := fun w j hw =>
      ⟨⟨ρ w, (hp w).1, (hp w).2.trans (polarPoint_congr
        (_root_.Circle.exp_eq_exp.2 ⟨j, hw⟩))⟩, i, w, rfl⟩
    obtain ⟨q, hq⟩ := Set.encard_eq_one.1 (h.2 φ hφ)
    have hs1 := hq ▸ hmem s m hs'
    have hu1 := hq ▸ hmem u (m + 1) (by push_cast; linarith)
    obtain ⟨⟨r, hr, hr'⟩, -⟩ := hmem s m hs'
    refine hφ r hr (hr' ▸ ⟨i, i, s, u, rfl, hu1.trans hs1.symm, ?_⟩)
    rintro ⟨-, j, hj⟩
    have hj1 : (-1 : ℝ) < j := by nlinarith [hs.1]
    have hj2 : (j : ℝ) < 0 := by nlinarith
    have hj1' : (-1 : ℤ) < j := by exact_mod_cast hj1
    have hj2' : j < 0 := by exact_mod_cast hj2
    omega

/-- Property. A closed braid diagram of a knot winds once around the axis point exactly when it
has one strand. -/
theorem windsOnceAround_iff_one_strand {D : PlaneDiagram 1} {O : EuclideanSpace ℝ (Fin 2)}
    {n : ℕ} (h : D.IsClosedBraidDiagram O n) : WindsOnceAround (D 0) O ↔ n = 1 := by
  refine ⟨fun hw => strands_unique h ⟨h.1, fun φ _ => ?_⟩,
    fun hn => windsOnceAround_of_isClosedBraidDiagram_one (hn ▸ h) 0⟩
  obtain ⟨ρ, θ, hc, hm, hp⟩ := h.1 0
  have hper := (windsOnceAround_iff_angle hw.1 hw.2.1 hc hp).1 hw
  have hsurj : ∀ y, ∃ t, θ t = y := by
    intro y
    have hint : ∀ j : ℤ, θ (j * (2 * Real.pi)) = θ 0 + j * (2 * Real.pi) := by
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ j ih => push_cast at ih ⊢; rw [add_mul, one_mul, hper, ih]; ring
      | pred j ih =>
        have := hper ((((-j : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
        push_cast at this ih ⊢
        rw [show (-(j : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -(j : ℝ) * (2 * Real.pi) by
          ring, ih] at this
        linarith
    obtain ⟨j, hj⟩ := exists_nat_ge (|y - θ 0| / (2 * Real.pi))
    rw [div_le_iff₀ Real.two_pi_pos] at hj
    have hj' := abs_le.1 hj
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := ((-(j : ℤ)) : ℤ) * (2 * Real.pi))
      (b := ((j : ℤ) : ℝ) * (2 * Real.pi)) (by push_cast; nlinarith [Real.pi_pos])
      hc.continuousOn (show y ∈ Icc (θ _) (θ _) by
        rw [hint, hint]
        push_cast
        constructor <;> linarith)
    exact ⟨t, ht⟩
  obtain ⟨t₀, ht₀⟩ := hsurj φ
  refine Set.encard_eq_one.2 ⟨D 0 t₀, ?_⟩
  ext q
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
    rw [Subsingleton.elim i 0, (hp t).2] at ht
    obtain ⟨-, j, hj⟩ := polarPoint_inj (hp t).1 hr ht
    have hshift : ∀ j : ℤ, ∀ t, θ (t + j * (2 * Real.pi)) = θ t + j * (2 * Real.pi) := by
      intro j t
      induction j using Int.induction_on generalizing t with
      | zero => simp
      | succ j ih =>
        push_cast at ih ⊢
        rw [show t + ((j : ℝ) + 1) * (2 * Real.pi) = t + j * (2 * Real.pi) + 2 * Real.pi by ring,
          hper, ih]
        ring
      | pred j ih =>
        push_cast at ih ⊢
        have := hper (t + (-(j : ℝ) - 1) * (2 * Real.pi))
        rw [show t + (-(j : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
          t + -(j : ℝ) * (2 * Real.pi) by ring, ih] at this
        linarith
    have ht' : t = t₀ + j * (2 * Real.pi) :=
      hm.injective (by rw [hshift, ht₀]; linarith)
    rw [mem_singleton_iff, ← ht, ← (hp t).2, ht']
    exact (D.periodic 0).int_mul j t₀
  · rintro rfl
    exact ⟨⟨ρ t₀, (hp t₀).1, by rw [← ht₀]; exact (hp t₀).2⟩, 0, t₀, rfl⟩

/-! ### Simple closed curves -/

/-- Non-example. A curve through a double point, a discontinuous map and a line are no nested
family, not even by themselves. -/
theorem not_isNestedFamily_doubleCurve : ¬ IsNestedFamily (fun _ : Fin 1 => doubleCurve) := by
  intro h
  have e : doubleCurve (Real.pi / 2) = doubleCurve (Real.pi / 2 + Real.pi) := by
    simp [doubleCurve, Real.cos_add_pi, roundCurve, mul_add, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  have := (h.1 0).2.2 ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ e
  linarith [Real.pi_pos]

/-- The round circle with the point at the whole turns moved away. -/
def tornCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if Real.cos t = 1 then !₂[5, 0] else roundCurve t

/-- Non-example. A periodic map that repeats no point but is torn at one parameter is no nested
family. -/
theorem not_isNestedFamily_tornCurve : ¬ IsNestedFamily (fun _ : Fin 1 => tornCurve) := by
  intro h
  have hd : Dense {t : ℝ | Real.cos t ≠ 1} :=
    Set.Countable.dense_compl ℝ ((countable_range fun k : ℤ => (k : ℝ) * (2 * Real.pi)).mono
      fun t (ht : Real.cos t = 1) => (Real.cos_eq_one_iff t).1 ht)
  have hc : Continuous tornCurve := (h.1 0).1
  have he := Continuous.ext_on hd hc contDiff_roundCurve.continuous
    fun t (ht : Real.cos t ≠ 1) => show tornCurve t = roundCurve t from if_neg ht
  have h0 := congrFun (congrArg WithLp.ofLp (congrFun he 0)) 0
  simp [tornCurve, roundCurve] at h0

/-- Non-example. A straight line is no nested family. -/
theorem not_isNestedFamily_line :
    ¬ IsNestedFamily (fun (_ : Fin 1) (t : ℝ) => (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp ((h.1 0).2.1 0)) 0
  simp at h0

/-- An isometric isomorphism of the plane keeps boundedness. -/
theorem isBounded_image_e (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) : Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  simp [isBounded_iff_forall_norm_le, e.norm_map]

/-- A simple closed curve of the plane, read as an injective loop of complex numbers. -/
theorem exists_jordan_loop {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsSimpleClosedCurve γ) :
    ∃ c : _root_.Circle → ℂ, Continuous c ∧ Function.Injective c ∧
      range c = Complex.orthonormalBasisOneI.repr.symm '' range γ ∧
      Jordan.inside (range c) = Complex.orthonormalBasisOneI.repr.symm '' enclosedBy γ := by
  obtain ⟨hc, hper, hinj⟩ := h
  set e := Complex.orthonormalBasisOneI.repr.symm with he
  let c : _root_.Circle → ℂ := fun u => e (γ (Complex.arg (u : ℂ)))
  have hexp : ∀ t, c (_root_.Circle.exp t) = e (γ t) := fun t => by
    obtain ⟨m, hm⟩ := _root_.Circle.exp_eq_exp.1 (_root_.Circle.exp_arg (_root_.Circle.exp t))
    simp only [c, hm]
    rw [hper.int_mul m t]
  have hrange : range c = e '' range γ := by
    rw [← _root_.Circle.exp_surjective.range_comp c, ← range_comp]
    exact congrArg range (funext hexp)
  refine ⟨c, ?_, fun u v huv => ?_, hrange, ?_⟩
  · rw [(_root_.Circle.isCoveringMap_exp.isQuotientMap _root_.Circle.exp_surjective).continuous_iff]
    exact (e.continuous.comp hc).congr fun t => (hexp t).symm
  · have huv' := e.injective huv
    have key : ∀ w : _root_.Circle, ∃ t ∈ Ico 0 (2 * Real.pi), _root_.Circle.exp t = w := by
      intro w
      obtain ⟨t, rfl⟩ := _root_.Circle.exp_surjective w
      obtain ⟨s, hs, hs'⟩ := _root_.Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨s, hs, hs'.symm⟩
    obtain ⟨s, hs, rfl⟩ := key u
    obtain ⟨t, ht, rfl⟩ := key v
    rw [hexp, hexp, e.injective.eq_iff] at huv
    rw [hinj hs ht huv]
  · rw [hrange]
    ext a
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [e.injective.mem_set_image]
    simp only [Jordan.inside, enclosedBy, mem_ofPred_eq, e.injective.mem_set_image]
    refine and_congr_right fun hx => ?_
    have himg : connectedComponentIn (e '' range γ)ᶜ (e x) =
        e '' connectedComponentIn (range γ)ᶜ x := by
      rw [← image_compl_eq e.bijective]
      exact (e.toHomeomorph.image_connectedComponentIn hx).symm
    rw [himg]
    exact isBounded_image_e e _

/-- Property. By the Jordan curve theorem the set enclosed by a simple closed curve is its
interior: open, connected and bounded, with the curve as frontier. -/
theorem enclosedBy_jordan {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsSimpleClosedCurve γ) :
    IsOpen (enclosedBy γ) ∧ IsConnected (enclosedBy γ) ∧ Bornology.IsBounded (enclosedBy γ) ∧
      frontier (enclosedBy γ) = range γ := by
  obtain ⟨c, hc, hci, hrange, hin⟩ := exists_jordan_loop h
  obtain ⟨h1, h2, h3, -, -, -, -, -, h4, -⟩ := Jordan.jordan_curve_theorem hc hci
  set e := Complex.orthonormalBasisOneI.repr.symm with he
  rw [hin] at h1 h2 h3 h4
  rw [hrange] at h4
  refine ⟨e.toHomeomorph.isOpen_image.1 h1, e.toHomeomorph.isConnected_image.1 h2,
    (isBounded_image_e e _).1 h3, image_injective.2 e.injective ?_⟩
  exact (e.toHomeomorph.image_frontier _).trans h4

/-- Property. If one simple closed curve lies inside another, so does all that it encloses, and
the two interiors differ. -/
theorem enclosedBy_ssubset {γ δ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsSimpleClosedCurve γ)
    (hδ : IsSimpleClosedCurve δ) (h : range γ ⊆ enclosedBy δ) : enclosedBy γ ⊂ enclosedBy δ := by
  obtain ⟨c, hc, hci, hcr, hcin⟩ := exists_jordan_loop hγ
  obtain ⟨d, hd, hdi, hdr, hdin⟩ := exists_jordan_loop hδ
  set e := Complex.orthonormalBasisOneI.repr.symm with he
  have hcd : range c ⊆ Jordan.inside (range d) := by
    rw [hdin, hcr]
    exact image_mono h
  have hK := isCompact_range hd
  have hout : Jordan.outside (range d) ⊆ Jordan.outside (range c) := by
    intro a ha
    have hsub : Jordan.outside (range d) ⊆ (range c)ᶜ := fun b hb hbc =>
      disjoint_left.1 (Jordan.disjoint_inside_outside _) (hcd hbc) hb
    exact ⟨hsub ha, fun hb => Jordan.not_isBounded_outside hK (hb.subset
      ((Jordan.isPreconnected_outside hK).subset_connectedComponentIn ha hsub))⟩
  have hin : Jordan.inside (range c) ⊆ Jordan.inside (range d) := by
    intro a ha
    have hao : a ∉ Jordan.outside (range d) := fun hb =>
      disjoint_left.1 (Jordan.disjoint_inside_outside _) ha (hout hb)
    by_cases had : a ∈ range d
    · exfalso
      rw [← Jordan.frontier_outside_range hd hdi] at had
      obtain ⟨b, hb, hb'⟩ := mem_closure_iff.1 (frontier_subset_closure had) _
        (Jordan.isOpen_inside (isCompact_range hc).isClosed) ha
      exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hb (hout hb')
    · exact (Jordan.mem_inside_or_mem_outside had).resolve_right hao
  refine ⟨?_, fun hsub => ?_⟩
  · rwa [hcin, hdin, image_subset_image_iff e.injective] at hin
  · exact (hsub (h ⟨0, rfl⟩)).1 ⟨0, rfl⟩

/-- Property. The curves of a nested family are ordered by their interiors: of two of them
exactly one lies inside the other. -/
theorem isNestedFamily_order {m : ℕ} {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNestedFamily γ) {i j : Fin m} (hij : i ≠ j) :
    (enclosedBy (γ i) ⊂ enclosedBy (γ j) ∧ ¬ range (γ j) ⊆ enclosedBy (γ i)) ∨
      (enclosedBy (γ j) ⊂ enclosedBy (γ i) ∧ ¬ range (γ i) ⊆ enclosedBy (γ j)) := by
  rcases h.2 i j hij with h1 | h1
  · exact Or.inl ⟨enclosedBy_ssubset (h.1 i) (h.1 j) h1,
      fun h2 => (enclosedBy_ssubset (h.1 i) (h.1 j) h1).2 (enclosedBy_ssubset (h.1 j) (h.1 i) h2).1⟩
  · exact Or.inr ⟨enclosedBy_ssubset (h.1 j) (h.1 i) h1,
      fun h2 => (enclosedBy_ssubset (h.1 j) (h.1 i) h1).2 (enclosedBy_ssubset (h.1 i) (h.1 j) h2).1⟩

/-- Example. The two circles side by side and the circle around both, which are not nested, are
simple closed curves. -/
theorem isSimpleClosedCurve_aroundTwo (i : Fin 3) : IsSimpleClosedCurve (aroundTwo i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [aroundTwo, Fin.snoc_last]
    simpa using isSimpleClosedCurve_circle 0 (by norm_num : (0 : ℝ) < 6)
  · simp only [aroundTwo, Fin.snoc_castSucc]
    simpa using isSimpleClosedCurve_circle (!₂[3 * (j : ℝ), 0]) one_pos

end ClosedBraidDiagramSanity

end Diagram

end

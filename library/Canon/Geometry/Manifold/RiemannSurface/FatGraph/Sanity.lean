import Mathlib.Logic.Equiv.Bool
import Canon.Geometry.Manifold.RiemannSurface.FatGraph
import Canon.Lemmas.RiemannSurface.AngleTorusCrossing
import Canon.Lemmas.RiemannSurface.AngleTorusSquare
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.RiemannSurface.FatGraphCycle
import Canon.Lemmas.RiemannSurface.FatGraphReparam
import Canon.Lemmas.RiemannSurface.FatGraphUnique
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereLine
import Canon.Lemmas.RiemannSurface.SpherePunctures
import Canon.Lemmas.RiemannSurface.SphereRay

/-!
# Tests for oriented fat graphs on a Riemann surface

* The bunch of circles at genus one: on the torus of two angles, one vertex and the two
  coordinate circles as loops `a`, `b` form an oriented fat graph with the cyclic order
  `a b a⁻¹ b⁻¹` and one plaquette, and no other cyclic order is possible. A circle run twice is
  not a link.
* On the Riemann sphere: the points `0` and `∞` joined by a half-line form an oriented fat graph
  with one plaquette; the real line as a loop at `∞` forms one with two plaquettes, where a marked
  point is allowed in each plaquette and two in one plaquette are not; one vertex without links is
  one exactly when at most one marked point lies off the vertex; two vertices without links are
  not one, since the plaquette is a punctured plane; nor are two vertices at the same point.
* In general: the cyclic order is determined by the drawing on `[0, 1]` and does not change when
  the arcs are run differently, its cycles are the sets of ends at the vertices, the drawing is
  closed and the plaquettes are open.
-/

namespace RiemannSurface

open Set OnePoint HeegaardFloer HeegaardFloer.AngleTorus Canon.Models.RiemannSphereOnePoint
open scoped Real

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- The angle from a direction to itself is a full turn, the angles from `1` to `i`, `-1`, `-i`
are a quarter, a half and three quarters of a turn, and the angle from `i` to `1` is three
quarters of a turn. -/
theorem positiveAngle_values :
    positiveAngle 1 1 = 2 * π ∧ positiveAngle 1 Complex.I = π / 2 ∧ positiveAngle 1 (-1) = π ∧
      positiveAngle 1 (-Complex.I) = 3 * π / 2 ∧ positiveAngle Complex.I 1 = 3 * π / 2 := by
  have h := toIocMod_arg_loopDir
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [positiveAngle]
  · simpa [positiveAngle, loopDir, quarterTurn] using h (false, false) (true, false)
  · simpa [positiveAngle, loopDir, quarterTurn] using h (false, false) (false, true)
  · simpa [positiveAngle, loopDir, quarterTurn] using h (false, false) (true, true)
  · simpa [positiveAngle, loopDir, quarterTurn] using h (true, false) (false, false)

/-- The angle from the direction of an end of the two loops of the torus to that of another end,
both scaled by `r > 0`. -/
theorem positiveAngle_loopDir {r : ℝ} (hr : 0 < r) (h h' : Bool × Bool) :
    positiveAngle (r * loopDir h) (r * loopDir h') =
      if h' = h then 2 * π else if h' = quarterTurn h then π / 2
      else if h' = quarterTurn (quarterTurn h) then π else 3 * π / 2 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [positiveAngle, mul_div_mul_left _ _ hr', toIocMod_arg_loopDir]

/-- A graph without links is drawn as its vertices. -/
theorem drawing_of_isEmpty {S V L : Type*} [IsEmpty L] (point : V → S) (arc : L → ℝ → S) :
    drawing point arc = range point := by
  simp [drawing]

/-- The bunch of circles at genus one: on the torus of two angles with at most one marked point,
which lies off the two coordinate circles, the vertex `proj 0` and the two circles as loops `a`
(`false`) and `b` (`true`), with the cyclic order `a b a⁻¹ b⁻¹` of their ends. -/
noncomputable def torusBunch (P : Finset AngleTorus)
    (hP : ∀ p ∈ P, (p.1 ≠ 1 ∧ p.2 ≠ 1) ∧ ∀ q ∈ P, p = q) :
    OrientedFatGraph AngleTorus P Unit Bool where
  source _ := ()
  target _ := ()
  point _ := proj 0
  point_injective _ _ _ := rfl
  arc := loop
  continuousOn_arc l := (continuous_loop l).continuousOn
  arc_zero := loop_zero
  arc_one := loop_one
  injOn_arc := injOn_loop
  arc_ne_point l _ hs _ := loop_ne_proj_zero l hs
  arc_ne_arc _ _ hl _ hs _ hs' := loop_ne_loop hl hs hs'
  next := quarterTurn
  next_spec := by
    rintro ⟨⟩ e ⟨p, rfl⟩ hp
    obtain ⟨δ, hδ, hδπ, H⟩ := loop_crossing p hp
    refine ⟨δ, hδ, fun r hr => ⟨fun _ => r / (2 * π), fun h _ => ?_⟩⟩
    have hcross : ∀ k : Bool × Bool, chart p (endCurve loop k (r / (2 * π))) - chart p (proj 0) =
        r * loopDir k := fun k => by
      have h3 := (H r hr k).2.2
      rw [endCurve, loop_end]
      push_cast
      exact h3
    obtain ⟨h1, h2, -⟩ := H r hr h
    refine ⟨⟨by have := hr.1; positivity, ?_, ?_, ?_, ?_⟩, rfl, fun h' _ hne => ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      linarith [hr.2]
    · intro s hs
      rw [endCurve, loop_end]
      exact h1 s hs
    · intro s hs
      rw [endCurve, loop_end]
      exact h2 s hs
    · rw [hcross, norm_mul, norm_loopDir, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    · rw [hcross, hcross, hcross, positiveAngle_loopDir hr.1, positiveAngle_loopDir hr.1]
      rw [if_neg ((show ∀ k : Bool × Bool, quarterTurn k ≠ k by decide) h), if_pos rfl, if_neg hne]
      split_ifs <;> linarith [Real.pi_pos]
  contractible_plaquette x hx := by
    have h : connectedComponentIn (drawing (fun _ : Unit => proj 0) loop)ᶜ x =
        {q : AngleTorus | q.1 = 1 ∨ q.2 = 1}ᶜ := by
      rw [drawing, range_union_loop] at hx ⊢
      exact isConnected_compl_circles.isPreconnected.connectedComponentIn hx
    rw [h]
    exact contractibleSpace_compl_circles
  marked_notMem p hp := by
    rw [drawing, range_union_loop]
    exact fun h => h.elim (hP p hp).1.1 (hP p hp).1.2
  marked_eq p hp q hq _ := (hP p hp).2 q hq

/-- The bunch of circles at genus one is an oriented fat graph: on the torus of two angles with at
most one marked point, which lies off the two coordinate circles, there is an oriented fat graph
with one vertex and the two coordinate circles as loops `a` (`false`) and `b` (`true`), whose cyclic
order is: start of `a`, start of `b`, end of `a`, end of `b`. -/
theorem exists_orientedFatGraph_arc_eq_circles (P : Finset AngleTorus)
    (hP : ∀ p ∈ P, (p.1 ≠ 1 ∧ p.2 ≠ 1) ∧ ∀ q ∈ P, p = q) :
    ∃ G : OrientedFatGraph AngleTorus P Unit Bool,
      (G.arc = fun l t =>
        if l then AngleTorus.mk 1 (Circle.exp (2 * π * t))
        else AngleTorus.mk (Circle.exp (2 * π * t)) 1) ∧
      G.next (false, false) = (true, false) ∧ G.next (true, false) = (false, true) ∧
      G.next (false, true) = (true, true) ∧ G.next (true, true) = (false, false) :=
  ⟨torusBunch P hP, loop_eq_mk, rfl, rfl, rfl, rfl⟩

/-- An oriented fat graph on the torus of two angles whose links are the two coordinate circles
has its vertex at their common point, and its drawing is the two circles. -/
theorem drawing_of_arc_eq_circles {P : Finset AngleTorus}
    (G : OrientedFatGraph AngleTorus P Unit Bool)
    (hG : G.arc = fun l t =>
      if l then AngleTorus.mk 1 (Circle.exp (2 * π * t))
      else AngleTorus.mk (Circle.exp (2 * π * t)) 1) :
    drawing G.point G.arc = {q : AngleTorus | q.1 = 1 ∨ q.2 = 1} := by
  rw [← loop_eq_mk] at hG
  have hpt : G.point = fun _ => proj 0 := by
    funext v
    rw [← loop_zero false, ← hG, G.arc_zero]
  rw [drawing, hpt, hG, range_union_loop]

/-- The bunch of circles at genus one has one plaquette: the complement of the drawing is
connected. -/
theorem isConnected_compl_drawing_of_arc_eq_circles {P : Finset AngleTorus}
    (G : OrientedFatGraph AngleTorus P Unit Bool)
    (hG : G.arc = fun l t =>
      if l then AngleTorus.mk 1 (Circle.exp (2 * π * t))
      else AngleTorus.mk (Circle.exp (2 * π * t)) 1) :
    IsConnected (drawing G.point G.arc)ᶜ := by
  rw [drawing_of_arc_eq_circles G hG]
  exact isConnected_compl_circles

/-- On the torus of two angles with the two coordinate circles as links, the marked points lie off
the circles, and there is at most one of them. -/
theorem ne_and_eq_of_arc_eq_circles {P : Finset AngleTorus}
    (G : OrientedFatGraph AngleTorus P Unit Bool)
    (hG : G.arc = fun l t =>
      if l then AngleTorus.mk 1 (Circle.exp (2 * π * t))
      else AngleTorus.mk (Circle.exp (2 * π * t)) 1) :
    ∀ p ∈ P, (p.1 ≠ 1 ∧ p.2 ≠ 1) ∧ ∀ q ∈ P, p = q := by
  have h : ∀ p ∈ P, p ∈ {q : AngleTorus | q.1 = 1 ∨ q.2 = 1}ᶜ := fun p hp => by
    rw [← drawing_of_arc_eq_circles G hG]
    exact G.marked_notMem p hp
  refine fun p hp => ⟨not_or.1 (h p hp), fun q hq => G.marked_eq p hp q hq ?_⟩
  rw [drawing_of_arc_eq_circles G hG,
    isConnected_compl_circles.isPreconnected.connectedComponentIn (h p hp)]
  exact h q hq

/-- The cyclic order of the bunch of circles at genus one is forced: every oriented fat graph on
the torus of two angles whose links are the two coordinate circles `a`, `b` has the cyclic order
start of `a`, start of `b`, end of `a`, end of `b`; the opposite order is not allowed. -/
theorem next_eq_of_arc_eq_circles {P : Finset AngleTorus}
    (G : OrientedFatGraph AngleTorus P Unit Bool)
    (hG : G.arc = fun l t =>
      if l then AngleTorus.mk 1 (Circle.exp (2 * π * t))
      else AngleTorus.mk (Circle.exp (2 * π * t)) 1) :
    G.next (false, false) = (true, false) ∧ G.next (true, false) = (false, true) ∧
      G.next (false, true) = (true, true) ∧ G.next (true, true) = (false, false) := by
  have h := G.next_eq_of_arc_eq (torusBunch P (ne_and_eq_of_arc_eq_circles G hG))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (hG.trans loop_eq_mk.symm)
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A circle of the torus run twice is not a link of an oriented fat graph: it passes through
its vertex. -/
theorem not_exists_orientedFatGraph_arc_eq_double :
    ¬ ∃ G : OrientedFatGraph AngleTorus ∅ Unit Unit,
      G.arc = fun _ (t : ℝ) => AngleTorus.mk (Circle.exp (4 * π * t)) 1 := by
  rintro ⟨G, hG⟩
  refine G.arc_ne_point () (1 / 2) ⟨by norm_num, by norm_num⟩ (G.source ()) ?_
  rw [← G.arc_zero, hG]
  have h : (4 * π * (1 / 2) : ℝ) = 2 * π := by ring
  simp only [mul_zero, h, Circle.exp_two_pi, Circle.exp_zero]

/-- The drawing of the two points `0`, `∞` of the Riemann sphere and the negative real half-line
between them is the half-line. -/
theorem drawing_negRay :
    drawing (fun b : Bool => if b then (∞ : OnePoint ℂ) else ((0 : ℂ) : OnePoint ℂ))
      (fun _ : Unit => negRay) = negRay '' Icc 0 1 := by
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ negRay '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, negRay_zero⟩
  have h1 : (∞ : OnePoint ℂ) ∈ negRay '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, negRay_one⟩
  rw [drawing, iUnion_const, union_eq_right]
  rintro x ⟨b, rfl⟩
  cases b
  · exact h0
  · exact h1

/-- A link between two vertices: on the Riemann sphere with at most one marked point, which lies in
the plane slit along the negative real half-line, the vertices `0` and `∞` joined by the half-line
`t ↦ -t / (1 - t)`, run from `0` to `∞`, form an oriented fat graph. Its plaquette is the slit
plane. -/
theorem exists_orientedFatGraph_arc_eq_ray (P : Finset (OnePoint ℂ))
    (hP : ∀ p ∈ P, (∃ z ∈ Complex.slitPlane, (z : OnePoint ℂ) = p) ∧ ∀ q ∈ P, p = q) :
    ∃ G : OrientedFatGraph (OnePoint ℂ) P Bool Unit, G.source = (fun _ => false) ∧
      G.target = (fun _ => true) ∧
      G.arc = fun _ t => if t < 1 then (((-(t / (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) else ∞ := by
  refine ⟨{ source := fun _ => false
            target := fun _ => true
            point := fun b => if b then ∞ else ((0 : ℂ) : OnePoint ℂ)
            point_injective := fun a b h => by cases a <;> cases b <;> simp at h ⊢
            arc := fun _ => negRay
            continuousOn_arc := fun _ => continuousOn_negRay
            arc_zero := fun _ => negRay_zero
            arc_one := fun _ => negRay_one
            injOn_arc := fun _ => injOn_negRay
            arc_ne_point := fun _ s hs v => by
              cases v
              · exact negRay_ne_zero hs
              · exact negRay_ne_infty hs
            arc_ne_arc := fun l l' h => absurd (Subsingleton.elim l l') h
            next := Equiv.refl _
            next_spec := ?_
            contractible_plaquette := fun x hx => ?_
            marked_notMem := fun p hp => ?_
            marked_eq := fun p hp q hq hqc => ?_ }, rfl, rfl, rfl⟩
  · intro v e he hv
    refine ⟨1, one_pos, fun r hr => ⟨fun _ => r / (1 + r), ?_⟩⟩
    have hr0 : 0 < r / (1 + r) := div_pos hr.1 (by linarith [hr.1])
    have hr1 : r / (1 + r) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith [hr.1]) two_pos]
      linarith [hr.2]
    rintro ⟨⟨⟩, b⟩ hb
    have hone : ∀ h' : Unit × Bool,
        endVertex (fun _ : Unit => false) (fun _ : Unit => true) h' = v → h' = ((), b) := by
      rintro ⟨⟨⟩, b'⟩ hb'
      rw [← hb] at hb'
      cases b <;> cases b' <;> first | rfl | exact absurd hb' (by decide)
    refine ⟨?_, hb, fun h' hh' hne => absurd (hone h' hh') hne⟩
    cases b
    · have hv0 : v = false := hb.symm
      subst hv0
      rcases he with rfl | rfl
      · obtain ⟨h1, h2, h3⟩ := negRay_crossing_zero hr
        exact ⟨hr0, hr1, h1, h2, h3⟩
      · exact absurd hv zero_mem_chartZero_source.2
    · have hv1 : v = true := hb.symm
      subst hv1
      rcases he with rfl | rfl
      · exact absurd hv infty_mem_chartInfty_source.2
      · obtain ⟨h1, h2, h3⟩ := negRay_crossing_infty hr
        exact ⟨hr0, hr1, h1, h2, h3⟩
  · rw [drawing_negRay] at hx ⊢
    rw [isConnected_compl_image_negRay.isPreconnected.connectedComponentIn hx]
    exact contractibleSpace_compl_image_negRay
  · rw [drawing_negRay, ← mem_compl_iff, compl_image_negRay]
    exact (hP p hp).1
  · exact (hP p hp).2 q hq

/-- The drawing of the point `∞` of the Riemann sphere and the real line as a loop at `∞` is the
loop. -/
theorem drawing_realLoop :
    drawing (fun _ : Unit => (∞ : OnePoint ℂ)) (fun _ : Unit => realLoop) =
      realLoop '' Icc 0 1 := by
  rw [drawing, iUnion_const, union_eq_right]
  rintro x ⟨_, rfl⟩
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, realLoop_zero⟩

/-- A loop with two plaquettes: on the Riemann sphere with marked points `P` off the real line, no
two of them in the same open half-plane, the vertex `∞` and the real line as a loop at `∞`, run from
`-∞` to `+∞` as `t ↦ (2t - 1) / (2 min t (1 - t))`, form an oriented fat graph. Its two plaquettes
are the upper and the lower half-plane, each may contain a marked point, and each of the two ends of
the loop follows the other. -/
theorem exists_orientedFatGraph_arc_eq_line (P : Finset (OnePoint ℂ))
    (hP : ∀ p ∈ P, ∃ z : ℂ, z.im ≠ 0 ∧ (z : OnePoint ℂ) = p)
    (hP' : ∀ z w : ℂ, (z : OnePoint ℂ) ∈ P → (w : OnePoint ℂ) ∈ P → 0 < z.im * w.im → z = w) :
    ∃ G : OrientedFatGraph (OnePoint ℂ) P Unit Unit,
      (G.arc = fun _ t => if 0 < t ∧ t < 1 then
        ((((2 * t - 1) / (2 * min t (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) else ∞) ∧
      G.next ((), false) = ((), true) ∧ G.next ((), true) = ((), false) := by
  refine ⟨{ source := fun _ => ()
            target := fun _ => ()
            point := fun _ => ∞
            point_injective := fun _ _ _ => rfl
            arc := fun _ => realLoop
            continuousOn_arc := fun _ => continuousOn_realLoop
            arc_zero := fun _ => realLoop_zero
            arc_one := fun _ => realLoop_one
            injOn_arc := fun _ => injOn_realLoop
            arc_ne_point := fun _ s hs _ => realLoop_ne_infty hs
            arc_ne_arc := fun l l' h => absurd (Subsingleton.elim l l') h
            next := Equiv.prodCongr (Equiv.refl Unit) Equiv.boolNot
            next_spec := ?_
            contractible_plaquette := fun x hx => ?_
            marked_notMem := fun p hp => ?_
            marked_eq := fun p hp q hq hqc => ?_ }, rfl, rfl, rfl⟩
  · intro v e he hv
    rcases he with rfl | rfl
    · exact absurd hv infty_mem_chartInfty_source.2
    refine ⟨1, one_pos, fun r hr => ⟨fun _ => r / (2 * (1 + r)), ?_⟩⟩
    have hr0 : 0 < r / (2 * (1 + r)) := div_pos hr.1 (by linarith [hr.1])
    have hr1 : r / (2 * (1 + r)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith [hr.1]) two_pos]
      linarith [hr.1]
    rintro ⟨⟨⟩, b⟩ -
    refine ⟨?_, rfl, ?_⟩
    · cases b
      · obtain ⟨h1, h2, h3⟩ := realLoop_crossing_start hr.1
        refine ⟨hr0, hr1, h1, h2, ?_⟩
        change ‖chartInfty (realLoop (r / (2 * (1 + r)))) - chartInfty ∞‖ = r
        rw [h3, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      · obtain ⟨h1, h2, h3⟩ := realLoop_crossing_finish hr.1
        refine ⟨hr0, hr1, h1, h2, ?_⟩
        change ‖chartInfty (realLoop (1 - r / (2 * (1 + r)))) - chartInfty ∞‖ = r
        rw [h3, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    · rintro ⟨⟨⟩, b'⟩ - hne
      have hb : b' = !b := by
        cases b <;> cases b' <;> first | rfl | exact absurd rfl hne
      subst hb
      exact le_rfl
  · rw [drawing_realLoop] at hx ⊢
    have hx' := hx
    rw [← mem_compl_iff, compl_image_realLoop] at hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    rcases lt_or_gt_of_ne hz with h | h
    · rw [connectedComponentIn_compl_image_realLoop_of_neg h]
      exact contractibleSpace_image_lower
    · rw [connectedComponentIn_compl_image_realLoop_of_pos h]
      exact contractibleSpace_image_upper
  · rw [drawing_realLoop, ← mem_compl_iff, compl_image_realLoop]
    exact hP p hp
  · rw [drawing_realLoop] at hqc
    obtain ⟨z, hz, rfl⟩ := hP p hp
    rcases lt_or_gt_of_ne hz with h | h
    · rw [connectedComponentIn_compl_image_realLoop_of_neg h] at hqc
      obtain ⟨w, hw, rfl⟩ := hqc
      rw [hP' z w hp hq (mul_pos_of_neg_of_neg h hw)]
    · rw [connectedComponentIn_compl_image_realLoop_of_pos h] at hqc
      obtain ⟨w, hw, rfl⟩ := hqc
      rw [hP' z w hp hq (mul_pos h hw)]

/-- An oriented fat graph on the Riemann sphere whose only link is the real line as a loop at
`∞` has its vertex at `∞`, and its drawing is the loop. -/
theorem drawing_of_arc_eq_line {P : Finset (OnePoint ℂ)}
    (G : OrientedFatGraph (OnePoint ℂ) P Unit Unit)
    (hG : G.arc = fun _ t => if 0 < t ∧ t < 1 then
      ((((2 * t - 1) / (2 * min t (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) else ∞) :
    drawing G.point G.arc = realLoop '' Icc 0 1 := by
  have hG' : G.arc = fun _ => realLoop := hG
  have hpt : G.point = fun _ => ∞ := by
    funext v
    have h0 := G.arc_zero ()
    rw [hG'] at h0
    exact h0.symm.trans realLoop_zero
  rw [hpt, hG', drawing_realLoop]

/-- A marked point is allowed in each plaquette, two in one plaquette are not: an oriented fat
graph on the Riemann sphere whose only link is the real line as a loop at `∞` has no two marked
points in the same open half-plane; so `i` and `2i` cannot both be marked. -/
theorem eq_of_arc_eq_line {P : Finset (OnePoint ℂ)}
    (G : OrientedFatGraph (OnePoint ℂ) P Unit Unit)
    (hG : G.arc = fun _ t => if 0 < t ∧ t < 1 then
      ((((2 * t - 1) / (2 * min t (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) else ∞) :
    (∀ z w : ℂ, (z : OnePoint ℂ) ∈ P → (w : OnePoint ℂ) ∈ P → 0 < z.im * w.im → z = w) ∧
      ¬ (((Complex.I : ℂ) : OnePoint ℂ) ∈ P ∧ ((2 * Complex.I : ℂ) : OnePoint ℂ) ∈ P) := by
  have key : ∀ z w : ℂ, (z : OnePoint ℂ) ∈ P → (w : OnePoint ℂ) ∈ P → 0 < z.im * w.im →
      z = w := by
    intro z w hz hw hzw
    have hz0 : z.im ≠ 0 := fun h => by simp [h] at hzw
    refine OnePoint.coe_injective (G.marked_eq _ hz _ hw ?_)
    rw [drawing_of_arc_eq_line G hG]
    rcases lt_or_gt_of_ne hz0 with h | h
    · rw [connectedComponentIn_compl_image_realLoop_of_neg h]
      exact ⟨w, neg_of_mul_pos_right hzw h.le, rfl⟩
    · rw [connectedComponentIn_compl_image_realLoop_of_pos h]
      exact ⟨w, pos_of_mul_pos_right hzw h.le, rfl⟩
  refine ⟨key, fun h => ?_⟩
  have h2 := congrArg Complex.im (key _ _ h.1 h.2 (by simp))
  simp at h2

/-- The two ends of a loop at a vertex without other links follow each other. -/
theorem next_eq_of_unit {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [ConnectedSpace S] {P : Finset S} (G : OrientedFatGraph S P Unit Unit) :
    G.next ((), false) = ((), true) ∧ G.next ((), true) = ((), false) := by
  have hc : G.next.SameCycle ((), false) ((), true) := G.sameCycle_next rfl
  have h1 : G.next ((), false) ≠ ((), false) := fun h =>
    absurd (hc.eq_of_left h) (by decide)
  have h2 : G.next ((), true) ≠ ((), true) := fun h =>
    absurd (hc.eq_of_right h) (by decide)
  constructor
  · rcases hn : G.next ((), false) with ⟨⟨⟩, b⟩
    cases b
    · exact absurd hn h1
    · rfl
  · rcases hn : G.next ((), true) with ⟨⟨⟩, b⟩
    cases b
    · rfl
    · exact absurd hn h2

/-- One vertex without links on the Riemann sphere is an oriented fat graph exactly when there is at
most one marked point and the vertex is not marked: the plaquette is the plane. -/
theorem exists_orientedFatGraph_point_eq_infty_iff (P : Finset (OnePoint ℂ)) :
    (∃ G : OrientedFatGraph (OnePoint ℂ) P Unit Empty, G.point = fun _ => ∞) ↔
      ∀ p ∈ P, p ≠ ∞ ∧ ∀ q ∈ P, p = q := by
  have hd : ∀ arc : Empty → ℝ → OnePoint ℂ,
      drawing (fun _ : Unit => (∞ : OnePoint ℂ)) arc = {∞} := fun arc => by
    rw [drawing_of_isEmpty, range_const]
  constructor
  · rintro ⟨G, hG⟩
    have h : ∀ p ∈ P, p ≠ ∞ := fun p hp => by
      have h := G.marked_notMem p hp
      rwa [hG, hd] at h
    refine fun p hp => ⟨h p hp, fun q hq => G.marked_eq p hp q hq ?_⟩
    rw [hG, hd, isConnected_compl_infty.isPreconnected.connectedComponentIn (h p hp)]
    exact h q hq
  · intro hP
    refine ⟨{ source := Empty.elim
              target := Empty.elim
              point := fun _ => ∞
              point_injective := fun _ _ _ => rfl
              arc := Empty.elim
              continuousOn_arc := fun l => l.elim
              arc_zero := fun l => l.elim
              arc_one := fun l => l.elim
              injOn_arc := fun l => l.elim
              arc_ne_point := fun l => l.elim
              arc_ne_arc := fun l => l.elim
              next := 1
              next_spec := fun _ _ _ _ => ⟨1, one_pos, fun _ _ => ⟨fun _ => 0, fun h => h.1.elim⟩⟩
              contractible_plaquette := fun x hx => ?_
              marked_notMem := fun p hp => ?_
              marked_eq := fun p hp q hq _ => (hP p hp).2 q hq }, rfl⟩
    · rw [hd] at hx ⊢
      rw [isConnected_compl_infty.isPreconnected.connectedComponentIn hx]
      exact contractibleSpace_compl_infty
    · rw [hd]
      exact (hP p hp).1

/-- Two vertices without links on the Riemann sphere are not an oriented fat graph: the plaquette
is a punctured plane, which is not contractible. -/
theorem not_exists_orientedFatGraph_point_eq_zero_infty :
    ¬ ∃ G : OrientedFatGraph (OnePoint ℂ) ∅ Bool Empty,
      G.point = fun b => if b then ∞ else ((0 : ℂ) : OnePoint ℂ) := by
  rintro ⟨G, hG⟩
  have hd : drawing G.point G.arc = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    rw [drawing_of_isEmpty, hG]
    ext x
    simp
  have hx : ((1 : ℂ) : OnePoint ℂ) ∉ drawing G.point G.arc := by
    rw [hd]
    simp
  have h := G.contractible_plaquette _ hx
  rw [hd] at hx h
  rw [isConnected_compl_zero_infty.isPreconnected.connectedComponentIn hx] at h
  exact not_contractibleSpace_compl_zero_infty h

/-- Two vertices at the same point of the Riemann sphere are not an oriented fat graph. -/
theorem not_exists_orientedFatGraph_point_eq_const :
    ¬ ∃ G : OrientedFatGraph (OnePoint ℂ) ∅ Bool Empty, G.point = fun _ => ∞ := by
  rintro ⟨G, hG⟩
  have h : G.point true = G.point false := by rw [hG]
  exact Bool.noConfusion (G.point_injective h)

/-- The cyclic order of an oriented fat graph is determined by its drawing: two oriented fat
graphs with the same links, drawn along arcs that agree on `[0, 1]`, have the same cyclic order.
The values of the arcs outside `[0, 1]` play no role. -/
theorem next_eq_of_source_eq_of_target_eq_of_eqOn_arc {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {P : Finset S}
    {V L : Type*} [Finite V] [Finite L] (G G' : OrientedFatGraph S P V L)
    (hs : G.source = G'.source) (ht : G.target = G'.target)
    (ha : ∀ l, EqOn (G.arc l) (G'.arc l) (Icc 0 1)) : G.next = G'.next :=
  G.next_eq_of_eqOn_arc G' hs ht ha

/-- The cyclic order does not depend on how the arcs are run: if the arcs of a second oriented
fat graph are those of the first run through continuous increasing changes `φ l` of the parameter
of `[0, 1]`, the two cyclic orders agree. -/
theorem next_eq_of_source_eq_of_target_eq_of_arc_eq_comp {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {P : Finset S}
    {V L : Type*} [Finite V] [Finite L] (G G' : OrientedFatGraph S P V L)
    (hs : G.source = G'.source) (ht : G.target = G'.target) (φ : L → ℝ → ℝ)
    (hφc : ∀ l, ContinuousOn (φ l) (Icc 0 1)) (hφm : ∀ l, StrictMonoOn (φ l) (Icc 0 1))
    (hφ0 : ∀ l, φ l 0 = 0) (hφ1 : ∀ l, φ l 1 = 1)
    (ha : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, G'.arc l s = G.arc l (φ l s)) : G.next = G'.next :=
  G.next_eq_of_arc_eq_comp G' hs ht φ hφc hφm hφ0 hφ1 ha

/-- The cyclic order is one cycle at every vertex: two ends lie in the same cycle of `next`
exactly when they lie at the same vertex. -/
theorem sameCycle_next_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [ConnectedSpace S] {P : Finset S} {V L : Type*} [Finite V] [Finite L]
    (G : OrientedFatGraph S P V L) (h h' : L × Bool) :
    G.next.SameCycle h h' ↔ endVertex G.source G.target h = endVertex G.source G.target h' :=
  ⟨fun hc => (G.endVertex_eq_of_sameCycle hc).symm, G.sameCycle_next⟩

/-- The drawing of an oriented fat graph is closed, and its plaquettes are open. -/
theorem isOpen_connectedComponentIn_compl_drawing {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {P : Finset S}
    {V L : Type*} [Finite V] [Finite L] (G : OrientedFatGraph S P V L) (x : S) :
    IsClosed (drawing G.point G.arc) ∧
      IsOpen (connectedComponentIn (drawing G.point G.arc)ᶜ x) := by
  have hc : IsClosed (drawing G.point G.arc) :=
    (finite_range G.point).isClosed.union (isClosed_iUnion_of_finite fun l =>
      (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc l)).isClosed)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  exact ⟨hc, hc.isOpen_compl.connectedComponentIn⟩

/-- The cyclic order moves an end to an end at the same vertex; an end alone at its vertex follows
itself. -/
theorem next_eq_self_of_forall {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {P : Finset S} {V L : Type*} [Finite V]
    [Finite L] (G : OrientedFatGraph S P V L) (h : L × Bool) :
    endVertex G.source G.target (G.next h) = endVertex G.source G.target h ∧
      ((∀ h', endVertex G.source G.target h' = endVertex G.source G.target h → h' = h) →
        G.next h = h) :=
  ⟨G.endVertex_next h, fun hh => hh _ (G.endVertex_next h)⟩

end RiemannSurface

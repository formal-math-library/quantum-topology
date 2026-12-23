/-
Tests for the reading of annular codes off plane diagrams.
-/
import Canon.Diagram.AnnularPresents
import Canon.Diagram.AnnularCode.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.AnnularLink.Sanity
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.FurtherTheory.AnnularDiagrams.OppositeCircles
import Canon.Lemmas.FurtherTheory.AnnularDiagrams.SteepCore
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.FurtherNotions.AnnularDiagrams.TrefoilBraid

/-!
# Tests for annular diagrams of annular links

The counterclockwise circle about the origin has the code of the circle around the puncture that
the path reaches from the left of the curve, and is the diagram of the core of the thickened
annulus; the codes with the other side, or without a meeting, are not its codes.  Every plane
diagram off the origin has a code, and a link has a diagram exactly if it is annular.  The
projected trefoil winds twice about the origin and has the code of the closed braid with three
crossings.  A curve through the origin has no code.  The closed braids with one and with three
crossings in the thickened annulus have their codes, and the code of a mirror image is refused.
Two concentric circles of opposite directions show that the meetings are listed from the puncture
outwards, and a core circle with a vertical tangent, whose own shadow is no plane diagram, that a
diagram stands for an isotopy class.
-/

namespace Diagram

namespace AnnularPresentsSanity

open Example Real
open scoped ContDiff

noncomputable section

/-! ### The circle about the origin -/

/-- The counterclockwise circle of radius `3/2` about the origin. -/
def circlePlane : PlaneDiagram 1 where
  toFun _ t := (3 / 2 : ℝ) • roundCurve t
  contDiff' _ := contDiff_roundCurve.const_smul (3 / 2 : ℝ)
  periodic' _ t := by simp only [periodic_roundCurve t]
  deriv_ne_zero' _ t := by
    rw [show deriv (fun t => (3 / 2 : ℝ) • roundCurve t) t =
      (3 / 2 : ℝ) • (!₂[-sin t, cos t] : EuclideanSpace ℝ (Fin 2)) from
        ((hasDerivAt_roundCurve t).const_smul (3 / 2 : ℝ)).deriv]
    exact smul_ne_zero (by norm_num)
      ((hasDerivAt_roundCurve t).deriv ▸ deriv_roundCurve_ne_zero t)
  transversal' i j _ _ h hne :=
    absurd ⟨Subsingleton.elim i j, roundCurve_injective (smul_right_injective _ (by norm_num) h)⟩
      hne
  no_triple' i j _ _ _ _ h _ :=
    Or.inl ⟨Subsingleton.elim i j, roundCurve_injective (smul_right_injective _ (by norm_num) h)⟩
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j _ _ h hne :=
    absurd ⟨Subsingleton.elim i j, roundCurve_injective (smul_right_injective _ (by norm_num) h)⟩
      hne

/-- The circle has no crossing. -/
theorem circlePlane_crossings : circlePlane.crossings = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne ⟨Subsingleton.elim i j,
    roundCurve_injective (smul_right_injective _ (by norm_num : (3 / 2 : ℝ) ≠ 0)
      (h1.trans h2.symm))⟩

/-- The coordinates of the circle. -/
theorem circlePlane_apply (i : Fin 1) (t : ℝ) :
    circlePlane i t 0 = 3 / 2 * cos t ∧ circlePlane i t 1 = 3 / 2 * sin t :=
  ⟨rfl, rfl⟩

/-- Along the circle the velocity and the position make a negative pair. -/
theorem planeDet_circlePlane (i : Fin 1) (t : ℝ) :
    planeDet (deriv (circlePlane i) t) (circlePlane i t) = -(9 / 4) := by
  have h : deriv (circlePlane i) t =
      (3 / 2 : ℝ) • (!₂[-sin t, cos t] : EuclideanSpace ℝ (Fin 2)) :=
    ((hasDerivAt_roundCurve t).const_smul (3 / 2 : ℝ)).deriv
  rw [h, planeDet, (circlePlane_apply i t).1, (circlePlane_apply i t).2]
  simp
  linear_combination (-(9 / 4) : ℝ) * sin_sq_add_cos_sq t

/-- The circle avoids the origin. -/
theorem circlePlane_ne_zero (i : Fin 1) (t : ℝ) : circlePlane i t ≠ 0 := by
  intro h
  have h0 := planeDet_circlePlane i t
  rw [h] at h0
  simp [planeDet] at h0

/-- The direction of the loop of `annularCore b`. -/
def coreOrientation (b : Bool) : (annularCore b).toPD.Orientation :=
  unlinkOrientation 1 fun _ => false

/-- The loop code is placed on the circle. -/
theorem isMarking_circle :
    (unlink 1).IsMarking (unlinkOrientation 1 fun _ => false) circlePlane (fun d => d.1.elim0)
      fun d => d.1.elim0 := by
  refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
    fun d => d.1.elim0, ?_⟩
  · rw [circlePlane_crossings]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
  · show 1 = Nat.card {i : Fin 1 // ∀ t, circlePlane i t ∉ circlePlane.crossings}
    rw [circlePlane_crossings]
    simp

/-- The counterclockwise circle about the origin has the code of the circle around the puncture
that the ray reaches from the side `true`, the left one. -/
theorem presents_core : (annularCore true).Presents (coreOrientation true) circlePlane := by
  refine ⟨circlePlane_ne_zero, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => 0,
    isMarking_circle, ⟨fun a b _ => @Subsingleton.elim (Fin 1) _ a b,
      fun l t => by rw [circlePlane_crossings]; exact Set.notMem_empty _⟩,
    0, fun _ => 0, fun _ => 0, fun a b hab => ?_, fun m => ⟨3 / 2, by norm_num, ?_⟩,
    fun i t ⟨r, hr, hit⟩ => ⟨(0 : Fin 1), Subsingleton.elim i 0, ?_⟩,
    fun m => by rw [planeDet_circlePlane]; norm_num, fun m => ?_⟩
  · have h1 : a.1 < 1 := a.2
    have h2 : b.1 < 1 := b.2
    have := Fin.lt_def.1 hab
    omega
  · ext a
    fin_cases a <;> simp [AnnularPD.rayPoint, circlePlane_apply]
  · have e0 := congrFun (congrArg WithLp.ofLp hit) 0
    have e1 := congrFun (congrArg WithLp.ofLp hit) 1
    simp [AnnularPD.rayPoint, circlePlane_apply] at e0 e1
    have hs : sin t = 0 := by linarith
    have hc : cos t = 1 := by
      have h2 := sin_sq_add_cos_sq t
      rw [hs] at h2
      nlinarith
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by simp [hc]) (by simp [hs])
  · have hm : m = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ m 0
    subst hm
    refine ⟨rfl, ?_⟩
    rw [planeDet_circlePlane]
    norm_num

/-- The code in which the path reaches the circle from the right is not the code of the
counterclockwise circle. -/
theorem not_presents_core_false (o : (annularCore false).toPD.Orientation) :
    ¬ (annularCore false).Presents o circlePlane := by
  rintro ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, -, -, -, -, h⟩
  obtain ⟨-, h0⟩ := h (0 : Fin 1)
  rw [planeDet_circlePlane] at h0
  have := h0.1 rfl
  norm_num at this

/-- A code without a meeting is not the code of a circle about the origin, whichever ray is
taken: every ray meets it. -/
theorem not_presents_small (o : annularSmall.toPD.Orientation) :
    ¬ annularSmall.Presents o circlePlane := by
  rintro ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, -, -, h, -, -⟩
  obtain ⟨m, -⟩ := h 0 α ⟨3 / 2, by norm_num, by
    ext a
    fin_cases a <;> simp [AnnularPD.rayPoint, circlePlane_apply]⟩
  exact m.elim0

/-- The code of the circle around the puncture is a diagram of the core of the thickened
annulus. -/
theorem isDiagramOf_core :
    (annularCore true).IsDiagramOf (coreOrientation true) Knot.AnnularLinkSanity.core := by
  refine ⟨Knot.AnnularLinkSanity.core, circlePlane,
    (Knot.AnnularLinkSanity.annularIsotopic_reindex _
      Knot.AnnularLinkSanity.isAnnular_core_small.1 1).1, ⟨fun i t => ?_, ?_⟩, presents_core⟩
  · ext a
    fin_cases a <;>
      simp [vertProj, Knot.AnnularLinkSanity.core, Knot.AnnularLinkSanity.circleLink_apply,
        Knot.AnnularLinkSanity.circleCurve, circlePlane_apply]
  · intro i j s t h hne
    exact absurd ⟨Subsingleton.elim i j,
      roundCurve_injective (smul_right_injective _ (by norm_num : (3 / 2 : ℝ) ≠ 0) h)⟩ hne

/-- Property. Being a diagram of a link depends only on its annular isotopy class. -/
theorem isDiagramOf_of_annularIsotopic {k : ℕ} (A : AnnularPD) (o : A.toPD.Orientation)
    (L L' : Knot.AnnularLinkSanity.SpaceLink k) (hL : L.AnnularIsotopic L')
    (h : A.IsDiagramOf o L) : A.IsDiagramOf o L' := by
  obtain ⟨K, P, hK, hP, hA⟩ := h
  exact ⟨K, P, hL.symm.trans hK, hP, hA⟩

/-- Example. A diagram stands for the isotopy class: the code of the core is a diagram of every
round circle about the axis in the thickened annulus, whatever its radius and height. -/
theorem isDiagramOf_circleLink (r z : ℝ) (hr : 1 < r ∧ r < 2) (hz : 0 < z ∧ z < 1) :
    (annularCore true).IsDiagramOf (coreOrientation true)
      (Knot.AnnularLinkSanity.circleLink 0 r z (zero_lt_one.trans hr.1)) :=
  isDiagramOf_of_annularIsotopic _ _ _ _
    (Knot.AnnularLinkSanity.annularIsotopic_circleLink (3 / 2) r (1 / 2) z (by norm_num) hr
      (by norm_num) hz)
    isDiagramOf_core

/-- Two circles are a diagram of no knot. -/
theorem not_isDiagramOf_twoCores (o : annularTwoCores.toPD.Orientation)
    (L : Knot.AnnularLinkSanity.SpaceLink 1) : ¬ annularTwoCores.IsDiagramOf o L := by
  rintro ⟨K, P, -, -, -, comp, par, loop, -, ⟨hinj, -⟩, -⟩
  exact absurd (hinj (Subsingleton.elim (loop (0 : Fin 2)) (loop (1 : Fin 2))))
    (Fin.ne_of_val_ne (by decide))

/-- Property. A plane diagram through the origin has no annular code. -/
theorem not_presents_kinkPlane (A : AnnularPD) (o : A.toPD.Orientation) :
    ¬ A.Presents o kinkPlane := fun h =>
  h.1 0 0 (by rw [kinkPlane_apply]; exact (kinkCurve_eq_zero_iff 0).2 sin_zero)

/-- Property. If the path meets nothing, some ray from the origin misses the diagram. -/
theorem exists_ray_of_gamma_nil {k : ℕ} (A : AnnularPD) (o : A.toPD.Orientation)
    (P : PlaneDiagram k) (h : A.Presents o P) (hnil : A.gamma = []) :
    ∃ α : ℝ, ∀ i t, ∀ r > 0, P i t ≠ AnnularPD.rayPoint α r := by
  obtain ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, -, -, hall, -, -⟩ := h
  refine ⟨α, fun i t r hr hp => ?_⟩
  obtain ⟨m, -⟩ := hall i t ⟨r, hr, hp⟩
  have hm := m.2
  simp [hnil] at hm

/-- Property. Only annular links have annular diagrams. -/
theorem isAnnular_of_isDiagramOf {k : ℕ} (A : AnnularPD) (o : A.toPD.Orientation)
    (L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) k) (h : A.IsDiagramOf o L) : L.IsAnnular := by
  obtain ⟨K, P, hK, -, -⟩ := h
  exact (Knot.AnnularLinkSanity.isAnnular_of_annularIsotopic hK).1

/-- Every plane diagram that avoids the origin has an annular code. -/
theorem exists_presents {k : ℕ} (P : PlaneDiagram k) (hP : ∀ i t, P i t ≠ 0) :
    ∃ (A : AnnularPD) (o : A.toPD.Orientation), A.Presents o P :=
  AnnularPD.exists_presents P hP

/-- A link has a diagram on the annulus exactly if it is annular. -/
theorem exists_isDiagramOf_iff {k : ℕ} (L : Knot.AnnularLinkSanity.SpaceLink k) :
    (∃ (A : AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L) ↔ L.IsAnnular :=
  ⟨fun ⟨A, o, h⟩ => isAnnular_of_isDiagramOf A o L h, AnnularPD.exists_isDiagramOf L⟩

/-! ### The trefoil about the origin -/

/-- The direction of the closed braid in which the curve runs out of every crossing along the
darts `2` and `3`. -/
def trefoilOrientation : annularTrefoil.toPD.Orientation := trefoilCodeOrientation true

open TrefoilProjection in
/-- The velocity and the position of the projected trefoil make a negative pair at the two
parameters where the curve meets the positive half axis. -/
theorem planeDet_trefoilPlane (i : Fin 1) :
    planeDet (deriv (trefoilPlane i) π) (trefoilPlane i π) = -2 ∧
      planeDet (deriv (trefoilPlane i) 0) (trefoilPlane i 0) = -18 := by
  have h3 : cos (3 * π) = -1 := by
    rw [show 3 * π = π + (1 : ℕ) * (2 * π) by push_cast; ring, cos_add_nat_mul_two_pi, cos_pi]
  have s3 : sin (3 * π) = 0 := by
    rw [show 3 * π = π + (1 : ℕ) * (2 * π) by push_cast; ring, sin_add_nat_mul_two_pi, sin_pi]
  constructor
  · show planeDet (deriv trefoilPlaneCurve π) (trefoilPlaneCurve π) = -2
    rw [deriv_trefoilPlaneCurve]
    simp [planeDet, trefoilPlaneCurve, dx, dy, x, y, h3, s3]
    norm_num
  · show planeDet (deriv trefoilPlaneCurve 0) (trefoilPlaneCurve 0) = -18
    rw [deriv_trefoilPlaneCurve]
    simp [planeDet, trefoilPlaneCurve, dx, dy, x, y]
    norm_num

open TrefoilProjection in
/-- The projected trefoil has the code of the closed two-strand braid with three crossings: the
ray meets it first on the inner and then on the outer strand. -/
theorem presents_trefoil : annularTrefoil.Presents trefoilOrientation trefoilPlane := by
  have hr : ∀ t, 1 ≤ 2 + cos (3 * t) := fun t => by linarith [neg_one_le_cos (3 * t)]
  have hx : ∀ t, trefoilPlaneCurve t 0 = (2 + cos (3 * t)) * cos (2 * t) ∧
      trefoilPlaneCurve t 1 = (2 + cos (3 * t)) * sin (2 * t) := fun t => ⟨rfl, rfl⟩
  have h3 : cos (3 * π) = -1 := by
    rw [show 3 * π = π + (1 : ℕ) * (2 * π) by push_cast; ring, cos_add_nat_mul_two_pi, cos_pi]
  have hpi : trefoilPlaneCurve π = AnnularPD.rayPoint 0 1 := by
    ext a
    fin_cases a <;> simp [AnnularPD.rayPoint, hx, h3] <;> norm_num
  have h0 : trefoilPlaneCurve 0 = AnnularPD.rayPoint 0 3 := by
    ext a
    fin_cases a <;> simp [AnnularPD.rayPoint, hx] <;> norm_num
  refine ⟨fun i t h => ?_, fun _ => 0, fun d => trefoilParam (trefoilSlot d),
    fun l => Fin.elim0 l,
    ⟨fun d => ⟨rfl, congrArg trefoilParam (trefoilSlot_opp d)⟩,
      fun c => trefoilPlane_trefoilParam_eq 0 0 (trefoilSlot_zero_one c).1,
      fun c => ⟨fun _ => z_trefoilParam_of_even (trefoilSlot_zero_one c).2, fun _ => rfl⟩,
      fun c => ⟨fun _ => lt_of_lt_of_eq (by norm_num) (planeDet_deriv_trefoilPlane 0 0
        (trefoilSlot_zero_one c).2 (trefoilSlot_zero_one c).1).symm, fun _ => rfl⟩,
      bijOn_trefoilPlane 0,
      fun d hd => ⟨π / 3, by positivity, sameParam_trefoilParam (trefoilSlot_edge d hd),
        trefoilPlane_not_mem_crossings 0 _⟩,
      card_trefoilPlane_free.symm⟩,
    ⟨fun a => Fin.elim0 a, fun l => Fin.elim0 l⟩,
    0, fun _ => 0, fun m => if m.1 = 0 then π else 0, fun a b hab => ?_, fun m => ?_,
    fun i t ⟨r, hr0, hit⟩ => ?_, fun m => ?_, fun m => ?_⟩
  · have h' : trefoilPlaneCurve t = 0 := h
    have h1 := radius_sq t
    have e0 : x t = 0 := by simpa [trefoilPlaneCurve] using congrFun (congrArg WithLp.ofLp h') 0
    have e1 : y t = 0 := by simpa [trefoilPlaneCurve] using congrFun (congrArg WithLp.ofLp h') 1
    rw [e0, e1] at h1
    nlinarith [hr t]
  · have hb : b.1 < 2 := b.2
    have hlt := Fin.lt_def.1 hab
    have ha : a.1 = 0 := by omega
    have hb1 : b.1 = 1 := by omega
    simp only [ha, hb1, if_true, one_ne_zero, if_false, trefoilPlane_apply, hpi, h0]
    simp [AnnularPD.rayPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rcases eq_or_ne m.1 0 with hm | hm
    · exact ⟨1, one_pos, by simp only [trefoilPlane_apply, if_pos hm, hpi]⟩
    · exact ⟨3, by norm_num, by simp only [trefoilPlane_apply, if_neg hm, h0]⟩
  · rw [trefoilPlane_apply] at hit
    have e0 := congrFun (congrArg WithLp.ofLp hit) 0
    have e1 := congrFun (congrArg WithLp.ofLp hit) 1
    simp [AnnularPD.rayPoint, hx] at e0 e1
    have hs : sin (2 * t) = 0 := e1.resolve_left (by linarith [hr t])
    have hc : cos (2 * t) = 1 := by
      rcases sin_eq_zero_iff_cos_eq.1 hs with h' | h'
      · exact h'
      · rw [h'] at e0
        nlinarith [hr t]
    obtain ⟨k, hk⟩ := (cos_eq_one_iff (2 * t)).1 hc
    rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · refine ⟨(1 : Fin 2), Subsingleton.elim i 0, l, ?_⟩
      push_cast at hk
      simp
      linarith
    · refine ⟨(0 : Fin 2), Subsingleton.elim i 0, l, ?_⟩
      push_cast at hk
      simp
      linarith
  · obtain ⟨hd1, hd0⟩ := planeDet_trefoilPlane (0 : Fin 1)
    rcases eq_or_ne m.1 0 with hm | hm
    · simp only [if_pos hm]; rw [hd1]; norm_num
    · simp only [if_neg hm]; rw [hd0]; norm_num
  · obtain ⟨hd1, hd0⟩ := planeDet_trefoilPlane (0 : Fin 1)
    have hθ : ∀ (s : ℕ), ∀ τ ∈ Set.Ioc (0 : ℝ) (π / 6),
        trefoilPlane 0 (trefoilParam s + τ) ∉ trefoilPlane.crossings := fun s τ hτ =>
      trefoilPlane_not_mem_crossings 0 s τ ⟨hτ.1, by linarith [hτ.2, pi_pos]⟩
    have hm : m = (0 : Fin 2) ∨ m = (1 : Fin 2) := (by decide : ∀ m : Fin 2, m = 0 ∨ m = 1) m
    rcases hm with rfl | rfl
    · show AnnularPD.IsMeeting annularTrefoil _ _ _ _ _ 0 π
        (Sum.inl (((1 : Fin 3), (0 : ZMod 4)) : annularTrefoil.toPD.Dart))
      simp only [AnnularPD.IsMeeting]
      rw [if_neg (by rw [hd1]; norm_num)]
      refine ⟨by trivial, by trivial, π / 6, by positivity, ⟨rfl, 0, ?_⟩, hθ _⟩
      show π - (trefoilParam 2 + π / 6) = _
      simp only [trefoilParam]
      push_cast
      ring
    · show AnnularPD.IsMeeting annularTrefoil _ _ _ _ _ 0 0
        (Sum.inl (((1 : Fin 3), (1 : ZMod 4)) : annularTrefoil.toPD.Dart))
      simp only [AnnularPD.IsMeeting]
      rw [if_neg (by rw [hd0]; norm_num)]
      refine ⟨by trivial, by trivial, π / 6, by positivity, ⟨rfl, -1, ?_⟩, hθ _⟩
      show 0 - (trefoilParam 5 + π / 6) = _
      simp only [trefoilParam]
      push_cast
      ring

/-- The code of the closed braid with two strands and three crossings, directed as the braid, is a
diagram of this closed braid in the thickened annulus, which runs twice around the axis. -/
theorem isDiagramOf_trefoil :
    annularTrefoil.IsDiagramOf trefoilOrientation Knot.closedTrefoilBraid :=
  presents_trefoil.isDiagramOf_closedTrefoilBraid

/-- The same written out over the code of the left trefoil: the path reaches the two strands from
the sides of the darts `0` and `1` of the crossing `1`. -/
theorem presents_trefoilCode :
    ∃ h, (AnnularPD.mk (trefoilCode true)
      [Sum.inl ((1 : Fin 3), (0 : ZMod 4)), Sum.inl ((1 : Fin 3), (1 : ZMod 4))] h).Presents
        (trefoilCodeOrientation true) trefoilPlane :=
  ⟨annularTrefoil.isPuncturePath, presents_trefoil⟩

/-! ### The closed braid with one crossing -/

/-- The distance from the origin along the closed braid on two strands with one crossing. -/
def braidRadius (t : ℝ) : ℝ := 3 / 2 + cos t / 4

theorem braidRadius_mem (t : ℝ) : 5 / 4 ≤ braidRadius t ∧ braidRadius t ≤ 7 / 4 := by
  constructor <;> simp only [braidRadius] <;> linarith [cos_le_one t, neg_one_le_cos t]

/-- The curve in the plane that runs clockwise twice around the origin and crosses itself once, at
`(-3/2, 0)`, at the parameters `π/2` and `3π/2`. -/
def braidCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[braidRadius t * cos (2 * t), -(braidRadius t * sin (2 * t))]

theorem braidCurve_apply (t : ℝ) : braidCurve t 0 = braidRadius t * cos (2 * t) ∧
    braidCurve t 1 = -(braidRadius t * sin (2 * t)) :=
  ⟨rfl, rfl⟩

/-- The velocity of the curve. -/
def braidVelocity (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(sin t) / 4 * cos (2 * t) - 2 * braidRadius t * sin (2 * t),
    sin t / 4 * sin (2 * t) - 2 * braidRadius t * cos (2 * t)]

theorem deriv_braidCurve (t : ℝ) : deriv braidCurve t = braidVelocity t := by
  have hr : HasDerivAt braidRadius (-(sin t) / 4) t :=
    ((hasDerivAt_cos t).div_const 4).const_add (3 / 2)
  have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  refine HasDerivAt.deriv ?_
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun u => braidRadius u * cos (2 * u)) _ t
    exact (hr.mul h2.cos).congr_deriv (by simp [braidVelocity]; ring)
  · show HasDerivAt (fun u => -(braidRadius u * sin (2 * u))) _ t
    exact (hr.mul h2.sin).neg.congr_deriv (by simp [braidVelocity]; ring)

/-- Velocity and position always make a positive pair: the curve runs clockwise. -/
theorem planeDet_braidCurve (t : ℝ) :
    planeDet (deriv braidCurve t) (braidCurve t) = 2 * braidRadius t ^ 2 := by
  rw [deriv_braidCurve]
  simp [planeDet, braidVelocity, braidCurve]
  linear_combination 2 * braidRadius t ^ 2 * sin_sq_add_cos_sq (2 * t)

theorem braidCurve_ne_zero (t : ℝ) : braidCurve t ≠ 0 := fun h => by
  have h1 := planeDet_braidCurve t
  rw [h] at h1
  simp [planeDet] at h1
  nlinarith [(braidRadius_mem t).1]

theorem deriv_braidCurve_ne_zero (t : ℝ) : deriv braidCurve t ≠ 0 := fun h => by
  have h1 := planeDet_braidCurve t
  rw [h] at h1
  simp [planeDet] at h1
  nlinarith [(braidRadius_mem t).1]

/-- The two strands through a double point. -/
theorem braidCurve_double_point {s t : ℝ} (h : braidCurve s = braidCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) :
    cos s = 0 ∧ cos t = 0 ∧ sin s = -sin t ∧ (sin t = 1 ∨ sin t = -1) := by
  have e0 : braidRadius s * cos (2 * s) = braidRadius t * cos (2 * t) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have e1 : braidRadius s * sin (2 * s) = braidRadius t * sin (2 * t) :=
    neg_injective (congrFun (congrArg WithLp.ofLp h) 1)
  have hsq : braidRadius s ^ 2 = braidRadius t ^ 2 := by
    linear_combination (braidRadius s * cos (2 * s) + braidRadius t * cos (2 * t)) * e0 +
      (braidRadius s * sin (2 * s) + braidRadius t * sin (2 * t)) * e1 -
      braidRadius s ^ 2 * sin_sq_add_cos_sq (2 * s) + braidRadius t ^ 2 * sin_sq_add_cos_sq (2 * t)
  have hr : braidRadius s = braidRadius t :=
    (pow_left_inj₀ (by linarith [(braidRadius_mem s).1]) (by linarith [(braidRadius_mem t).1])
      two_ne_zero).1 hsq
  have hc : cos s = cos t := by simp only [braidRadius] at hr; linarith
  have hd : cos (2 * s) = cos (2 * t) ∧ sin (2 * s) = sin (2 * t) := by
    have hr0 : braidRadius t ≠ 0 := by linarith [(braidRadius_mem t).1]
    rw [hr] at e0 e1
    exact ⟨mul_left_cancel₀ hr0 e0, mul_left_cancel₀ hr0 e1⟩
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hd.1 hd.2
  have hst : s = t + k * π := by linarith
  rcases Int.even_or_odd k with hev | ⟨l, rfl⟩
  · obtain ⟨l, rfl⟩ := hev
    exact absurd ⟨l, by push_cast at hst; linarith⟩ hne
  · have hs : s = t + π + l * (2 * π) := by push_cast at hst; linarith
    have hc' : cos s = -cos t := by rw [hs, cos_add_int_mul_two_pi, cos_add_pi]
    have hs' : sin s = -sin t := by rw [hs, sin_add_int_mul_two_pi, sin_add_pi]
    have h0 : cos t = 0 := by linarith
    refine ⟨by linarith, h0, hs', ?_⟩
    rcases sin_eq_zero_iff_cos_eq.1 (show sin (t + π / 2) = 0 by rw [sin_add_pi_div_two, h0])
      with h' | h' <;> rw [cos_add_pi_div_two] at h'
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- At the double point the two velocities make a pair of sign `-sin t`. -/
theorem planeDet_braidCurve_double {s t : ℝ} (hs : cos s = 0) (ht : cos t = 0)
    (hst : sin s = -sin t) :
    planeDet (deriv braidCurve s) (deriv braidCurve t) = -(3 / 2) * sin t := by
  have h1 : ∀ u, cos u = 0 → cos (2 * u) = -1 ∧ sin (2 * u) = 0 := fun u hu =>
    ⟨by rw [cos_two_mul, hu]; norm_num, by rw [sin_two_mul, hu]; simp⟩
  rw [deriv_braidCurve, deriv_braidCurve]
  simp [planeDet, braidVelocity, braidRadius, h1 s hs, h1 t ht, hs, ht, hst]
  ring

theorem contDiff_braidRadius : ContDiff ℝ ∞ braidRadius :=
  contDiff_const.add (contDiff_cos.div_const 4)

/-- The closed braid with one crossing as a plane diagram: the strand through the parameter
`π/2` passes over. -/
def braidPlane : PlaneDiagram 1 where
  toFun _ := braidCurve
  contDiff' _ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_braidRadius.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact (contDiff_braidRadius.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).neg
  periodic' _ t := by
    have h : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
    simp only [braidCurve, braidRadius, cos_add_two_pi, h, cos_add_nat_mul_two_pi,
      sin_add_nat_mul_two_pi]
  deriv_ne_zero' _ := deriv_braidCurve_ne_zero
  transversal' i j s t h hne := by
    obtain ⟨hs, ht, hst, h1⟩ :=
      braidCurve_double_point h fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [planeDet_braidCurve_double hs ht hst]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  no_triple' i j k s t u h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    obtain ⟨hs, -, hst, -⟩ :=
      braidCurve_double_point h fun hk => h1 ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨-, hu, htu, -⟩ :=
      braidCurve_double_point h' fun hk => h2 ⟨Subsingleton.elim j k, hk⟩
    exact h3 ⟨Subsingleton.elim i k,
      Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (hs.trans hu.symm) (by rw [hst, htu, neg_neg])⟩
  IsOver _ t := sin t = 1
  isOver_periodic' _ t := by rw [sin_add_two_pi]
  isOver_crossing' i s h := by
    have hs : cos s = 0 := by nlinarith [sin_sq_add_cos_sq s]
    refine ⟨i, s + π, ?_, ?_⟩
    · have h2 : 2 * (s + π) = 2 * s + 2 * π := by ring
      simp only [braidCurve, braidRadius, cos_add_pi, hs, neg_zero, h2, cos_add_two_pi,
        sin_add_two_pi]
    · rintro ⟨-, m, hm⟩
      have h' := sin_add_int_mul_two_pi (s + π) m
      rw [show s + π + m * (2 * π) = s by linarith, sin_add_pi, h] at h'
      norm_num at h'
  isOver_xor' i j s t h hne := by
    obtain ⟨-, -, hst, h1⟩ :=
      braidCurve_double_point h fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    rcases h1 with h1 | h1 <;> rw [hst, h1] <;> norm_num

theorem braidPlane_apply (i : Fin 1) (t : ℝ) : braidPlane i t = braidCurve t := rfl

theorem braidCurve_of_cos_eq_zero {t : ℝ} (h : cos t = 0) : braidCurve t = !₂[-(3 / 2), 0] := by
  simp [braidCurve, braidRadius, cos_two_mul, sin_two_mul, h]

theorem sameParam_half_pi : ¬ SameParam (0 : Fin 1) 0 (3 * π / 2) (π / 2) := by
  rintro ⟨-, m, hm⟩
  have h := sin_add_int_mul_two_pi (π / 2) m
  rw [show π / 2 + m * (2 * π) = π / 2 + π by linarith, sin_add_pi, sin_pi_div_two] at h
  norm_num at h

theorem cos_three_half_pi : cos (3 * π / 2) = 0 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]

/-- Its only crossing is `(-3/2, 0)`. -/
theorem braidPlane_crossings : braidPlane.crossings = {!₂[-(3 / 2), 0]} := by
  ext p
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    rw [← h1, braidPlane_apply]
    exact braidCurve_of_cos_eq_zero (braidCurve_double_point (h1.trans h2.symm)
      fun hk => hne ⟨Subsingleton.elim i j, hk⟩).1
  · rintro rfl
    exact ⟨0, 0, 3 * π / 2, π / 2, braidCurve_of_cos_eq_zero cos_three_half_pi,
      braidCurve_of_cos_eq_zero cos_pi_div_two, sameParam_half_pi⟩

theorem braidPlane_mem_crossings_iff (t : ℝ) :
    braidPlane 0 t ∈ braidPlane.crossings ↔ cos t = 0 := by
  refine ⟨?_, fun h => by
    rw [braidPlane_crossings, Set.mem_singleton_iff, braidPlane_apply, braidCurve_of_cos_eq_zero h]⟩
  rw [braidPlane_crossings, Set.mem_singleton_iff, braidPlane_apply]
  intro h
  by_contra hc
  have e1 : braidRadius t * sin (2 * t) = 0 := by
    simpa [braidCurve] using congrFun (congrArg WithLp.ofLp h) 1
  have e0 : braidRadius t * cos (2 * t) = -(3 / 2) := by
    simpa [braidCurve] using congrFun (congrArg WithLp.ofLp h) 0
  have hs : sin t = 0 := by
    rcases mul_eq_zero.1 e1 with h' | h'
    · exact absurd h' (by linarith [(braidRadius_mem t).1])
    · rw [sin_two_mul] at h'
      simpa [hc] using h'
  rw [cos_two_mul', hs] at e0
  nlinarith [(braidRadius_mem t).1, sin_sq_add_cos_sq t]

theorem braidPlane_not_mem_crossings {x : ℝ} (hx : cos x = 0) :
    ∀ θ ∈ Set.Ioo 0 π, braidPlane 0 (x + θ) ∉ braidPlane.crossings := by
  intro θ hθ h
  rw [braidPlane_mem_crossings_iff, cos_add, hx, zero_mul, zero_sub, neg_eq_zero] at h
  have h1 := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h2 := sin_sq_add_cos_sq x
  rw [(mul_eq_zero.1 h).resolve_right h1.ne', hx] at h2
  norm_num at h2

/-- The closed braid with one crossing, lifted into the thickened annulus. -/
def braidLink : Knot.AnnularLinkSanity.SpaceLink 1 :=
  Knot.Link.ofContDiff (fun _ t => !₂[braidCurve t 0, braidCurve t 1, 1 / 2 + sin t / 4])
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact contDiff_braidRadius.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))
      · exact (contDiff_braidRadius.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).neg
      · exact contDiff_const.add (contDiff_sin.div_const 4))
    (fun _ t => by
      have h : braidCurve (t + 2 * π) = braidCurve t := braidPlane.periodic' 0 t
      simp only [h, sin_add_two_pi])
    (fun _ t h => by
      refine deriv_braidCurve_ne_zero t ?_
      have hd : HasDerivAt (fun u => (!₂[braidCurve u 0, braidCurve u 1, 1 / 2 + sin u / 4] :
          EuclideanSpace ℝ (Fin 3))) !₂[braidVelocity t 0, braidVelocity t 1, cos t / 4] t := by
        have hb : HasDerivAt braidCurve (braidVelocity t) t :=
          deriv_braidCurve t ▸ ((braidPlane.contDiff' 0).differentiable (by simp) t).hasDerivAt
        rw [Knot.hasDerivAt_euclidean_iff] at hb ⊢
        intro i
        fin_cases i
        · exact hb 0
        · exact hb 1
        · exact ((hasDerivAt_sin t).div_const 4).const_add (1 / 2)
      rw [hd.deriv] at h
      rw [deriv_braidCurve]
      ext i
      fin_cases i
      · simpa using congrFun (congrArg WithLp.ofLp h) 0
      · simpa using congrFun (congrArg WithLp.ofLp h) 1)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      by_contra hne
      have h01 : braidCurve s = braidCurve t := by
        ext a
        fin_cases a
        · simpa using congrFun (congrArg WithLp.ofLp h) 0
        · simpa using congrFun (congrArg WithLp.ofLp h) 1
      obtain ⟨-, -, hst, h1⟩ := braidCurve_double_point h01 hne
      have h2 : sin s / 4 = sin t / 4 := by
        simpa using congrFun (congrArg WithLp.ofLp h) 2
      rcases h1 with h1 | h1 <;> linarith)

theorem isAnnular_braidLink : braidLink.IsAnnular := by
  intro i t
  have h := sin_sq_add_cos_sq (2 * t)
  have hr := braidRadius_mem t
  show (1 < braidCurve t 0 ^ 2 + braidCurve t 1 ^ 2 ∧ braidCurve t 0 ^ 2 + braidCurve t 1 ^ 2 < 4) ∧
    0 < 1 / 2 + sin t / 4 ∧ 1 / 2 + sin t / 4 < 1
  have hsq : braidCurve t 0 ^ 2 + braidCurve t 1 ^ 2 = braidRadius t ^ 2 := by
    rw [(braidCurve_apply t).1, (braidCurve_apply t).2]
    linear_combination braidRadius t ^ 2 * h
  rw [hsq]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith [neg_one_le_sin t], by linarith [sin_le_one t]⟩

theorem braidPlane_isProjectionOf : braidPlane.IsProjectionOf braidLink := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · ext a
    fin_cases a <;> rfl
  · obtain ⟨-, -, hst, h1⟩ :=
      braidCurve_double_point h fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    show sin s = 1 ↔ 1 / 2 + sin t / 4 < 1 / 2 + sin s / 4
    rcases h1 with h1 | h1 <;> rw [hst, h1] <;> norm_num

/-- The closed two-strand braid with one crossing, at which the strand that moves inwards passes
over, has the code `annularBraid`. -/
theorem presents_braid : annularBraid.Presents Example.kinkOrientation braidPlane := by
  have hpi := pi_pos
  have h2pi : cos (2 * π) = 1 := cos_two_pi
  refine ⟨fun _ => braidCurve_ne_zero, fun _ => 0, kinkPar (3 * π / 2) (π / 2),
    fun l => Fin.elim0 l,
    ⟨fun d => ⟨rfl, kinkPar_opp _ _ d⟩,
      fun c => ⟨(braidCurve_of_cos_eq_zero cos_three_half_pi).trans
        (braidCurve_of_cos_eq_zero cos_pi_div_two).symm, sameParam_half_pi⟩,
      fun c => ⟨fun _ => sin_pi_div_two, fun _ => rfl⟩,
      fun c => ?_, ?_, fun d hd => ?_, ?_⟩,
    ⟨fun a => Fin.elim0 a, fun l => Fin.elim0 l⟩,
    0, fun _ => 0, fun m => if m.1 = 0 then π else 0, fun a b hab => ?_, fun m => ?_,
    fun i t ⟨r, hr0, hit⟩ => ?_, fun m => ?_, fun m => ?_⟩
  · refine iff_of_false ?_ ?_
    · revert c; decide
    · show ¬ 0 < planeDet (deriv braidCurve (3 * π / 2)) (deriv braidCurve (π / 2))
      rw [planeDet_braidCurve_double cos_three_half_pi cos_pi_div_two (by
        rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi]), sin_pi_div_two]
      norm_num
  · rw [braidPlane_crossings]
    refine ⟨fun _ _ => braidCurve_of_cos_eq_zero cos_three_half_pi,
      fun (a : Fin 1) _ b _ _ => Subsingleton.elim a b, fun p hp => ⟨(0 : Fin 1), Set.mem_univ _, ?_⟩⟩
    exact (braidCurve_of_cos_eq_zero cos_three_half_pi).trans hp.symm
  · obtain ⟨c, i⟩ := d
    change Fin 1 at c
    fin_cases c
    fin_cases i
    · exact absurd hd (by decide)
    · exact ⟨π, hpi, ⟨rfl, 0, by show 3 * π / 2 - (π / 2 + π) = _; push_cast; ring⟩,
        braidPlane_not_mem_crossings cos_pi_div_two⟩
    · exact ⟨π, hpi, ⟨rfl, -1, by show π / 2 - (3 * π / 2 + π) = _; push_cast; ring⟩,
        braidPlane_not_mem_crossings cos_three_half_pi⟩
    · exact absurd hd (by decide)
  · have : IsEmpty {i : Fin 1 // ∀ t, braidPlane i t ∉ braidPlane.crossings} :=
      ⟨fun ⟨i, hi⟩ => hi (π / 2) (by
        rw [Subsingleton.elim i 0]; exact (braidPlane_mem_crossings_iff _).2 cos_pi_div_two)⟩
    exact (Nat.card_of_isEmpty).symm
  · have hb : b.1 < 2 := b.2
    have hlt := Fin.lt_def.1 hab
    have ha : a.1 = 0 := by omega
    have hb1 : b.1 = 1 := by omega
    simp [ha, hb1, braidPlane_apply, braidCurve, braidRadius, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, h2pi]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rcases eq_or_ne m.1 0 with hm | hm
    · refine ⟨5 / 4, by norm_num, ?_⟩
      simp only [if_pos hm, braidPlane_apply]
      ext a
      fin_cases a <;> simp [AnnularPD.rayPoint, braidCurve, braidRadius, h2pi] <;> norm_num
    · refine ⟨7 / 4, by norm_num, ?_⟩
      simp only [if_neg hm, braidPlane_apply]
      ext a
      fin_cases a <;> simp [AnnularPD.rayPoint, braidCurve, braidRadius] <;> norm_num
  · have e0 := congrFun (congrArg WithLp.ofLp hit) 0
    have e1 := congrFun (congrArg WithLp.ofLp hit) 1
    simp [AnnularPD.rayPoint, braidPlane_apply, braidCurve] at e0 e1
    have hR : 0 < braidRadius t := by linarith [(braidRadius_mem t).1]
    have hs : sin (2 * t) = 0 := e1.resolve_left hR.ne'
    have hc : cos (2 * t) = 1 := by
      rcases sin_eq_zero_iff_cos_eq.1 hs with h' | h'
      · exact h'
      · rw [h'] at e0
        linarith
    obtain ⟨k, hk⟩ := (cos_eq_one_iff (2 * t)).1 hc
    rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · refine ⟨(1 : Fin 2), Subsingleton.elim i 0, l, ?_⟩
      push_cast at hk
      simp
      linarith
    · refine ⟨(0 : Fin 2), Subsingleton.elim i 0, l, ?_⟩
      push_cast at hk
      simp
      linarith
  · show planeDet (deriv braidCurve _) (braidCurve _) ≠ 0
    rw [planeDet_braidCurve]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (by linarith [(braidRadius_mem (if m.1 = 0 then π else 0)).1]))
  · have hθ : ∀ {x : ℝ}, cos x = 0 → ∀ τ ∈ Set.Ioc (0 : ℝ) (π / 2),
        braidPlane 0 (x + τ) ∉ braidPlane.crossings := fun hx τ hτ =>
      braidPlane_not_mem_crossings hx τ ⟨hτ.1, by linarith [hτ.2]⟩
    have hpos : ∀ t, 0 < planeDet (deriv (braidPlane 0) t) (braidPlane 0 t) := fun t => by
      show 0 < planeDet (deriv braidCurve t) (braidCurve t)
      rw [planeDet_braidCurve]
      have := (braidRadius_mem t).1
      positivity
    have hm : m = (0 : Fin 2) ∨ m = (1 : Fin 2) := (by decide : ∀ m : Fin 2, m = 0 ∨ m = 1) m
    rcases hm with rfl | rfl
    · show AnnularPD.IsMeeting annularBraid _ _ _ _ _ 0 π
        (Sum.inl (((0 : Fin 1), (1 : ZMod 4)) : annularBraid.toPD.Dart))
      simp only [AnnularPD.IsMeeting]
      rw [if_pos (hpos π)]
      exact ⟨by trivial, by trivial, π / 2, by positivity, ⟨rfl, 0, by show π - (π / 2 + π / 2) = _; push_cast; ring⟩,
        hθ cos_pi_div_two⟩
    · show AnnularPD.IsMeeting annularBraid _ _ _ _ _ 0 0
        (Sum.inl (((0 : Fin 1), (2 : ZMod 4)) : annularBraid.toPD.Dart))
      simp only [AnnularPD.IsMeeting]
      rw [if_pos (hpos 0)]
      exact ⟨by trivial, by trivial, π / 2, by positivity,
        ⟨rfl, -1, by show 0 - (3 * π / 2 + π / 2) = _; push_cast; ring⟩, hθ cos_three_half_pi⟩

/-- The closed braid in the thickened annulus has the code `annularBraid`: seen from above, the
higher branch passes over. -/
theorem isDiagramOf_braid : annularBraid.IsDiagramOf Example.kinkOrientation braidLink :=
  ⟨braidLink, braidPlane,
    (Knot.AnnularLinkSanity.annularIsotopic_reindex braidLink isAnnular_braidLink 1).1,
    braidPlane_isProjectionOf, presents_braid⟩

/-- Property. Forgetting the puncture leaves a plane diagram: if a code is read off a plane diagram
on the annulus, its plane code is read off it. -/
theorem toPD_presents {k : ℕ} (A : AnnularPD) (o : A.toPD.Orientation) (P : PlaneDiagram k)
    (h : A.Presents o P) : A.toPD.Presents o P := by
  obtain ⟨-, comp, par, loop, hm, -⟩ := h
  exact ⟨comp, par, hm⟩

/-- Property. A diagram of an annular link is a diagram, seen from above, of the link in space, up
to the numbering of the components. -/
theorem toPD_isDiagramOf {k : ℕ} (A : AnnularPD) (o : A.toPD.Orientation)
    (L : Knot.AnnularLinkSanity.SpaceLink k) (h : A.IsDiagramOf o L) :
    ∃ σ : Equiv.Perm (Fin k), A.toPD.IsDiagramOf o (L.reindex σ) := by
  obtain ⟨K, P, ⟨σ, F, hF, hF0, hF1, -⟩, hP, hA⟩ := h
  exact ⟨σ, P, toPD_presents A o P hA, K, ⟨F, hF, hF0, hF1⟩, hP⟩

/-- The codes of the mirror image are refused: whatever the path and the directions, a code on
the annulus with the crossings of the right-handed trefoil is not read off the projection of the
left-handed one. -/
theorem not_presents_mirror (γ : List (trefoilCode false).Side)
    (hγ : (trefoilCode false).IsPuncturePath γ) (o : (trefoilCode false).Orientation) :
    ¬ (AnnularPD.mk (trefoilCode false) γ hγ).Presents o trefoilPlane := by
  intro h
  have h' : (trefoilCode false).Presents o trefoilPlane := toPD_presents _ _ _ h
  have ht : (trefoilCode true).Presents (trefoilCodeOrientation true) trefoilPlane :=
    toPD_presents _ _ _ presents_trefoil
  have h3 := h'.writhe_eq.trans ht.writhe_eq.symm
  rw [writhe_trefoilCode_eq, writhe_trefoilCode_eq] at h3
  norm_num at h3

/-! ### Non-examples: winding, wrong arcs, touching rays -/

open Knot.AnnularLinkSanity in
/-- The core has no diagram that the path can miss: annular isotopy, unlike isotopy in space,
keeps the number of turns around the axis. -/
theorem not_isDiagramOf_core_of_gamma_nil (A : AnnularPD) (hA : A.gamma = [])
    (o : A.toPD.Orientation) : ¬ A.IsDiagramOf o core := by
  rintro ⟨K, P, ⟨σ, F, hF, h0, h1, hA'⟩, hP, hpres⟩
  obtain ⟨α, hα⟩ := exists_ray_of_gamma_nil A o P hpres hA
  have hσ : σ = 1 := Subsingleton.elim _ _
  subst hσ
  set u : ℂ := Complex.exp (α * Complex.I) with hu
  have hK : ∀ t, ∀ r : ℝ, 0 < r → planePoint (K 0 t) ≠ r * u := fun t r hr h => by
    refine hα 0 t r hr ?_
    have e0 := congrArg Complex.re h
    have e1 := congrArg Complex.im h
    simp [planePoint, hu, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at e0 e1
    rw [hP.1 0 t]
    ext a
    fin_cases a <;> simp [vertProj, AnnularPD.rayPoint, e0, e1]
  set c : ℝ → ℝ := fun s => max 0 (min 1 (2 * s - 1)) with hc
  have hcc : Continuous c := by fun_prop
  have hc01 : ∀ s, 0 ≤ c s ∧ c s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hKc : Continuous fun p : ℝ × ℝ => planePoint (K 0 p.2) :=
    continuous_planePoint.comp ((K.contMDiff 0).continuous.comp continuous_snd)
  have hfc : Continuous fun p : ℝ × ℝ => planePoint (F (2 * p.1) 0 p.2) :=
    continuous_planePoint.comp ((hF 0).continuous.comp (by fun_prop : Continuous
      fun p : ℝ × ℝ => ((2 * p.1 : ℝ), p.2)))
  have := Complex.eq_of_annulus_winding 1 0 (3 / 2) (-u)
    (fun p => if p.1 ≤ 1 / 2 then planePoint (F (2 * p.1) 0 p.2)
      else (1 - c p.1 : ℝ) * planePoint (K 0 p.2) - (c p.1 : ℝ) * u)
    (Continuous.if_le hfc (by fun_prop) continuous_fst continuous_const fun p hp => by
      have h : (2 : ℝ) * p.1 = 1 := by rw [hp]; norm_num
      simp [h, h1, hc])
    (fun p => by
      split_ifs
      · exact planePoint_ne_zero (hA' _ _ _)
      · intro h
        have hu0 : u ≠ 0 := Complex.exp_ne_zero _
        have hK0 : planePoint (K 0 p.2) ≠ 0 := planePoint_ne_zero (h1 ▸ hA' 1 0 p.2)
        obtain ⟨hlo, hhi⟩ := hc01 p.1
        rcases hlo.eq_or_lt with h' | h'
        · simp [← h', hK0] at h
        rcases hhi.eq_or_lt with h'' | h''
        · simp [h'', hu0] at h
        refine hK p.2 (c p.1 / (1 - c p.1)) (div_pos h' (by linarith)) ?_
        have hne : ((1 - c p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - c p.1) ≠ 0)
        refine mul_left_cancel₀ hne ?_
        rw [sub_eq_zero.1 h]
        push_cast at hne ⊢
        field_simp)
    (fun s t => by
      split_ifs
      · rw [(F (2 * s)).periodic 0 t]
      · rw [K.periodic 0 t])
    (fun t => by
      simp [h0, Knot.Link.reindex, Knot.Link.sublink, core, circleLink_apply,
        planePoint_circleCurve])
    (fun t => by norm_num [hc])
  norm_num at this

/-- The circle without a meeting is no diagram of the core. -/
theorem not_isDiagramOf_small (o : annularSmall.toPD.Orientation) :
    ¬ annularSmall.IsDiagramOf o Knot.AnnularLinkSanity.core :=
  not_isDiagramOf_core_of_gamma_nil annularSmall rfl o

/-- The closed braid is not read with both meetings on one arc. -/
theorem not_presents_braid_one_arc : ∃ h : kink.IsPuncturePath
      [Sum.inl ((0 : Fin 1), (0 : ZMod 4)), Sum.inl ((0 : Fin 1), (1 : ZMod 4))],
    ∀ o, ¬ (AnnularPD.mk kink _ h).Presents o braidPlane := by
  refine ⟨by decide, fun o => ?_⟩
  rintro ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, -, -, -, -, h⟩
  have hpos : ∀ t, 0 < planeDet (deriv (braidPlane 0) t) (braidPlane 0 t) := fun t => by
    show 0 < planeDet (deriv braidCurve t) (braidCurve t)
    rw [planeDet_braidCurve]
    have := (braidRadius_mem t).1
    positivity
  have h0 : AnnularPD.IsMeeting _ o braidPlane comp par loop (hitComp (0 : Fin 2)) _
    (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) := h (0 : Fin 2)
  have h1 : AnnularPD.IsMeeting _ o braidPlane comp par loop (hitComp (1 : Fin 2)) _
    (Sum.inl ((0 : Fin 1), (1 : ZMod 4))) := h (1 : Fin 2)
  simp only [AnnularPD.IsMeeting, Subsingleton.elim (hitComp _) 0, hpos, if_true] at h0 h1
  have he : o.out ((0 : Fin 1), (1 : ZMod 4)) = !o.out ((0 : Fin 1), (0 : ZMod 4)) :=
    o.out_edge ((0 : Fin 1), (0 : ZMod 4))
  rw [h0.1, h1.1] at he
  exact absurd he (by decide)

/-- The circle of radius `1/4` about `(3/2, 0)`, beside the origin. -/
def offPlane : PlaneDiagram 1 where
  toFun _ t := !₂[(3 / 2 : ℝ), 0] + (1 / 4 : ℝ) • roundCurve t
  contDiff' _ := contDiff_const.add (contDiff_roundCurve.const_smul (1 / 4 : ℝ))
  periodic' _ t := by simp only [periodic_roundCurve t]
  deriv_ne_zero' _ t := by
    rw [show deriv (fun t => !₂[(3 / 2 : ℝ), 0] + (1 / 4 : ℝ) • roundCurve t) t =
      (1 / 4 : ℝ) • (!₂[-sin t, cos t] : EuclideanSpace ℝ (Fin 2)) from
        (((hasDerivAt_roundCurve t).const_smul (1 / 4 : ℝ)).const_add _).deriv]
    exact smul_ne_zero (by norm_num)
      ((hasDerivAt_roundCurve t).deriv ▸ deriv_roundCurve_ne_zero t)
  transversal' i j _ _ h hne :=
    absurd ⟨Subsingleton.elim i j,
      roundCurve_injective (smul_right_injective _ (by norm_num) (add_left_cancel h))⟩ hne
  no_triple' i j _ _ _ _ h _ :=
    Or.inl ⟨Subsingleton.elim i j,
      roundCurve_injective (smul_right_injective _ (by norm_num) (add_left_cancel h))⟩
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j _ _ h hne :=
    absurd ⟨Subsingleton.elim i j,
      roundCurve_injective (smul_right_injective _ (by norm_num) (add_left_cancel h))⟩ hne

/-- A circle beside the origin is not read as a circle around it by a ray that touches it: rays
meet it transversally in pairs. -/
theorem not_presents_offPlane (b : Bool) (o : (annularCore b).toPD.Orientation) :
    ¬ (annularCore b).Presents o offPlane := by
  rintro ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, -, hmem, hall, hdet, -⟩
  obtain ⟨r, hr, hp⟩ := hmem (0 : Fin 1)
  have hd := hdet (0 : Fin 1)
  rw [Subsingleton.elim (hitComp (0 : Fin 1)) 0] at hp hd
  set t := hitPar (0 : Fin 1) with ht
  have e0 : 3 / 2 + 1 / 4 * cos t = r * cos α := by
    simpa [offPlane, roundCurve, AnnularPD.rayPoint] using congrFun (congrArg WithLp.ofLp hp) 0
  have e1 : 1 / 4 * sin t = r * sin α := by
    simpa [offPlane, roundCurve, AnnularPD.rayPoint] using congrFun (congrArg WithLp.ofLp hp) 1
  -- the second point of the line on the circle
  have hq : r ^ 2 = 9 / 4 + 1 / 16 + 3 / 4 * cos t := by
    linear_combination -(3 / 2 + 1 / 4 * cos t + r * cos α) * e0 -
      (1 / 4 * sin t + r * sin α) * e1 + (1 / 16 : ℝ) * sin_sq_add_cos_sq t -
      r ^ 2 * sin_sq_add_cos_sq α
  have hne : 1 / 4 + 3 / 2 * cos t ≠ 0 := by
    intro h0
    refine hd ?_
    rw [show deriv (offPlane 0) t = (1 / 4 : ℝ) • (!₂[-sin t, cos t] : EuclideanSpace ℝ (Fin 2))
      from (((hasDerivAt_roundCurve t).const_smul (1 / 4 : ℝ)).const_add _).deriv]
    show planeDet ((1 / 4 : ℝ) • !₂[-sin t, cos t])
      (!₂[(3 / 2 : ℝ), 0] + (1 / 4 : ℝ) • roundCurve t) = 0
    simp [planeDet, roundCurve]
    linear_combination -(1 / 4 : ℝ) * h0 - (1 / 16 : ℝ) * sin_sq_add_cos_sq t
  set r' : ℝ := (9 / 4 - 1 / 16) / r with hr'
  have hrr : r' * r = 9 / 4 - 1 / 16 := div_mul_cancel₀ _ hr.ne'
  have hca : 3 * cos α = r' + r := by
    refine mul_left_cancel₀ hr.ne' ?_
    linear_combination -3 * e0 - hq - hrr
  obtain ⟨t', hc', hs'⟩ : ∃ t' : ℝ, cos t' = 4 * (r' * cos α - 3 / 2) ∧
      sin t' = 4 * (r' * sin α) := by
    set z : ℂ := ⟨4 * (r' * cos α - 3 / 2), 4 * (r' * sin α)⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      linear_combination (16 * r' ^ 2) * sin_sq_add_cos_sq α - 16 * r' * hca - 16 * hrr
    exact ⟨z.arg, by rw [Complex.cos_arg (by intro h; simp [h] at hn), hn, div_one],
      by rw [Complex.sin_arg, hn, div_one]⟩
  obtain ⟨m, hm⟩ := hall 0 t' ⟨r', by positivity, by
    ext a
    fin_cases a <;> simp [offPlane, roundCurve, AnnularPD.rayPoint, hc', hs'] <;> ring⟩
  obtain ⟨-, k, hk⟩ := hm
  rw [show m = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ m 0, ← ht] at hk
  rw [show t' = t + k * (2 * π) by linarith, cos_add_int_mul_two_pi] at hc'
  rw [show t' = t + k * (2 * π) by linarith, sin_add_int_mul_two_pi] at hs'
  have h2 : r' = r := by
    have h3 : (r' - r) * cos α = 0 := by linear_combination e0 - (1 / 4 : ℝ) * hc'
    have h4 : (r' - r) * sin α = 0 := by linear_combination e1 - (1 / 4 : ℝ) * hs'
    have h5 : (r' - r) ^ 2 = 0 := by
      linear_combination (r' - r) * cos α * h3 + (r' - r) * sin α * h4 -
        (r' - r) ^ 2 * sin_sq_add_cos_sq α
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  rw [h2] at hrr
  exact hne (by linear_combination 2 * (hrr - hq))

/-! ### The order of the meetings, and a knot without a shadow -/

open FurtherTheory.AnnularDiagrams in
/-- The loop code is placed on the two concentric circles. -/
theorem isMarking_oppositeCircles :
    (unlink 2).IsMarking (unlinkOrientation 2 fun _ => false) oppositeCircles (fun d => d.1.elim0)
      fun d => d.1.elim0 := by
  refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
    fun d => d.1.elim0, ?_⟩
  · rw [oppositeCircles_crossings]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
  · show 2 = Nat.card {i : Fin 2 // ∀ t, oppositeCircles i t ∉ oppositeCircles.crossings}
    rw [oppositeCircles_crossings]
    simp

open FurtherTheory.AnnularDiagrams in
/-- Two concentric circles, the inner one counterclockwise and the outer one clockwise: the path
from the puncture reaches the inner one from its left and then the outer one from its right. -/
theorem presents_oppositeCircles :
    ∃ h, (AnnularPD.mk (unlink 2) [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), false)]
      h).Presents (unlinkOrientation 2 fun _ => false) oppositeCircles := by
  refine ⟨by decide, oppositeCircles_ne_zero, fun d => d.1.elim0, fun d => d.1.elim0, id,
    isMarking_oppositeCircles, ⟨Function.injective_id,
      fun l t => by rw [oppositeCircles_crossings]; exact Set.notMem_empty _⟩,
    0, id, fun _ => 0, fun a b hab => ?_, fun (m : Fin 2) => ⟨(m : ℝ) + 1, by positivity, ?_⟩,
    fun i t ⟨r, hr, hit⟩ => ⟨i, sameParam_of_oppositeCircles_axis ?_ ?_⟩, fun (m : Fin 2) => ?_,
    fun (m : Fin 2) => ?_⟩
  · change Fin 2 at a b
    show ‖oppositeCircles a 0‖ < ‖oppositeCircles b 0‖
    rw [oppositeCircles_apply, oppositeCircles_apply, norm_oppositeCurve, norm_oppositeCurve]
    have : (a.1 : ℝ) < b.1 := by exact_mod_cast Fin.lt_def.1 hab
    linarith
  · obtain ⟨h0, h1⟩ := oppositeCircles_zero m
    ext a
    fin_cases a
    · simpa [AnnularPD.rayPoint] using h0
    · simpa [AnnularPD.rayPoint] using h1
  · simpa [hit, AnnularPD.rayPoint] using hr
  · simp [hit, AnnularPD.rayPoint]
  · show planeDet (deriv (oppositeCurve m) 0) (oppositeCurve m 0) ≠ 0
    rw [planeDet_oppositeCurve]
    fin_cases m <;> norm_num [turn]
  · have h : planeDet (deriv (oppositeCircles m) 0) (oppositeCircles m 0) =
        -turn m * ((m : ℝ) + 1) ^ 2 := planeDet_oppositeCurve m 0
    have hm : m = (0 : Fin 2) ∨ m = (1 : Fin 2) := (by decide : ∀ m : Fin 2, m = 0 ∨ m = 1) m
    rcases hm with rfl | rfl
    · refine ⟨rfl, ?_⟩
      show true = false ↔ 0 < planeDet (deriv (oppositeCircles 0) 0) (oppositeCircles 0 0)
      rw [h]
      norm_num [turn]
    · refine ⟨rfl, ?_⟩
      show false = false ↔ 0 < planeDet (deriv (oppositeCircles 1) 0) (oppositeCircles 1 0)
      rw [h]
      norm_num [turn]

open FurtherTheory.AnnularDiagrams in
/-- The meetings are listed from the puncture outwards: the same circles do not have the code in
which the circle that is reached from its right comes first. -/
theorem not_presents_oppositeCircles_inwards :
    ∃ h : (unlink 2).IsPuncturePath [Sum.inr ((0 : Fin 2), false), Sum.inr ((1 : Fin 2), true)],
      ∀ o, ¬ (AnnularPD.mk (unlink 2) _ h).Presents o oppositeCircles := by
  refine ⟨by decide, fun o => ?_⟩
  rintro ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, hmono, -, -, -, h⟩
  have h01 : ‖oppositeCircles (hitComp (0 : Fin 2)) (hitPar (0 : Fin 2))‖ <
      ‖oppositeCircles (hitComp (1 : Fin 2)) (hitPar (1 : Fin 2))‖ :=
    hmono (show (0 : Fin 2) < 1 by decide)
  rw [oppositeCircles_apply, oppositeCircles_apply, norm_oppositeCurve, norm_oppositeCurve] at h01
  have h0 : hitComp (0 : Fin 2) = 0 := by
    by_contra hne
    have h1 : hitComp (0 : Fin 2) = 1 := (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ hne
    rw [h1] at h01
    have h2 : ((hitComp (1 : Fin 2)).1 : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.1 (hitComp (1 : Fin 2)).2
    norm_num at h01
    linarith
  obtain ⟨-, h3⟩ := h (0 : Fin 2)
  have h4 : 0 < planeDet (deriv (oppositeCurve (hitComp (0 : Fin 2))) (hitPar (0 : Fin 2)))
      (oppositeCurve (hitComp (0 : Fin 2)) (hitPar (0 : Fin 2))) := h3.1 rfl
  rw [planeDet_oppositeCurve, h0] at h4
  norm_num [turn] at h4

open FurtherTheory.AnnularDiagrams in
/-- A diagram stands for an isotopy class: a core circle with a vertical tangent has a diagram,
although its own vertical projection is no plane diagram. -/
theorem isDiagramOf_steepLink :
    (∃ (A : AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o (steepLink 1)) ∧
      ∀ P : PlaneDiagram 1, ¬ P.IsProjectionOf (steepLink 1) := by
  refine ⟨⟨annularCore true, coreOrientation true,
    isDiagramOf_of_annularIsotopic _ _ _ _ annularIsotopic_steepLink ?_⟩,
    not_isProjectionOf_steepLink⟩
  have h : steepLink 0 = Knot.AnnularLinkSanity.core := Knot.Link.ext fun i t => by
    simp [steepLink_apply, steepCurve, Knot.AnnularLinkSanity.core,
      Knot.AnnularLinkSanity.circleLink_apply, Knot.AnnularLinkSanity.circleCurve]
  exact h ▸ isDiagramOf_core

end

end AnnularPresentsSanity

end Diagram

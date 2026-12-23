/-
Tests for the code of a plane diagram and for diagrams of links.
-/
import Canon.Diagram.Presents
import Canon.Diagram.CrossingMeasure
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.CrossingNumber
import Canon.Knot.Standard
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.LoopReversal
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PlaneTwoLoops
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TwistKnotPlats
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.Reidemeister.Assembly
import Canon.LinkPoly.Jones.Sanity

namespace Diagram

namespace PD

namespace PresentsSanity

open scoped Manifold ContDiff

open Example LaurentPolynomial

/-! ### The code of a plane diagram: examples -/

/-- The code without crossings and with one loop is the code of the round circle, whatever
direction bit the loop carries. -/
theorem presents_unlink_one_roundPlane (o : (unlink 1).Orientation) :
    (unlink 1).Presents o roundPlane := by
  refine ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun c => c.elim0,
    fun c => c.elim0, fun c => c.elim0, ?_, fun d => d.1.elim0, ?_⟩
  · rw [roundPlane_crossings]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
  · show 1 = Nat.card {i : Fin 1 // ∀ t, roundPlane i t ∉ roundPlane.crossings}
    rw [roundPlane_crossings]
    simp

/-- The crossingless code with `n` loops is the code of the round circle only for `n = 1`: the
loops count the components without crossings. -/
theorem presents_unlink_roundPlane_iff (n : ℕ) (o : (unlink n).Orientation) :
    (unlink n).Presents o roundPlane ↔ n = 1 := by
  constructor
  · intro h
    have h1 : n = Nat.card {i : Fin 1 // ∀ t, roundPlane i t ∉ roundPlane.crossings} := h.loops_eq
    rw [roundPlane_crossings] at h1
    simpa using h1
  · rintro rfl
    exact presents_unlink_one_roundPlane o

/-- The code of the positive kink is the code of the figure-eight diagram whose branch through
the parameter `0` passes over: the darts `0`, `2` sit at the parameter `π` and the darts `1`, `3`
at the parameter `0`. -/
theorem presents_kinkCode_true : (kinkCode true).Presents (kinkCodeOrientation true) kinkPlane :=
  ⟨fun _ => 0, kinkPar Real.pi 0, fun d => ⟨rfl, kinkPar_opp Real.pi 0 d⟩,
    fun _ => ⟨(kinkPlane_zero_eq_pi 0 0).symm, not_sameParam_pi_zero 0 0⟩,
    fun _ => ⟨fun _ => kinkPlane_isOver_zero 0, fun _ => rfl⟩,
    fun _ => ⟨fun h => absurd h (show ¬ (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) =
        decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 2)) by decide), fun h => absurd h (by
      show ¬ 0 < planeDet (deriv (kinkPlane 0) Real.pi) (deriv (kinkPlane 0) 0)
      rw [planeDet_deriv_kinkPlane_pi_zero]
      norm_num)⟩,
    bijOn_kinkPlane 0 Real.sin_pi,
    fun d hd => kinkPlane_arcs Real.sin_pi Real.sin_zero sameParam_pi_zero_add_pi
      sameParam_zero_pi_add_pi d hd,
    card_kinkPlane_free.symm⟩

/-- The code of the negative kink is not the code of that figure-eight diagram, for any
orientation: the crossing of the diagram is positive. -/
theorem not_presents_kinkCode_false (o : (kinkCode false).Orientation) :
    ¬ (kinkCode false).Presents o kinkPlane := by
  intro h
  have h1 := h.writhe_eq
  rw [kinkPlane_writhe] at h1
  have h2 : o.out ((0 : Fin 1), (1 : ZMod 4)) = !o.out ((0 : Fin 1), (0 : ZMod 4)) :=
    o.out_edge ((0 : Fin 1), (0 : ZMod 4))
  have h3 : (kinkCode false).writhe o = -1 := by
    refine (Fin.sum_univ_one fun c : Fin 1 => (kinkCode false).sign o c).trans ?_
    show (if (o.out ((0 : Fin 1), (0 : ZMod 4)) == o.out ((0 : Fin 1), (1 : ZMod 4))) != false
      then (1 : ℤ) else -1) = -1
    rw [h2]
    cases o.out ((0 : Fin 1), (0 : ZMod 4)) <;> rfl
  rw [h3] at h1
  norm_num at h1

/-- The code of the negative kink is the code of the mirror image of the figure-eight diagram. -/
theorem presents_kinkCode_false_mirror :
    (kinkCode false).Presents (kinkCodeOrientation false) kinkPlane.mirror :=
  presents_kinkCode_true.mirror

/-- The codes with one crossing used here are the standard codes of the two kinks. -/
theorem kinkCode_eq : kinkCode true = kink ∧ kinkCode false = kinkNeg :=
  ⟨rfl, rfl⟩

/-- The standard code of the left-handed trefoil, directed so that the curve runs out of every
crossing along the darts `2` and `3`, is the code of the plane diagram of the trefoil, the
projection of `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`: the dart `d` sits at the
parameter `π / 6 + trefoilSlot d * (π / 3)`. -/
theorem presents_trefoilCode_true :
    (trefoilCode true).Presents (trefoilCodeOrientation true) trefoilPlane :=
  ⟨fun _ => 0, fun d => trefoilParam (trefoilSlot d),
    fun d => ⟨rfl, congrArg trefoilParam (trefoilSlot_opp d)⟩,
    fun c => trefoilPlane_trefoilParam_eq 0 0 (trefoilSlot_zero_one c).1,
    fun c => ⟨fun _ => z_trefoilParam_of_even (trefoilSlot_zero_one c).2, fun _ => rfl⟩,
    fun c => ⟨fun _ => lt_of_lt_of_eq (by norm_num)
      (planeDet_deriv_trefoilPlane 0 0 (trefoilSlot_zero_one c).2 (trefoilSlot_zero_one c).1).symm,
      fun _ => rfl⟩,
    bijOn_trefoilPlane 0,
    fun d hd => ⟨Real.pi / 3, by positivity, sameParam_trefoilParam (trefoilSlot_edge d hd),
      trefoilPlane_not_mem_crossings 0 _⟩,
    card_trefoilPlane_free.symm⟩

/-- The code placed on the plane diagram of the trefoil is the standard code of the left-handed
trefoil, and the plane diagram has three crossings and writhe `-3`, as the code has. -/
theorem trefoilCode_true_eq :
    trefoilCode true = trefoilLeft ∧ trefoilPlane.crossingNumber = 3 ∧ trefoilPlane.writhe = -3 :=
  ⟨rfl, presents_trefoilCode_true.numCrossings_eq.symm,
    presents_trefoilCode_true.writhe_eq.symm.trans writhe_trefoilCode.1⟩

/-- The code of the right-handed trefoil is not the code of that plane diagram of the trefoil, for
any orientation: its writhe is `3` in both directions, and the writhe of the plane diagram is
`-3`. -/
theorem not_presents_trefoilCode_false (o : (trefoilCode false).Orientation) :
    ¬ (trefoilCode false).Presents o trefoilPlane := by
  intro h
  have h1 := h.writhe_eq
  rw [trefoilCode_true_eq.2.2, writhe_trefoilCode_eq] at h1
  norm_num at h1

/-- A code with three crossings is not the code of the round circle. -/
theorem not_presents_trefoilLeft_roundPlane (o : trefoilLeft.Orientation) :
    ¬ trefoilLeft.Presents o roundPlane := by
  intro h
  have h1 := h.numCrossings_eq
  rw [PlaneDiagram.crossingNumber, roundPlane_crossings, Set.ncard_empty] at h1
  exact absurd h1 (by decide)

/-- No code without crossings is the code of the figure-eight diagram, however many loops it has:
the crossing of the diagram has to be recorded in its code. -/
theorem not_presents_kinkPlane_of_numCrossings_eq_zero (P : PD) (o : P.Orientation)
    (h0 : P.numCrossings = 0) : ¬ P.Presents o kinkPlane := by
  intro h
  have h1 := h.numCrossings_eq
  rw [h0, kinkPlane_crossingNumber] at h1
  exact absurd h1 Nat.zero_ne_one

/-! ### The same examples on explicit curves -/

/-- The round circle `t ↦ (cos t, sin t)` is a plane diagram without crossings, and the code
without crossings and with `n` loops is its code exactly when `n = 1`. -/
theorem presents_unlink_circle :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      ∀ (n : ℕ) (o : (unlink n).Orientation), (unlink n).Presents o D ↔ n = 1 :=
  ⟨roundPlane, fun _ => rfl, presents_unlink_roundPlane_iff⟩

/-- The figure-eight curve `t ↦ (sin t, sin t cos t)` crosses itself once, at the parameters `0`
and `π`.  With the branch through the parameter `0` passing over, it is a plane diagram whose
code is the code of the positive kink, directed out of the crossing along the darts `1` and `2`;
the code of the negative kink is not its code for any direction, and is the code of its mirror
image.  The two codes have one crossing and the arcs `0 – 1` and `2 – 3`; the strand through the
darts `1`, `3` passes over in the first and under in the second. -/
theorem presents_kink_figureEight :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.sin t, Real.sin t * Real.cos t]) ∧
      D.IsOver 0 0 ∧ kink.Presents kinkOrientation D ∧
      (∀ o : kinkNeg.Orientation, ¬ kinkNeg.Presents o D) ∧
      kinkNeg.Presents kinkNegOrientation D.mirror ∧
      kink.edge ((0 : Fin 1), 0) = ((0 : Fin 1), 1) ∧
      kink.edge ((0 : Fin 1), 2) = ((0 : Fin 1), 3) ∧
      kink.isOver ((0 : Fin 1), 1) = true ∧ kinkNeg.isOver ((0 : Fin 1), 1) = false ∧
      kinkNeg.edge = kink.edge :=
  ⟨kinkPlane, fun _ => rfl, kinkPlane_isOver_zero 0, presents_kinkCode_true,
    not_presents_kinkCode_false, presents_kinkCode_false_mirror, rfl, rfl, rfl, rfl, rfl⟩

/-- The curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t)`, the projection of the trefoil
knot on a torus of revolution, with the branches at height `sin 3t = 1` passing over, is a plane
diagram with three crossings and writhe `-3`.  Its code is the standard code of the left-handed
trefoil, directed out of every crossing along the darts `2` and `3`; the code of the right-handed
trefoil is not its code, for any direction.  Both codes have the crossings `0`, `1`, `2` and an arc
from the dart `0` of `c` to the dart `3` of `c + 1` and from the dart `1` of `c` to the dart `2` of
`c + 1`; the strands through the darts `1`, `3` pass over in the first and under in the second. -/
theorem presents_trefoilLeft_curve :
    ∃ D : PlaneDiagram 1,
      (∀ t, D 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t)]) ∧
      (∀ t, D.IsOver 0 t ↔ Real.sin (3 * t) = 1) ∧
      trefoilLeft.Presents trefoilLeftOrientation D ∧
      (∀ o : trefoilRight.Orientation, ¬ trefoilRight.Presents o D) ∧
      D.crossingNumber = 3 ∧ D.writhe = -3 ∧
      (∀ c : Fin 3, trefoilLeft.edge (c, 0) = (c + 1, 3) ∧ trefoilLeft.edge (c, 1) = (c + 1, 2) ∧
        trefoilLeft.isOver (c, 1) = true ∧ trefoilRight.isOver (c, 1) = false) ∧
      trefoilRight.edge = trefoilLeft.edge :=
  ⟨trefoilPlane, fun _ => rfl, fun _ => Iff.rfl, presents_trefoilCode_true,
    not_presents_trefoilCode_false, trefoilCode_true_eq.2.1, trefoilCode_true_eq.2.2,
    fun c => by fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

set_option maxRecDepth 100000 in
/-- **The direction of a code is the direction of the curve.**  The curve
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t)`, the vertical projection of the figure-eight
knot with the higher branch, of larger `sin 4t`, passing over, is a plane diagram whose code is
the standard code of the figure-eight knot, directed out of the crossings `0`, `1` along the darts
`1`, `2` and out of the crossings `2`, `3` along the darts `2`, `3`.  No relabelling of this code
reverses these directions, so they are forced by the parametrization of the curve: the code is
the code of the curve with these direction bits only, and the code of the curve run through
backwards with the opposite bits only. -/
theorem presents_figureEight_curve :
    ∃ D : PlaneDiagram 1,
      (∀ t, D 0 t = !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t)]) ∧
      (∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t →
        (D.IsOver 0 s ↔ Real.sin (4 * t) < Real.sin (4 * s))) ∧
      D.IsProjectionOf Knot.figureEight ∧
      figureEight.Presents figureEightOrientation D ∧
      (∀ d, figureEightOrientation.out d =
        if d.1.val < 2 then decide (d.2 = 1 ∨ d.2 = 2) else decide (d.2 = 2 ∨ d.2 = 3)) ∧
      (∀ o : figureEight.Orientation, figureEight.Presents o D →
        o.out = figureEightOrientation.out) ∧
      (∀ o : figureEight.Orientation, figureEight.Presents o D.reverse →
        ∀ d, o.out d = !figureEightOrientation.out d) ∧
      ¬ figureEight.Presents figureEightOrientation D.reverse := by
  obtain ⟨D, hD, hP⟩ := Knot.exists_presents_figureEightCurve_of_slots Knot.figureEight
    (fun _ => rfl) (P := figureEight) (o := figureEightOrientation)
    (slot := fun d => if d.2 = 0 ∨ d.2 = 2 then ![1, 5, 3, 7] (Fin.cast (by decide) d.1)
      else ![6, 2, 0, 4] (Fin.cast (by decide) d.1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  -- a relabelling of the code that keeps the arcs and the overcrossing strands keeps the directions
  have haut : ∀ (e : figureEight.Crossing ≃ figureEight.Crossing)
      (r : figureEight.Crossing → ZMod 4),
      (∀ c i, figureEight.edge (e c, i + r c) =
        (e (figureEight.edge (c, i)).1,
          (figureEight.edge (c, i)).2 + r (figureEight.edge (c, i)).1)) →
      (∀ c i, figureEight.isOver (e c, i + r c) = figureEight.isOver (c, i)) →
      ∀ c i, figureEightOrientation.out (e c, i + r c) =
        figureEightOrientation.out (c, i) := by
    decide
  have huniq : ∀ o : figureEight.Orientation, figureEight.Presents o D →
      o.out = figureEightOrientation.out := by
    intro o ho
    obtain ⟨-, e, r, h1, h2, h3⟩ := hP.exists_relabelling ho
    funext d
    have h4 := h3 (e.symm d.1) (d.2 - r (e.symm d.1))
    have h5 := haut e r h1 h2 (e.symm d.1) (d.2 - r (e.symm d.1))
    simp only [Equiv.apply_symm_apply, sub_add_cancel] at h4 h5
    rw [h4, ← h5]
  have hrev : ∀ o : figureEight.Orientation, figureEight.Presents o D.reverse →
      ∀ d, o.out d = !figureEightOrientation.out d := by
    intro o ho d
    obtain ⟨o', ho'⟩ := o.exists_reverse
    have hp' := ho.reverse ho'
    rw [D.reverse_reverse] at hp'
    rw [← huniq o' hp', ho', Bool.not_not]
  refine ⟨D, fun t => ?_, fun s t h hne => ?_, hD, hP, by decide, huniq, hrev, fun h => ?_⟩
  · rw [hD.1]
    rfl
  · rw [hD.2 0 0 s t h hne]
    rfl
  · have h0 := hrev _ h ((0 : Fin 4), 0)
    revert h0
    decide

/-- **A link diagram with two components.**  The round circles
`s ↦ (3/2 - cos s - sin s, 3/2 + cos s - sin s)` and
`t ↦ (5/2 - cos t - sin t, 5/2 + cos t - sin t)` meet at two points; with the second circle
passing over at the first of them, where its parameter is `π/6`, and the first circle at the
other, where its parameter is `7π/6`, they form a plane diagram of the Hopf link with two
crossings and writhe `-2`.  Its code is the standard code of the Hopf link with the directions for
which both crossings are negative, and not with the directions for which both are positive, which
differ from the first on one of the two components. -/
theorem presents_hopf_circles :
    ∃ D : PlaneDiagram 2,
      (∀ s, D 0 s = !₂[3 / 2 - Real.cos s - Real.sin s, 3 / 2 + Real.cos s - Real.sin s]) ∧
      (∀ t, D 1 t = !₂[5 / 2 - Real.cos t - Real.sin t, 5 / 2 + Real.cos t - Real.sin t]) ∧
      D.IsOver 1 (Real.pi / 6) ∧ D.IsOver 0 (Real.pi / 6 + Real.pi) ∧
      D.IsDiagramOf Knot.hopfLink ∧
      hopf.Presents hopfOrientationNeg D ∧ ¬ hopf.Presents hopfOrientation D ∧
      D.crossingNumber = 2 ∧ D.writhe = -2 := by
  have hP : hopf.Presents hopfOrientationNeg hopfFlatPlane := presents_hopfCode_hopfFlatPlane
  have hw : hopfFlatPlane.writhe = -2 := by
    rw [← hP.writhe_eq]
    exact LinkPoly.JonesSanity.jones_hopfNegative.1
  refine ⟨hopfFlatPlane, fun s => ?_, fun t => ?_, ?_, ?_,
    ⟨_, Grid.Diagram.isotopic_hopfLink_hopfFlat, hopfFlatPlane_isProjectionOf⟩, hP, fun h => ?_,
    hP.numCrossings_eq.symm, hw⟩
  · rw [hopfFlatPlane_apply]
    simp [Witness.planeCurve, HopfProjection.centre]
  · rw [hopfFlatPlane_apply]
    simp [Witness.planeCurve, HopfProjection.centre]
  · exact (isMarking_hopfCode_hopfFlatPlane.2.2.1 (0 : Fin 2)).1 rfl
  · exact (isMarking_hopfCode_hopfFlatPlane.2.2.1 (1 : Fin 2)).1 rfl
  · have h2 := h.writhe_eq
    rw [hw, LinkPoly.JonesSanity.jones_hopfPositive.1] at h2
    exact absurd h2 (by decide)

/-! ### The code of a plane diagram: properties -/

/-- The code of a plane diagram has as many crossings as the diagram. -/
theorem numCrossings_eq_crossingNumber {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) : P.numCrossings = D.crossingNumber :=
  h.numCrossings_eq

/-- The writhe of the oriented code of a plane diagram is the writhe of the diagram: the
conventions for the cyclic order of the darts, for the overcrossing and for the directions agree
with the sign of a crossing in the plane. -/
theorem writhe_eq_writhe {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) : P.writhe o = D.writhe :=
  h.writhe_eq

/-- The mirror code, with the same directions, is the code of the mirror diagram. -/
theorem presents_mirror {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) :
    ∃ o' : P.mirror.Orientation, o'.out = o.out ∧ P.mirror.Presents o' D.mirror :=
  ⟨⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩, rfl, h.mirror⟩

/-- The loops of the code of a plane diagram are as many as the components of the diagram that
pass through no crossing, hence at most as many as its components. -/
theorem loops_eq_card {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) :
    P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} ∧ P.loops ≤ k :=
  ⟨h.loops_eq, h.loops_le⟩

/-- Every plane diagram has a code. -/
theorem exists_presents_planeDiagram {k : ℕ} (D : PlaneDiagram k) :
    ∃ (P : PD) (o : P.Orientation), P.Presents o D :=
  exists_presents D

/-- The plane diagram determines its code up to relabelling: two oriented codes of one plane
diagram have the same number of loops and differ by a bijection of the crossings and a rotation of
the four darts at each crossing that carries arcs to arcs, overcrossing strands to overcrossing
strands and the directions of the darts to the directions of the darts.  In particular the two
codes are related by `Diagram.PD.Iso`. -/
theorem iso_of_presents {k : ℕ} (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    (D : PlaneDiagram k) (h : P.Presents o D) (h' : P'.Presents o' D) :
    P.Iso P' ∧ ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4),
      (∀ c i, P'.edge (e c, i + r c) =
        (e (P.edge (c, i)).1, (P.edge (c, i)).2 + r (P.edge (c, i)).1)) ∧
      (∀ c i, P'.isOver (e c, i + r c) = P.isOver (c, i)) ∧
      ∀ c i, o'.out (e c, i + r c) = o.out (c, i) :=
  ⟨h.iso h', (h.exists_relabelling h').2⟩

/-- The code of a plane diagram with `k` components has `k` components. -/
theorem numComponents_eq_of_presents {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) : P.numComponentsB = k :=
  h.numComponents_eq

/-- The code of the Hopf link, which has two components, is not the code of a plane diagram with
one component. -/
theorem not_presents_hopf (o : hopf.Orientation) (D : PlaneDiagram 1) : ¬ hopf.Presents o D := by
  intro h
  exact absurd h.numComponents_eq (by decide)

/-- The code of a plane diagram is the code of the diagram with its components numbered
differently: a code does not number its components. -/
theorem presents_reindex {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) (σ : Equiv.Perm (Fin k)) : P.Presents o (D.reindex σ) :=
  h.reindex σ

/-- The code of a plane diagram, with the direction of every dart reversed, is the code of the
diagram run through backwards. -/
theorem presents_reverse {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) :
    ∃ o' : P.Orientation, (∀ d, o'.out d = !o.out d) ∧ P.Presents o' D.reverse := by
  obtain ⟨o', ho'⟩ := o.exists_reverse
  exact ⟨o', ho', h.reverse ho'⟩

/-- The direction of a component without crossings carries no information, which is why the
direction bits `o.loopDir` of the loops of a code are not compared with the plane diagram: if
`(P, o)` is the code of a plane diagram `D` of the link `L`, then `L` with any of the components
of `D` that pass through no crossing reversed is isotopic to `L`, and `(P, o)` is a diagram of it
as well. -/
theorem isDiagramOf_reorient_of_presents {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.Presents o D) (hD : D.IsDiagramOf L) (ε : Fin k → Bool)
    (hε : ∀ i, ε i = true → ∀ t, D i t ∉ D.crossings) :
    (L.reorient ε).IsotopicB L ∧ P.IsDiagramOf o (L.reorient ε) :=
  ⟨hD.reorient_isotopic_of_loops ε hε,
    D, h, hD.of_isotopic (hD.reorient_isotopic_of_loops ε hε).symm⟩

/-! ### The direction of a code -/

/-- The directions of the darts of a code are the direction in which the curve is run through.
The curve `t ↦ (cos t + cos 3t / 2, sin t + sin 3t / 2)` is a circle with two inner loops: it
passes through the point `(0, √3/2)` at the parameters `π/3` and `2π/3` and through `(0, -√3/2)`
at `4π/3` and `5π/3`, the second passage over the first.  Unlike the round circle, the
figure-eight and the trefoil it has no symmetry that reverses its direction.  Its code has a loop
from the dart `0` to the dart `1` at each crossing and an arc from the dart `3` of each crossing
to the dart `2` of the other; directed out of each crossing along the darts `0` and `3`, as the
curve runs, it is the code of the diagram.  With the direction of every dart reversed it is not
the code of the diagram but the code of the diagram run through backwards, and of that diagram
the first directed code is not the code. -/
theorem presents_twoLoop_curve :
    ∃ D : PlaneDiagram 1,
      (∀ t, D 0 t = !₂[Real.cos t + Real.cos (3 * t) / 2, Real.sin t + Real.sin (3 * t) / 2]) ∧
      (∀ t, D.IsOver 0 t ↔ Real.cos (2 * t) = -1 / 2 ∧ Real.sin (2 * t) < 0) ∧
      twoLoopCode.Presents twoLoopCodeOrientation D ∧
      (∀ o : twoLoopCode.Orientation, (∀ d, o.out d = !twoLoopCodeOrientation.out d) →
        ¬ twoLoopCode.Presents o D ∧ twoLoopCode.Presents o D.reverse) ∧
      ¬ twoLoopCode.Presents twoLoopCodeOrientation D.reverse ∧
      (∀ c : Fin 2, twoLoopCode.edge (c, 0) = (c, 1) ∧ twoLoopCode.edge (c, 3) = (c + 1, 2) ∧
        twoLoopCode.isOver (c, 1) = true) ∧
      ∀ d, twoLoopCodeOrientation.out d = true ↔ d.2 = 0 ∨ d.2 = 3 :=
  ⟨twoLoopPlane, fun _ => rfl, fun _ => Iff.rfl, presents_twoLoopCode,
    fun o ho => ⟨not_presents_twoLoopCode_reverse o ho, presents_twoLoopCode_reverse o ho⟩,
    not_presents_twoLoopCode_planeReverse,
    fun c => by fin_cases c <;> exact ⟨rfl, rfl, rfl⟩, fun _ => decide_eq_true_iff⟩

/-- Every closed braid diagram is an example.  A closed braid turns counterclockwise about the
axis, and the closure diagram of its word, with every strand directed down the braid, is the code
of the vertical projection of the closed braid. -/
theorem presents_closureDiagram {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraid w L) (D : PlaneDiagram m) (hD : D.IsProjectionOf L) :
    (∀ c t, 0 < L c t 0 * deriv (L c) t 1 - L c t 1 * deriv (L c) t 0) ∧
      (Braid.closureDiagram w).Presents (Braid.closureOrientation w) D := by
  refine ⟨h.angular_velocity_pos, ?_⟩
  obtain ⟨f, hf⟩ := h
  exact ⟨hf.dartComp, hf.dartParam, hf.isMarking hD⟩

/-- Every braid word has a closed braid, and the projection of the closed braid is a plane diagram
whose code is the closure diagram of the word, directed down the braid. -/
theorem exists_presents_closureDiagram {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (D : PlaneDiagram m), Braid.IsClosedBraid w L ∧ D.IsProjectionOf L ∧
        (Braid.closureDiagram w).Presents (Braid.closureOrientation w) D := by
  obtain ⟨L, f, hf⟩ := Braid.ClosedBraid.exists_isClosedBraid w
  exact ⟨_, L, hf.planeDiagram, ⟨f, hf⟩, hf.isProjectionOf_planeDiagram,
    (presents_closureDiagram ⟨f, hf⟩ _ hf.isProjectionOf_planeDiagram).2⟩

/-- The direction bits of a code are tied to the direction of the curve.  The closure diagram of
the word `σ₁ σ₂⁻¹` on three strands has no relabelling besides the identity, so it is the code of
the projection of a closed braid of this word for one orientation only: the one in which the
curve, which runs down the braid, leaves every crossing along the darts `0` and `3` below it. -/
theorem presents_closureDiagram_iff_out {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraid ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool)) L)
    (D : PlaneDiagram m) (hD : D.IsProjectionOf L)
    (o : (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Orientation) :
    (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Presents o D ↔
      ∀ d, o.out d = true ↔ d.2 = 0 ∨ d.2 = 3 := by
  have hauto : ∀ (e : (Braid.closureDiagram
        ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Crossing ≃
        (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Crossing)
      (r : (Braid.closureDiagram
        ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Crossing → ZMod 4),
      (∀ c i, (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).edge
          (e c, i + r c) =
        (e ((Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).edge
            (c, i)).1,
          ((Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).edge
            (c, i)).2 +
            r ((Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).edge
              (c, i)).1)) →
      (∀ c i, (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).isOver
          (e c, i + r c) =
        (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).isOver
          (c, i)) →
      ∀ c, e c = c ∧ r c = 0 := by
    decide
  have h0 := (presents_closureDiagram h D hD).2
  constructor
  · intro ho d
    obtain ⟨e, r, he, hov, hout⟩ := (h0.exists_relabelling ho).2
    obtain ⟨h1, h2⟩ := hauto e r he hov d.1
    have h3 := hout d.1 d.2
    rw [h1, h2, add_zero] at h3
    rw [show d = (d.1, d.2) from rfl, h3]
    exact decide_eq_true_iff
  · intro ho
    obtain ⟨comp, par, hm⟩ := h0
    refine ⟨comp, par, ?_⟩
    have hout : o.out = (Braid.closureOrientation
        ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).out :=
      funext fun d => Bool.eq_iff_iff.2 ((ho d).trans decide_eq_true_iff.symm)
    unfold IsMarking at hm ⊢
    rw [hout]
    exact hm

/-- With the direction of every dart reversed, the closure diagram of `σ₁ σ₂⁻¹` is not the code of
the projection of the closed braid; it is the code of that projection run through backwards. -/
theorem not_presents_closureDiagram_reversed {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraid ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool)) L)
    (D : PlaneDiagram m) (hD : D.IsProjectionOf L)
    (o : (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Orientation)
    (ho : ∀ d, o.out d = !(Braid.closureOrientation
      ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).out d) :
    ¬ (Braid.closureDiagram ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Presents o D ∧
      (Braid.closureDiagram
        ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).Presents o D.reverse := by
  refine ⟨fun hP => ?_, (presents_closureDiagram h D hD).2.reverse ho⟩
  have h1 := ((presents_closureDiagram_iff_out h D hD o).1 hP ((0 : Fin 2), (0 : ZMod 4))).2
    (Or.inl rfl)
  rw [ho] at h1
  exact absurd h1 (by decide)

/-! ### Diagrams of links in `ℝ³` -/

/-- The code without crossings and with one loop is a diagram of the unknot. -/
theorem isDiagramOf_unknot (o : (unlink 1).Orientation) : (unlink 1).IsDiagramOf o Knot.unknot :=
  (presents_unlink_one_roundPlane o).isDiagramOf roundPlane_isProjectionOf_unknot

/-- A code with two loops is not a diagram of a knot. -/
theorem not_isDiagramOf_unlink_two (o : (unlink 2).Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ (unlink 2).IsDiagramOf o L := by
  rintro ⟨D, h, -⟩
  exact absurd h.loops_le (by decide)

/-- A diagram of a link is a diagram of every link isotopic to it. -/
theorem isDiagramOf_of_isotopic {k : ℕ} (P : PD) (o : P.Orientation)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.IsDiagramOf o L) (hL : L.IsotopicB L') : P.IsDiagramOf o L' :=
  h.of_isotopic hL

/-- The code of a plane diagram is a diagram of every link of which the plane diagram is a
diagram; in particular it is a diagram of some link. -/
theorem isDiagramOf_of_presents {k : ℕ} (P : PD) (o : P.Orientation) (D : PlaneDiagram k)
    (h : P.Presents o D) :
    (∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        D.IsDiagramOf L → P.IsDiagramOf o L) ∧
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        P.IsDiagramOf o L :=
  ⟨fun _ hL => ⟨D, h, hL⟩, by
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    exact ⟨L, D, h, hL⟩⟩

/-- The crossing number of a link is at most the number of crossings of any of its diagrams. -/
theorem crossingNumber_le_numCrossings {k : ℕ} (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.IsDiagramOf o L) : Knot.crossingNumber L ≤ P.numCrossings := by
  obtain ⟨D, h1, h2⟩ := h
  exact Nat.sInf_le ⟨D, h2, h1.numCrossings_eq.symm⟩

/-- The standard code of the left-handed trefoil is a diagram of the left-handed trefoil knot
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`. -/
theorem isDiagramOf_leftTrefoil :
    trefoilLeft.IsDiagramOf trefoilLeftOrientation Knot.leftTrefoil :=
  presents_trefoilCode_true.isDiagramOf trefoilPlane_isProjectionOf

/-- A knot with a diagram with at most two crossings is the unknot. -/
theorem isotopic_unknot_of_numCrossings_le_two (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : P.IsDiagramOf o L) (hc : P.numCrossings ≤ 2) : L.IsotopicB Knot.unknot := by
  obtain ⟨D, h1, h2⟩ := h
  exact h2.isotopic_unknot_of_crossingNumber_le_two (h1.numCrossings_eq ▸ hc)

/-- The crossing measure of a diagram of a knot is its number of crossings, so it is at least the
crossing number of the knot; and a diagram of a knot with crossing measure zero is the trivial
knot diagram, without crossings and with a single loop, so that the knot is trivial. -/
theorem crossingMeasure_of_isDiagramOf_knot (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : P.IsDiagramOf o L) :
    P.crossingMeasure = P.numCrossings ∧ (Knot.crossingNumber L : ℤ) ≤ P.crossingMeasure ∧
      (P.crossingMeasure = 0 → P.numCrossings = 0 ∧ P.loops = 1 ∧ L.IsotopicB Knot.unknot) := by
  have hk : P.numComponentsB = 1 := h.numComponents_eq
  have hcases := P.numComponents_eq_one_iff.mp hk
  have hm : P.crossingMeasure = P.numCrossings := by
    unfold crossingMeasure
    rcases hcases with ⟨h0, hl⟩ | ⟨h2, hl⟩
    · have hp := P.numPieces_eq_zero_iff.mpr h0
      omega
    · have hp := P.numPieces_eq_one_of_numCycles_strand_eq_two h2
      omega
  refine ⟨hm, ?_, fun h0 => ?_⟩
  · rw [hm]
    exact_mod_cast crossingNumber_le_numCrossings P o L h
  · have hc : P.numCrossings = 0 := by omega
    refine ⟨hc, ?_, isotopic_unknot_of_numCrossings_le_two P o L h (by omega)⟩
    rcases hcases with ⟨-, hl⟩ | ⟨h2, -⟩
    · exact hl
    · have hz := P.numCycles_strand_eq_zero_iff.mpr hc
      omega

/-- The knots of which the trivial knot diagram, a single loop without crossings, is a diagram
are exactly the knots isotopic to the unknot. -/
theorem isDiagramOf_unlink_one_iff (o : (unlink 1).Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (unlink 1).IsDiagramOf o L ↔ L.IsotopicB Knot.unknot :=
  ⟨fun h => isotopic_unknot_of_numCrossings_le_two _ o L h (by decide),
    fun h => (isDiagramOf_unknot o).of_isotopic h.symm⟩

/-- Every diagram of the left-handed trefoil has at least three crossings: the trefoil is
knotted. -/
theorem three_le_numCrossings_of_isDiagramOf_leftTrefoil (P : PD) (o : P.Orientation)
    (h : P.IsDiagramOf o Knot.leftTrefoil) : 3 ≤ P.numCrossings := by
  by_contra hlt
  exact Knot.not_isotopic_leftTrefoil_unknot
    (isotopic_unknot_of_numCrossings_le_two P o _ h (by omega))

/-- The trivial knot diagram is not a diagram of the left-handed trefoil, and neither is the
code of a kink. -/
theorem not_isDiagramOf_leftTrefoil (o : (unlink 1).Orientation) (o' : kink.Orientation) :
    ¬ (unlink 1).IsDiagramOf o Knot.leftTrefoil ∧ ¬ kink.IsDiagramOf o' Knot.leftTrefoil :=
  ⟨fun h => absurd (three_le_numCrossings_of_isDiagramOf_leftTrefoil _ o h) (by decide),
    fun h => absurd (three_le_numCrossings_of_isDiagramOf_leftTrefoil _ o' h) (by decide)⟩

/-- The code of the kink is a diagram of the unknot: a diagram of a link need not have the least
number of crossings. -/
theorem isDiagramOf_kinkCode_unknot : kink.IsDiagramOf kinkOrientation Knot.unknot := by
  obtain ⟨L, hL⟩ := kinkPlane.exists_isDiagramOf
  have h : kink.IsDiagramOf kinkOrientation L := ⟨kinkPlane, presents_kinkCode_true, hL⟩
  exact h.of_isotopic (isotopic_unknot_of_numCrossings_le_two _ _ L h (by decide))

/-- Every link in `ℝ³` has a diagram. -/
theorem exists_isDiagramOf_link {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L :=
  PD.exists_isDiagramOf_link L

/-- A diagram of a link with `k` components has `k` components. -/
theorem numComponents_eq_of_isDiagramOf {k : ℕ} (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.IsDiagramOf o L) : P.numComponentsB = k :=
  h.numComponents_eq

/-- The code of the Hopf link is not a diagram of a knot. -/
theorem not_isDiagramOf_hopf (o : hopf.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ hopf.IsDiagramOf o L := by
  intro h
  exact absurd h.numComponents_eq (by decide)

/-- The crossing number of a link is the least number of crossings of its diagrams. -/
theorem isLeast_numCrossings {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    IsLeast {c : ℕ | ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.numCrossings = c}
      (Knot.crossingNumber L) :=
  PD.isLeast_numCrossings_crossingNumber L

/-- The standard code of the left-handed trefoil is a diagram of the left-handed trefoil with the
least number of crossings: the crossing number of the trefoil is three. -/
theorem numCrossings_trefoilLeft_eq_crossingNumber :
    trefoilLeft.IsDiagramOf trefoilLeftOrientation Knot.leftTrefoil ∧
      trefoilLeft.numCrossings = Knot.crossingNumber Knot.leftTrefoil ∧
      Knot.crossingNumber Knot.leftTrefoil = 3 := by
  have h3 : Knot.crossingNumber Knot.leftTrefoil = 3 := by
    refine le_antisymm (crossingNumber_le_numCrossings _ _ _ isDiagramOf_leftTrefoil) ?_
    obtain ⟨P, o, hP, hc⟩ := (isLeast_numCrossings Knot.leftTrefoil).1
    rw [← hc]
    exact three_le_numCrossings_of_isDiagramOf_leftTrefoil P o hP
  exact ⟨isDiagramOf_leftTrefoil, h3.symm, h3⟩

/-- The knot `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` on a torus of revolution
has the standard code of the left-handed trefoil as a diagram, directed out of every crossing along
the darts `2` and `3`; neither the trivial knot diagram nor the code of a kink is a diagram of
it. -/
theorem isDiagramOf_trefoilLeft_curve :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, L 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧
      trefoilLeft.IsDiagramOf trefoilLeftOrientation L ∧
      (∀ o : (unlink 1).Orientation, ¬ (unlink 1).IsDiagramOf o L) ∧
      ∀ o : kink.Orientation, ¬ kink.IsDiagramOf o L :=
  ⟨Knot.leftTrefoil, fun _ => rfl, isDiagramOf_leftTrefoil,
    fun o => (not_isDiagramOf_leftTrefoil o kinkOrientation).1,
    fun o => (not_isDiagramOf_leftTrefoil (unlinkOrientation 1 fun _ => true) o).2⟩

/-- The plane circle `t ↦ (cos t, sin t, 0)` has the trivial knot diagram as a diagram, for both
directions of its loop, and also the code of the positive kink. -/
theorem isDiagramOf_unlink_one_circle :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ o : (unlink 1).Orientation, (unlink 1).IsDiagramOf o L) ∧
      kink.IsDiagramOf kinkOrientation L :=
  ⟨Knot.unknot, fun _ => rfl, isDiagramOf_unknot, isDiagramOf_kinkCode_unknot⟩

/-- The mirror code of a diagram of a link, with the same directions, is a diagram of the mirror
image of the link; with the direction of every dart reversed, a diagram of a link is a diagram of
the reversed link; and a diagram of a link is a diagram of the link with its components numbered
differently. -/
theorem isDiagramOf_mirror_reverse_reindex {k : ℕ} (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.IsDiagramOf o L) :
    (∃ o' : P.mirror.Orientation, o'.out = o.out ∧ P.mirror.IsDiagramOf o' L.mirror) ∧
      (∃ o' : P.Orientation, (∀ d, o'.out d = !o.out d) ∧ P.IsDiagramOf o' L.reverse) ∧
      ∀ σ : Equiv.Perm (Fin k), P.IsDiagramOf o (L.reindex σ) := by
  refine ⟨⟨_, rfl, h.mirror⟩, ?_, fun σ => h.reindex σ⟩
  obtain ⟨o', ho'⟩ := o.exists_reverse
  exact ⟨o', ho', h.reverse ho'⟩

/-! ### Diagrams of one link: Reidemeister moves and the Jones polynomial -/

/-- A plane diagram without crossings, with `n` components, has the code without crossings and
with `n` loops, wherever its circles lie in the plane and whether or not one lies inside
another. -/
theorem presents_unlink_of_crossings_eq_empty {n : ℕ} (D : PlaneDiagram n)
    (hD : D.crossings = ∅) (o : (unlink n).Orientation) : (unlink n).Presents o D := by
  refine ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun c => c.elim0,
    fun c => c.elim0, fun c => c.elim0, ?_, fun d => d.1.elim0, ?_⟩
  · rw [hD]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
  · show n = Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings}
    rw [hD]
    simp

/-- All links with the diagram without crossings are isotopic: the links of which the code
without crossings and with `n` loops is a diagram are exactly the trivial links with `n`
components, the links isotopic to `n` round circles side by side in a plane. -/
theorem isDiagramOf_unlink_iff (n : ℕ) (o : (unlink n).Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (unlink n).IsDiagramOf o L ↔ L.IsotopicB (Knot.unlink n) := by
  constructor
  · rintro ⟨D, hP, hD⟩
    have h0 : D.crossings = ∅ := by
      rw [← PlaneDiagram.crossingNumber_eq_zero_iff, ← hP.numCrossings_eq]
      rfl
    exact hD.isotopic_unlink_of_crossings_eq_empty h0
  · intro h
    exact ⟨PlaneExample.splitCircles n,
      presents_unlink_of_crossings_eq_empty _ (PlaneExample.crossings_splitCircles n) o,
      (PlaneExample.splitCircles_isDiagramOf_unlink n).of_isotopic h.symm⟩

/-- A diagram without crossings does not see the directions of the components: a link of which
the code without crossings and with `n` loops is a diagram is isotopic to itself with any of its
components reversed. -/
theorem isotopic_reorient_of_isDiagramOf_unlink (n : ℕ) (o : (unlink n).Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : (unlink n).IsDiagramOf o L) (ε : Fin n → Bool) : (L.reorient ε).IsotopicB L := by
  obtain ⟨D, hP, hD⟩ := h
  have h0 : D.crossings = ∅ := by
    rw [← PlaneDiagram.crossingNumber_eq_zero_iff, ← hP.numCrossings_eq]
    rfl
  exact hD.reorient_isotopic_of_loops ε fun i _ t => by simp [h0]

/-- Reidemeister's theorem, from links to diagrams: two diagrams of isotopic links in `ℝ³` are
joined by a finite sequence of relabellings and oriented Reidemeister moves, and the codes without
their directions by relabellings and Reidemeister moves. -/
theorem reidemeisterEquivalent_of_isDiagramOf {k : ℕ} (P P' : PD) (o : P.Orientation)
    (o' : P'.Orientation)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L') (hL : L.IsotopicB L') :
    OrientedReidemeisterEquivalent Set.univ ⟨P, o⟩ ⟨P', o'⟩ ∧ P.ReidemeisterEquivalent P' :=
  ⟨h.orientedReidemeisterEquivalent (h'.of_isotopic hL.symm),
    h.reidemeisterEquivalent (h'.of_isotopic hL.symm)⟩

/-- Every diagram of a trivial knot is brought to the trivial knot diagram, a single loop without
crossings, by a finite sequence of relabellings and Reidemeister moves. -/
theorem reidemeisterEquivalent_unlink_one_of_isotopic_unknot (P : PD) (o : P.Orientation)
    (o' : (unlink 1).Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : P.IsDiagramOf o L) (hL : L.IsotopicB Knot.unknot) :
    OrientedReidemeisterEquivalent Set.univ ⟨P, o⟩ ⟨unlink 1, o'⟩ ∧
      P.ReidemeisterEquivalent (unlink 1) :=
  reidemeisterEquivalent_of_isDiagramOf P (unlink 1) o o' L Knot.unknot h (isDiagramOf_unknot o') hL

/-- Two diagrams of isotopic links in `ℝ³` have the same Jones polynomial: the Jones polynomial
of a diagram is an invariant of the link. -/
theorem jones_eq_of_isDiagramOf {k : ℕ} (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L') (hL : L.IsotopicB L') :
    LinkPoly.jones P o = LinkPoly.jones P' o' :=
  LinkPoly.jones_eq_of_orientedReidemeisterEquivalent (X := ⟨P, o⟩) (Y := ⟨P', o'⟩)
    (h.orientedReidemeisterEquivalent (h'.of_isotopic hL.symm))

/-- Every diagram of the unknot has Jones polynomial `1`. -/
theorem jones_eq_one_of_isDiagramOf_unknot (P : PD) (o : P.Orientation)
    (h : P.IsDiagramOf o Knot.unknot) : LinkPoly.jones P o = 1 :=
  (jones_eq_of_isDiagramOf P _ o (unlinkOrientation 1 fun _ => true) _ _ h
    (isDiagramOf_unknot _) (Knot.Link.IsotopicB.refl _)).trans
    (LinkPoly.JonesSanity.jones_unknot _)

/-- The standard code of the right-handed trefoil, the mirror image of the code of the
left-handed trefoil with the same directions, is a diagram of the right-handed trefoil knot, the
mirror image of the left-handed one. -/
theorem isDiagramOf_rightTrefoil :
    trefoilRight.IsDiagramOf trefoilRightOrientation Knot.rightTrefoil ∧
      trefoilLeft.mirror = trefoilRight := by
  have hm : trefoilLeft.mirror = trefoilRight := by
    unfold PD.mirror trefoilLeft trefoilRight
    congr 1
    funext d
    simp [PD.overOfOdd]
  have key : ∀ (Q : PD) (_ : Q = trefoilRight) (oQ : Q.Orientation),
      (∀ d, oQ.out d = decide (d.2 = 2 ∨ d.2 = 3)) → Q.IsDiagramOf oQ Knot.rightTrefoil →
        trefoilRight.IsDiagramOf trefoilRightOrientation Knot.rightTrefoil := by
    rintro Q rfl oQ ho h
    have e : oQ = trefoilRightOrientation := by
      obtain ⟨out, h1, h2, l⟩ := oQ
      have e1 : out = trefoilRightOrientation.out := funext ho
      subst e1
      congr 1
      funext i
      exact i.elim0
    rwa [e] at h
  exact ⟨key _ hm _ (fun d => rfl) isDiagramOf_leftTrefoil.mirror, hm⟩

/-- Every diagram of the left-handed trefoil has Jones polynomial `-t⁻⁴ + t⁻³ + t⁻¹`, where the
variable of the Laurent polynomial is `t ^ (1 / 2)`, and every diagram of its mirror image, the
right-handed trefoil, has Jones polynomial `t + t³ - t⁴`. -/
theorem jones_of_isDiagramOf_trefoil (P : PD) (o : P.Orientation) :
    (P.IsDiagramOf o Knot.leftTrefoil → LinkPoly.jones P o = -T (-8) + T (-6) + T (-2)) ∧
      (P.IsDiagramOf o Knot.rightTrefoil → LinkPoly.jones P o = T 2 + T 6 - T 8) := by
  constructor
  · intro h
    exact (jones_eq_of_isDiagramOf P _ o trefoilLeftOrientation _ _ h isDiagramOf_leftTrefoil
      (Knot.Link.IsotopicB.refl _)).trans (LinkPoly.JonesSanity.jones_trefoilLeft _).2
  · intro h
    exact (jones_eq_of_isDiagramOf P _ o _ _ _ h isDiagramOf_rightTrefoil.1
      (Knot.Link.IsotopicB.refl _)).trans (LinkPoly.JonesSanity.jones_trefoilRight _).2

/-- The trefoil is chiral: no oriented code is a diagram of both the left-handed trefoil and its
mirror image, no diagram of either has Jones polynomial `1`, and the two knots are not
isotopic. -/
theorem not_isDiagramOf_leftTrefoil_and_rightTrefoil (P : PD) (o : P.Orientation) :
    ¬ (P.IsDiagramOf o Knot.leftTrefoil ∧ P.IsDiagramOf o Knot.rightTrefoil) ∧
      (P.IsDiagramOf o Knot.leftTrefoil ∨ P.IsDiagramOf o Knot.rightTrefoil →
        LinkPoly.jones P o ≠ 1) ∧
      ¬ Knot.leftTrefoil.IsotopicB Knot.rightTrefoil := by
  have hne : (-T (-8) + T (-6) + T (-2) : ℤ[T;T⁻¹]) ≠ T 2 + T 6 - T 8 := by
    have h := LinkPoly.JonesSanity.jones_trefoilLeft_ne_trefoilRight
    rwa [(LinkPoly.JonesSanity.jones_trefoilLeft _).2,
      (LinkPoly.JonesSanity.jones_trefoilRight _).2] at h
  have hl : (-T (-8) + T (-6) + T (-2) : ℤ[T;T⁻¹]) ≠ 1 := by
    have h := LinkPoly.JonesSanity.jones_trefoilLeft_ne_one
    rwa [(LinkPoly.JonesSanity.jones_trefoilLeft _).2] at h
  have hr : (T 2 + T 6 - T 8 : ℤ[T;T⁻¹]) ≠ 1 := by
    intro h
    apply hl
    have h2 := congrArg LaurentPolynomial.invert h
    simp only [map_add, map_sub, LaurentPolynomial.invert_T, map_one] at h2
    rw [← h2]
    abel
  refine ⟨fun h => hne ?_, ?_, fun h => hne ?_⟩
  · rw [← (jones_of_isDiagramOf_trefoil P o).1 h.1, ← (jones_of_isDiagramOf_trefoil P o).2 h.2]
  · rintro (h | h)
    · rw [(jones_of_isDiagramOf_trefoil P o).1 h]
      exact hl
    · rw [(jones_of_isDiagramOf_trefoil P o).2 h]
      exact hr
  · rw [← (jones_of_isDiagramOf_trefoil _ _).1 isDiagramOf_leftTrefoil]
    exact (jones_of_isDiagramOf_trefoil _ _).2 (isDiagramOf_leftTrefoil.of_isotopic h)

/-- The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`: the standard
code of the figure-eight knot, with four crossings, is a diagram of it.  Every diagram of it has
Jones polynomial `t⁻² - t⁻¹ + 1 - t + t²` and at least three crossings, and the figure-eight knot
is neither the unknot nor one of the two trefoils. -/
theorem isDiagramOf_figureEight :
    figureEight.IsDiagramOf figureEightOrientation Knot.figureEight ∧
      (∀ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.figureEight →
        LinkPoly.jones P o = T (-4) - T (-2) + 1 - T 2 + T 4 ∧ 3 ≤ P.numCrossings) ∧
      ¬ Knot.figureEight.IsotopicB Knot.unknot ∧
      ¬ Knot.figureEight.IsotopicB Knot.leftTrefoil ∧
      ¬ Knot.figureEight.IsotopicB Knot.rightTrefoil := by
  have h8 : figureEight.IsDiagramOf figureEightOrientation Knot.figureEight := by
    obtain ⟨D, -, -, hD, hP, -⟩ := presents_figureEight_curve
    exact hP.isDiagramOf hD
  have hJ : ∀ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.figureEight →
      LinkPoly.jones P o = T (-4) - T (-2) + 1 - T 2 + T 4 := fun P o h =>
    (jones_eq_of_isDiagramOf P _ o _ _ _ h h8 (Knot.Link.IsotopicB.refl _)).trans
      (LinkPoly.JonesSanity.jones_figureEight _).2
  have hv : ∀ p : ℤ[T;T⁻¹], p = T (-4) - T (-2) + 1 - T 2 + T 4 →
      eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two p = 57 := by
    rintro p rfl
    simp only [map_add, map_sub, map_one, eval₂_T]
    decide
  have h1 : (T (-4) - T (-2) + 1 - T 2 + T 4 : ℤ[T;T⁻¹]) ≠ 1 := by
    intro h
    have h2 := hv _ h.symm
    simp only [map_one] at h2
    revert h2
    decide
  have hl : (T (-4) - T (-2) + 1 - T 2 + T 4 : ℤ[T;T⁻¹]) ≠ -T (-8) + T (-6) + T (-2) := by
    intro h
    have h2 := hv _ h.symm
    simp only [map_add, map_neg, eval₂_T] at h2
    revert h2
    decide
  have hr : (T (-4) - T (-2) + 1 - T 2 + T 4 : ℤ[T;T⁻¹]) ≠ T 2 + T 6 - T 8 := by
    intro h
    have h2 := hv _ h.symm
    simp only [map_add, map_sub, eval₂_T] at h2
    revert h2
    decide
  have hu : ¬ Knot.figureEight.IsotopicB Knot.unknot := fun h =>
    h1 ((hJ _ _ h8).symm.trans (jones_eq_one_of_isDiagramOf_unknot _ _ (h8.of_isotopic h)))
  refine ⟨h8, fun P o h => ⟨hJ P o h, ?_⟩, hu, fun h => hl ?_, fun h => hr ?_⟩
  · by_contra hc
    exact hu (isotopic_unknot_of_numCrossings_le_two P o _ h (by omega))
  · exact (hJ _ _ h8).symm.trans ((jones_of_isDiagramOf_trefoil _ _).1 (h8.of_isotopic h))
  · exact (hJ _ _ h8).symm.trans ((jones_of_isDiagramOf_trefoil _ _).2 (h8.of_isotopic h))

/-- **The Hopf link.**  The standard code of the Hopf link, with the directions for which both
crossings are negative, is a diagram of the Hopf link `Knot.hopfLink`, whose two components have
linking number `-1`.  With the directions for which both crossings are positive, which differ on
one component, it is not a diagram of this link: the directions of a diagram are the directions
of the components of the link.  Every diagram of the Hopf link has two components and the Jones
polynomial `-t^(-5/2) - t^(-1/2)`. -/
theorem isDiagramOf_hopfLink :
    hopf.IsDiagramOf hopfOrientationNeg Knot.hopfLink ∧
      ¬ hopf.IsDiagramOf hopfOrientation Knot.hopfLink ∧
      ∀ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.hopfLink →
        P.numComponentsB = 2 ∧ LinkPoly.jones P o = -T (-5) - T (-1) := by
  have hH : hopf.IsDiagramOf hopfOrientationNeg Knot.hopfLink := isDiagramOf_hopfCode_hopfLink
  have hJ : ∀ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.hopfLink →
      LinkPoly.jones P o = -T (-5) - T (-1) := fun P o h =>
    (jones_eq_of_isDiagramOf P _ o _ _ _ h hH (Knot.Link.IsotopicB.refl _)).trans
      LinkPoly.JonesSanity.jones_hopfNegative.2
  refine ⟨hH, fun h => ?_, fun P o h => ⟨h.numComponents_eq, hJ P o h⟩⟩
  have h2 := hJ _ _ h
  rw [LinkPoly.JonesSanity.jones_hopfPositive.2] at h2
  have h3 := congrArg (eval₂ (Int.castRingHom (ZMod 101)) LinkPoly.KauffmanBracketSanity.two) h2
  simp only [map_sub, map_neg, eval₂_T] at h3
  revert h3
  decide

/-! ### Diagrams of links in the 3-sphere -/

/-- The code without crossings and with one loop is a diagram of the unknot of the 3-sphere. -/
theorem isDiagramOfSphere_unknot (o : (unlink 1).Orientation) :
    (unlink 1).IsDiagramOfSphere o Knot.unknot.toSphere :=
  (isDiagramOf_unknot o).toSphere

/-- A diagram of a link in `ℝ³` is a diagram of its image in the 3-sphere. -/
theorem isDiagramOfSphere_toSphere {k : ℕ} (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : P.IsDiagramOf o L) : P.IsDiagramOfSphere o L.toSphere :=
  h.toSphere

/-- A diagram of a link in the 3-sphere is a diagram of every link isotopic to it. -/
theorem isDiagramOfSphere_of_isotopic {k : ℕ} (P : PD) (o : P.Orientation)
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (h : P.IsDiagramOfSphere o K) (hK : K.IsotopicB K') : P.IsDiagramOfSphere o K' :=
  h.of_isotopic hK

/-- A code with two loops is not a diagram of a knot in the 3-sphere. -/
theorem not_isDiagramOfSphere_unlink_two (o : (unlink 2).Orientation)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ (unlink 2).IsDiagramOfSphere o K := by
  rintro ⟨L, -, h⟩
  exact not_isDiagramOf_unlink_two o L h

/-- A diagram with a single crossing that forms a loop can be untwisted: the code of the kink
and the trivial knot diagram are diagrams of the same knot of the 3-sphere, the unknot. -/
theorem isDiagramOfSphere_kink (o : (unlink 1).Orientation) :
    kink.IsDiagramOfSphere kinkOrientation Knot.unknot.toSphere ∧
      (unlink 1).IsDiagramOfSphere o Knot.unknot.toSphere :=
  ⟨isDiagramOf_kinkCode_unknot.toSphere, (isDiagramOf_unknot o).toSphere⟩

/-- The standard code of the left-handed trefoil is a diagram of the left-handed trefoil knot
of the 3-sphere. -/
theorem isDiagramOfSphere_leftTrefoil :
    trefoilLeft.IsDiagramOfSphere trefoilLeftOrientation Knot.leftTrefoil.toSphere :=
  isDiagramOf_leftTrefoil.toSphere

/-- The standard code of the right-handed trefoil is a diagram of the right-handed trefoil knot
of the 3-sphere. -/
theorem isDiagramOfSphere_rightTrefoil :
    trefoilRight.IsDiagramOfSphere trefoilRightOrientation Knot.rightTrefoil.toSphere :=
  isDiagramOf_rightTrefoil.1.toSphere

/-- The standard code of the figure-eight knot is a diagram of the figure-eight knot of the
3-sphere, which is not isotopic to the unknot of the 3-sphere. -/
theorem isDiagramOfSphere_figureEight :
    figureEight.IsDiagramOfSphere figureEightOrientation Knot.figureEight.toSphere ∧
      ¬ Knot.figureEight.toSphere.IsotopicB Knot.unknot.toSphere :=
  ⟨isDiagramOf_figureEight.1.toSphere,
    fun h => isDiagramOf_figureEight.2.2.1 (Knot.Link.isotopic_toSphere_iff.1 h)⟩

/-- Two more knots of the table of the knots with at most six crossings: the 2-bridge diagrams
of the lists `[2, 3]` and `[2, 4]`, a clasp joined to a band of three and of four crossings, are
diagrams of the images in the 3-sphere of the explicit closed curves `Knot.fiveTwoPlat` and
`Knot.sixOnePlat`, the knots `5_2` and `6_1`; they have five and six crossings. -/
theorem isDiagramOfSphere_twistKnots :
    (twoBridge [2, 3]).IsDiagramOfSphere Knot.fiveTwoOrientation Knot.fiveTwoPlat.toSphere ∧
      (twoBridge [2, 4]).IsDiagramOfSphere Knot.sixOneOrientation Knot.sixOnePlat.toSphere ∧
      (twoBridge [2, 3]).numCrossings = 5 ∧ (twoBridge [2, 4]).numCrossings = 6 :=
  ⟨Knot.isDiagramOfSphere_fiveTwoPlat, Knot.isDiagramOfSphere_sixOnePlat, by decide, by decide⟩

/-- The standard code of the Hopf link, with the directions for which both crossings are
negative, is a diagram of the Hopf link of the 3-sphere, and with the directions for which both
are positive it is not. -/
theorem isDiagramOfSphere_hopfLink :
    hopf.IsDiagramOfSphere hopfOrientationNeg Knot.hopfLink.toSphere ∧
      ¬ hopf.IsDiagramOfSphere hopfOrientation Knot.hopfLink.toSphere :=
  ⟨isDiagramOf_hopfLink.1.toSphere,
    fun h => isDiagramOf_hopfLink.2.1 (isDiagramOfSphere_toSphere_iff.1 h)⟩

/-- The diagrams of the image in the 3-sphere of a link in `ℝ³` are exactly the diagrams of the
link: for links in `ℝ³` the two notions of diagram agree. -/
theorem isDiagramOfSphere_toSphere_iff_isDiagramOf {k : ℕ} (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    P.IsDiagramOfSphere o L.toSphere ↔ P.IsDiagramOf o L :=
  isDiagramOfSphere_toSphere_iff

/-- The knots of the 3-sphere of which the trivial knot diagram is a diagram are exactly the knots
isotopic to the unknot of the 3-sphere. -/
theorem isDiagramOfSphere_unlink_one_iff (o : (unlink 1).Orientation)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (unlink 1).IsDiagramOfSphere o K ↔ K.IsotopicB Knot.unknot.toSphere := by
  constructor
  · rintro ⟨L, hK, hL⟩
    exact hK.trans (Knot.Link.isotopic_toSphere_iff.2 ((isDiagramOf_unlink_one_iff o L).1 hL))
  · intro h
    exact (isDiagramOfSphere_unknot o).of_isotopic h.symm

/-- The links of the 3-sphere of which the code without crossings and with `n` loops is a diagram
are exactly the trivial links with `n` components of the 3-sphere. -/
theorem isDiagramOfSphere_unlink_iff (n : ℕ) (o : (unlink n).Orientation)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (unlink n).IsDiagramOfSphere o K ↔ K.IsotopicB (Knot.unlink n).toSphere := by
  constructor
  · rintro ⟨L, hK, hL⟩
    exact hK.trans (Knot.Link.isotopic_toSphere_iff.2 ((isDiagramOf_unlink_iff n o L).1 hL))
  · intro h
    exact ⟨Knot.unlink n, h, (isDiagramOf_unlink_iff n o _).2 (Knot.Link.IsotopicB.refl _)⟩

/-- The trivial knot diagram is not a diagram of the left-handed trefoil of the 3-sphere, which is
therefore not isotopic to the unknot of the 3-sphere. -/
theorem not_isDiagramOfSphere_unlink_one_leftTrefoil (o : (unlink 1).Orientation) :
    ¬ (unlink 1).IsDiagramOfSphere o Knot.leftTrefoil.toSphere ∧
      ¬ Knot.leftTrefoil.toSphere.IsotopicB Knot.unknot.toSphere := by
  have h : ¬ (unlink 1).IsDiagramOfSphere o Knot.leftTrefoil.toSphere := fun h =>
    (not_isDiagramOf_leftTrefoil o kinkOrientation).1 (isDiagramOfSphere_toSphere_iff.1 h)
  exact ⟨h, fun hiso => h ((isDiagramOfSphere_unlink_one_iff o _).2 hiso)⟩

/-- The great circle `t ↦ (0, 0, sin t, cos t)` of the 3-sphere passes through the point
`(0, 0, 0, 1)` that is added to `ℝ³`, so it is not the image of a knot of `ℝ³`; the trivial knot
diagram is a diagram of it, and the standard code of the left-handed trefoil is a diagram of the
image of the trefoil knot `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`. -/
theorem isDiagramOfSphere_unlink_one_greatCircle :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.sin t, Real.cos t]) ∧
      (∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        L.toSphere ≠ K) ∧
      (∀ o : (unlink 1).Orientation, (unlink 1).IsDiagramOfSphere o K) ∧
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (∀ t, L 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
          (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧
        trefoilLeft.IsDiagramOfSphere trefoilLeftOrientation L.toSphere ∧
        ¬ L.toSphere.IsotopicB K :=
  ⟨Knot.Link.poleCircle, fun _ => rfl, Knot.Link.toSphere_ne_poleCircle,
    fun o => (isDiagramOfSphere_unlink_one_iff o _).2 Knot.Link.poleCircle_isotopic_unknot_toSphere,
    Knot.leftTrefoil, fun _ => rfl, isDiagramOfSphere_leftTrefoil,
    fun h => (not_isDiagramOfSphere_unlink_one_leftTrefoil (unlinkOrientation 1 fun _ => true)).2
      (h.trans Knot.Link.poleCircle_isotopic_unknot_toSphere)⟩

/-- Every link in the 3-sphere has a diagram. -/
theorem exists_isDiagramOfSphere_link {k : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K :=
  PD.exists_isDiagramOfSphere_link K

/-- A diagram of a link in the 3-sphere with `k` components has `k` components. -/
theorem numComponents_eq_of_isDiagramOfSphere {k : ℕ} (P : PD) (o : P.Orientation)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (h : P.IsDiagramOfSphere o K) : P.numComponentsB = k :=
  h.numComponents_eq

/-! ### Diagrams of one link in the 3-sphere -/

/-- Two diagrams of isotopic links in the 3-sphere are joined by relabellings and oriented
Reidemeister moves, and have the same Jones polynomial. -/
theorem jones_eq_of_isDiagramOfSphere {k : ℕ} (P P' : PD) (o : P.Orientation)
    (o' : P'.Orientation)
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (h : P.IsDiagramOfSphere o K) (h' : P'.IsDiagramOfSphere o' K') (hK : K.IsotopicB K') :
    OrientedReidemeisterEquivalent Set.univ ⟨P, o⟩ ⟨P', o'⟩ ∧
      LinkPoly.jones P o = LinkPoly.jones P' o' := by
  obtain ⟨L, hL, hP⟩ := h
  obtain ⟨L', hL', hP'⟩ := h'
  have hiso : L.IsotopicB L' := Knot.Link.isotopic_toSphere_iff.1 ((hL.symm.trans hK).trans hL')
  exact ⟨(reidemeisterEquivalent_of_isDiagramOf P P' o o' L L' hP hP' hiso).1,
    jones_eq_of_isDiagramOf P P' o o' L L' hP hP' hiso⟩

/-- Every diagram of a knot of the 3-sphere that is isotopic to the unknot has Jones polynomial
`1`, and every diagram of the left-handed trefoil of the 3-sphere has Jones polynomial
`-t⁻⁴ + t⁻³ + t⁻¹`, which is not `1`. -/
theorem jones_of_isDiagramOfSphere (P : PD) (o : P.Orientation)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : P.IsDiagramOfSphere o K) :
    (K.IsotopicB Knot.unknot.toSphere → LinkPoly.jones P o = 1) ∧
      (K.IsotopicB Knot.leftTrefoil.toSphere →
        LinkPoly.jones P o = -T (-8) + T (-6) + T (-2) ∧ LinkPoly.jones P o ≠ 1) := by
  constructor
  · intro hK
    exact ((jones_eq_of_isDiagramOfSphere P _ o (unlinkOrientation 1 fun _ => true) K _ h
      (isDiagramOfSphere_unknot _) hK).2).trans (LinkPoly.JonesSanity.jones_unknot _)
  · intro hK
    have hv : LinkPoly.jones P o = -T (-8) + T (-6) + T (-2) :=
      ((jones_eq_of_isDiagramOfSphere P _ o trefoilLeftOrientation K _ h
        isDiagramOfSphere_leftTrefoil hK).2).trans (LinkPoly.JonesSanity.jones_trefoilLeft _).2
    refine ⟨hv, ?_⟩
    rw [hv, ← (LinkPoly.JonesSanity.jones_trefoilLeft trefoilLeftOrientation).2]
    exact LinkPoly.JonesSanity.jones_trefoilLeft_ne_one

end PresentsSanity

end PD

end Diagram

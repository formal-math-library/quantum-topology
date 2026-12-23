/-
The skein triples at a crossing of the standard diagram of the Hopf link.
-/
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.ResolveInduced
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.SmoothingPresents
import Canon.Lemmas.Diagram.UnlinkData

/-!
# The Hopf link, the trivial link and the unknot: skein triples of diagrams

The standard diagram of the Hopf link consists of two round circles that cross twice.  When one
of the two crossings is changed, one circle passes over the other at both crossings, and the
diagram is a diagram of the trivial link with two components.  When the crossing is smoothed, the
two circles are joined into one closed curve with a single crossing, a diagram of the unknot.
So the trivial link with two components, the Hopf link and the unknot have diagrams that form a
skein triple, in which the Hopf link `Knot.hopfLink`, with linking number `-1`, is the link with
the negative crossing; its mirror image is the link with the positive crossing in the skein triple
of the mirror diagrams.

## Main results

* `Diagram.HopfProjection.isDiagramOf_unlink_of_isOver_iff`: two round circles, one of which
  passes over the other at every crossing, form a diagram of the trivial link.
* `Diagram.PD.IsMarking.isDiagramOf_resolve_unknot`: a smoothing with one component of a diagram
  with at most three crossings is a diagram of the unknot.
* `Diagram.exists_isSkeinTriple_unlink_hopfLink`: the skein triple of diagrams of the trivial link
  with two components, the Hopf link and the unknot.
* `Diagram.exists_isSkeinTriple_mirror_hopfLink_unlink`: the skein triple of diagrams of the
  mirror image of the Hopf link, the trivial link with two components and the unknot.
-/

open scoped Manifold

namespace Diagram

namespace HopfProjection

/-- The two circles of the projection of the flattened Hopf link have no double points of their
own. -/
theorem sameParam_of_apply_eq {i : Fin 2} {s t : ℝ}
    (h : hopfFlatPlane i s = hopfFlatPlane i t) : SameParam i i s t := by
  by_contra hne
  rw [hopfFlatPlane_apply, hopfFlatPlane_apply, ← vertProj_hopfFlat, ← vertProj_hopfFlat] at h
  obtain ⟨-, ⟨h0, h1, -⟩ | ⟨h1, h0, -⟩⟩ := double_point h hne
  · rw [h0] at h1
    exact absurd h1 (by decide)
  · rw [h0] at h1
    exact absurd h1 (by decide)

/-- **Two round circles one above the other form a trivial link.**  A plane diagram on the two
circles of the projection of the Hopf link, in which the second circle passes over the first at
every crossing, is a diagram of the trivial link with two components. -/
theorem isDiagramOf_unlink_of_isOver_iff {P : PD} {o : P.Orientation} {D : PlaneDiagram 2}
    {comp : P.Dart → Fin 2} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par)
    (hfun : ∀ i t, D i t = hopfFlatPlane i t)
    (hover : ∀ c : P.Crossing, D.IsOver (comp (c, 1)) (par (c, 1)) ↔ comp (c, 1) = 1) :
    D.IsDiagramOf (Knot.unlink 2) := by
  have hinj : ∀ (i : Fin 2) (s t : ℝ), D i s = D i t → SameParam i i s t := fun i s t h =>
    sameParam_of_apply_eq (by rw [← hfun, ← hfun]; exact h)
  -- the diagram of the trivial link on the same circles: the second circle lies higher
  obtain ⟨D', hfun', hov', hun⟩ := D.exists_isDiagramOf_unlink_of_base (fun _ => 0)
    (fun i s t h hne => absurd (hinj i s t h) hne)
  have hEq : D' = D := by
    refine hm.eq_of_isOver_iff hfun' fun c => ?_
    rw [hover c, hov']
    have heq := hm.apply_eq c
    have hne := hm.not_sameParam c
    have h1 := Real.cos_le_one (par (c, 1))
    have h2 := Real.neg_one_le_cos (par (c, 1))
    constructor
    · rintro ⟨j, t, hjt, hst, hlt⟩
      by_contra hc
      have hc0 : comp (c, 1) = 0 := by omega
      have h3 := Real.neg_one_le_cos t
      rw [hc0] at hjt hst hlt
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact hst (hinj 0 _ _ hjt)
      · norm_num at hlt
        linarith
    · intro hc
      refine ⟨comp (c, 0), par (c, 0), heq.symm, fun h => hne h.symm, ?_⟩
      have hc0 : comp (c, 0) = 0 := by
        by_contra h0
        have h01 : comp (c, 0) = comp (c, 1) := by omega
        rw [h01] at heq hne
        exact hne (hinj _ _ _ heq)
      have h3 := Real.cos_le_one (par (c, 0))
      rw [hc, hc0]
      norm_num
      linarith
  exact hEq ▸ hun

end HopfProjection

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- Let the code `P`, with at most three crossings, be placed on a plane diagram.  If the
smoothing of `P` at the crossing `c` that respects the orientation has one component, it is a
diagram of the unknot: it is read off a plane diagram of a knot with at most two crossings. -/
theorem IsMarking.isDiagramOf_resolve_unknot (hm : P.IsMarking o D comp par) (c : P.Crossing)
    (o' : (P.resolve c (P.orientedState o c)).Orientation)
    (ho' : o.IsInduced c (P.orientedState o c) o')
    (h1 : (P.resolve c (P.orientedState o c)).numComponentsB = 1) (h3 : P.numCrossings ≤ 3) :
    (P.resolve c (P.orientedState o c)).IsDiagramOf o' Knot.unknot := by
  obtain ⟨m, Dz, hmz⟩ := hm.exists_presents_resolve c o' ho'
  have h2 := hmz.numComponents_eq
  obtain rfl : m = 0 := by omega
  have h4 := hmz.numCrossings_eq
  have h5 := P.numCrossings_resolve_add_one c (P.orientedState o c)
  exact ⟨Dz, hmz, Dz.isDiagramOf_unknot_of_crossingNumber_le_two (by omega)⟩

end PD

open Example Knot

/-- **The skein triple of the Hopf link with linking number `-1`.**  The standard diagram of the
Hopf link `Knot.hopfLink` has two negative crossings.  The diagram with its second crossing
changed, a diagram of the trivial link with two components, the diagram itself, and the diagram
with that crossing smoothed, a diagram of the unknot, form a skein triple of diagrams. -/
theorem exists_isSkeinTriple_unlink_hopfLink :
    ∃ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z ∧
      P.1.IsDiagramOfSphere P.2 (unlink 2).toSphere ∧
      M.1.IsDiagramOfSphere M.2 hopfLink.toSphere ∧
      Z.1.IsDiagramOfSphere Z.2 unknot.toSphere := by
  have hm := PD.isMarking_hopfCode_hopfFlatPlane
  -- the first diagram: the second circle passes over the first at both crossings
  obtain ⟨D', hfun, -, hm'⟩ := hm.exists_crossingChange (1 : Fin 2)
  have hodd : ∀ c : Fin 2, hopfFlatPlane.IsOver (HopfProjection.comp (c, 1))
      (HopfProjection.par (c, 1)) := fun c => (hm.oddOver_iff c).1 (by fin_cases c <;> rfl)
  have hover : ∀ c : Fin 2, D'.IsOver (HopfProjection.comp (c, 1)) (HopfProjection.par (c, 1)) ↔
      HopfProjection.comp (c, 1) = 1 := fun c => by
    have h1 : c ≠ 1 ↔ HopfProjection.comp (c, 1) = 1 := by revert c; decide
    exact (hm.isOver_crossingChange_iff hm' c).trans ((iff_true_left (hodd c)).trans h1)
  have hP : (hopfCode.crossingChange (1 : Fin 2)).IsDiagramOf
      (hopfCodeOrientation.crossingChange (1 : Fin 2)) (unlink 2) :=
    ⟨D', ⟨_, _, hm'⟩, HopfProjection.isDiagramOf_unlink_of_isOver_iff hm' hfun hover⟩
  -- the third diagram: one closed curve with one crossing
  obtain ⟨oz, hoz⟩ := (hopfCode.crossingChange (1 : Fin 2)).exists_isInduced
    (hopfCodeOrientation.crossingChange (1 : Fin 2)) (1 : Fin 2)
  have hZ := hm'.isDiagramOf_resolve_unknot (1 : Fin 2) oz hoz (by decide) (by decide)
  exact ⟨⟨_, hopfCodeOrientation.crossingChange (1 : Fin 2)⟩, ⟨hopfCode, hopfCodeOrientation⟩,
    ⟨_, oz⟩, hopfCode.isSkeinTriple_of_neg hopfCodeOrientation (1 : Fin 2) _ (by decide) rfl oz hoz,
    hP.toSphere, PD.isDiagramOf_hopfCode_hopfLink.toSphere, hZ.toSphere⟩

/-- **The skein triple of the Hopf link with linking number `1`.**  The mirror image of the
standard diagram of the Hopf link, a diagram of the mirror image of `Knot.hopfLink`, has two
positive crossings.  This diagram, the diagram with its first crossing changed, a diagram of the
trivial link with two components, and the diagram with that crossing smoothed, a diagram of the
unknot, form a skein triple of diagrams. -/
theorem exists_isSkeinTriple_mirror_hopfLink_unlink :
    ∃ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z ∧
      P.1.IsDiagramOfSphere P.2 hopfLink.mirror.toSphere ∧
      M.1.IsDiagramOfSphere M.2 (unlink 2).toSphere ∧
      Z.1.IsDiagramOfSphere Z.2 unknot.toSphere := by
  have hm := PD.isMarking_hopfCode_hopfFlatPlane.mirror
  have hP := PD.isDiagramOf_hopfCode_hopfLink.mirror
  set om : hopfCode.mirror.Orientation := ⟨hopfCodeOrientation.out, hopfCodeOrientation.out_edge,
    hopfCodeOrientation.out_opp, hopfCodeOrientation.loopDir⟩
  -- the second diagram: the second circle passes over the first at both crossings
  obtain ⟨D', hfun, -, hm'⟩ := hm.exists_crossingChange (0 : Fin 2)
  have hodd : ∀ c : Fin 2, ¬ hopfFlatPlane.mirror.IsOver (HopfProjection.comp (c, 1))
      (HopfProjection.par (c, 1)) := fun c h =>
    absurd ((hm.oddOver_iff c).2 h) (by fin_cases c <;> exact Bool.false_ne_true)
  have hover : ∀ c : Fin 2, D'.IsOver (HopfProjection.comp (c, 1)) (HopfProjection.par (c, 1)) ↔
      HopfProjection.comp (c, 1) = 1 := fun c => by
    have h1 : ¬ c ≠ 0 ↔ HopfProjection.comp (c, 1) = 1 := by revert c; decide
    exact (hm.isOver_crossingChange_iff hm' c).trans ((iff_false_left (hodd c)).trans h1)
  have hM : (hopfCode.mirror.crossingChange (0 : Fin 2)).IsDiagramOf
      (om.crossingChange (0 : Fin 2)) (unlink 2) :=
    ⟨D', ⟨_, _, hm'⟩, HopfProjection.isDiagramOf_unlink_of_isOver_iff hm' hfun hover⟩
  -- the third diagram: one closed curve with one crossing
  obtain ⟨oz, hoz⟩ := hopfCode.mirror.exists_isInduced om (0 : Fin 2)
  have hZ := hm.isDiagramOf_resolve_unknot (0 : Fin 2) oz hoz (by decide) (by decide)
  exact ⟨⟨_, om⟩, ⟨_, om.crossingChange (0 : Fin 2)⟩, ⟨_, oz⟩,
    hopfCode.mirror.isSkeinTriple_of_pos om (0 : Fin 2) _ (by decide) rfl oz hoz,
    hP.toSphere, hM.toSphere, hZ.toSphere⟩

end Diagram

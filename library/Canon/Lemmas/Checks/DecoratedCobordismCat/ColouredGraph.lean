/-
The graph of a decorated cobordism as a graph coloured by the weight modules.
-/
import Canon.Lemmas.CGP.Transport
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption

/-!
# Forgetting the class of a decorated cobordism

The decorated cobordisms of the unrolled quantum group carry a cohomology class besides their
graph.  Without it, and with the tangent vectors at the marked points reversed, the graph is a
graph coloured by the category of weight modules, so what is known of those graphs near the ends
of a bordism holds here too.

## Main results

* `Checks.Cob.coloured`: the graph coloured by the weight modules.
* `Checks.Cob.support_coloured`, `Checks.Cob.figure_coloured_fst`,
  `Checks.Cob.figure_snd_subset`: it has the same points, the same ribbons and the same coupons.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace Checks.Cob

variable {r : ℕ}

/-- A marked point with the reversed tangent vector. -/
def colouredPoint {F : ClosedOrientedManifold 2} (p : CGP.MarkedPoint r F) :
    DGGPR.MarkedPoint (WeightModuleB r) F :=
  ⟨p.pt, p.positive, -p.vec, neg_ne_zero.2 p.vec_ne_zero, p.colour⟩

/-- A decorated surface without its class and its base points. -/
def colouredSurface (S : CGP.DecoratedSurface r) : DGGPR.DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := S.toExtendedSurface
  marks := colouredPoint '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

/-- The marked points lie at the same places. -/
theorem image_pt_colouredSurface (S : CGP.DecoratedSurface r) :
    DGGPR.MarkedPoint.pt '' (colouredSurface S).marks = CGP.MarkedPoint.pt '' S.marks :=
  image_image _ _ _

variable [NeZero r] {S S' : CGP.DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- The graph of a decorated cobordism, as a graph coloured by the weight modules. -/
def coloured (T : CGP.CobordismGraph (S := S) (S' := S') W) :
    DGGPR.CobordismGraph (S := colouredSurface S) (S' := colouredSurface S') W where
  bottom := T.bottom
  top := T.top
  diagram := T.diagram
  nhd := T.nhd
  chart := T.chart
  isOpen_nhd := T.isOpen_nhd
  support_subset_nhd := T.support_subset_nhd
  contMDiffOn_chart := T.contMDiffOn_chart
  injOn_chart := T.injOn_chart
  preservesAt_chart := T.preservesAt_chart
  bottom_end a ha := by
    obtain ⟨p, hp, h, he⟩ := T.bottom_end a ha
    exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
  marks_bottom := by
    rintro _ ⟨p, hp, rfl⟩
    exact T.marks_bottom p hp
  top_end a ha := by
    obtain ⟨p, hp, h, he⟩ := T.top_end a ha
    exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
  marks_top := by
    rintro _ ⟨p, hp, rfl⟩
    exact T.marks_top p hp

variable (T : CGP.CobordismGraph (S := S) (S' := S') W)

/-- The points of the graph stay the same. -/
theorem support_coloured : (coloured T).support = T.support := by
  unfold DGGPR.CobordismGraph.support CGP.CobordismGraph.support
  rw [image_pt_colouredSurface, image_pt_colouredSurface]
  rfl

/-- The ribbons stay the same. -/
theorem figure_coloured_fst : (coloured T).figure.1 = T.figure.1 := by
  change (⨆ h, Figure.image (𝓡∂ (2 + 1)) (T.chart h) _).1 =
    (⨆ h, CGP.ManifoldFigure.ofChart (T.chart h) _).1
  rw [Prod.fst_iSup, Prod.fst_iSup]
  rfl

/-- The coupons stay coupons. -/
theorem figure_snd_subset : T.figure.2 ⊆ (coloured T).figure.2 := by
  change (⨆ h, CGP.ManifoldFigure.ofChart (T.chart h) _).2 ⊆
    (⨆ h, Figure.image (𝓡∂ (2 + 1)) (T.chart h) _).2
  rw [Prod.snd_iSup, Prod.snd_iSup, iSup_eq_iUnion, iSup_eq_iUnion]
  refine iUnion_mono fun h => ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩

end Checks.Cob

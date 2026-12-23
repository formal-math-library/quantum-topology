import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Knot.Movie
import Canon.Other.Proofs.Knot.Diagram.Drawing

/-!
# Frames of movies as drawings of codes

A frame of a movie, a link with an oriented code placed on its diagram, is a drawing of the
translated code on the link of period one (`Knot.Frame.toDrawing`).  A crossing is drawn at the
point of its darts, its over branch at the parameter of the darts on the over strand, and a free
circle is the component of its loop.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Diagram

namespace Diagram.PD

variable {n : ℕ} {P : PD} {o : P.Orientation}

/-- The branches through the crossings of a marked code, read with period one: the over branch
(`true`) and the under branch (`false`) of a crossing lie at the parameters of the darts named by
the slots `1` and `0`. -/
def markingStrand (o : P.Orientation) (comp : P.Dart → Fin n) (par : P.Dart → ℝ)
    (x : Fin P.numCrossings × Bool) : Fin n × ℝ :=
  (comp (P.slotDart o (x.1, if x.2 then 1 else 0)),
    Int.fract (par (P.slotDart o (x.1, if x.2 then 1 else 0)) / (2 * π)))

/-- The branches read off a marking make the translated code the projection of the link of period
one. -/
theorem IsMarking.isProjectionVia_markingStrand
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf L) :
    (P.toLinkDiagram o).IsProjectionVia L.toPeriodOne (markingStrand o comp par) := by
  obtain ⟨strand, h, hvia⟩ := hm.exists_isProjectionVia hD
  suffices he : strand = markingStrand o comp par from he ▸ hvia
  funext ⟨c, b⟩
  have hb : P.isOver (P.slotDart o (c, if b then 1 else 0)) = b := by
    rw [isOver_slotDart]; cases b <;> rfl
  have := h (P.slotDart o (c, if b then 1 else 0))
  rw [hb] at this
  exact this

end Diagram.PD

namespace Knot

namespace Frame

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Frame X)

/-- A component is free of the branches through the crossings exactly when its curve has no
crossing. -/
theorem forall_markingStrand_ne_iff (i : Fin F.n) :
    (∀ x, (PD.markingStrand X.2 F.comp F.par x).1 ≠ i) ↔
      ∀ θ, F.diagram i θ ∉ F.diagram.crossings := by
  have hproj := F.isMarking.isProjectionVia_markingStrand F.isProjectionOf
  constructor
  · intro h θ hθ
    have hc : 2 * π ≠ 0 := by positivity
    have h₀ : F.diagram i (2 * π * Int.fract (θ / (2 * π))) ∈ F.diagram.crossings := by
      rwa [F.diagram.apply_eq_of_sameParam (sameParam_fract i θ)]
    obtain ⟨x, hx⟩ := (hproj.2.1 (i, Int.fract (θ / (2 * π)))).2
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        (isDoublePoint_toPeriodOne_iff F.isProjectionOf _ _).2 h₀⟩
    exact h x (congrArg Prod.fst hx)
  · intro h x hx
    have hd := ((hproj.2.1 (PD.markingStrand X.2 F.comp F.par x)).1 ⟨x, rfl⟩).2
    have hm : F.diagram (PD.markingStrand X.2 F.comp F.par x).1
        (2 * π * (PD.markingStrand X.2 F.comp F.par x).2) ∈ F.diagram.crossings :=
      (isDoublePoint_toPeriodOne_iff F.isProjectionOf _ _).1 hd
    exact h _ (hx ▸ hm)

/-- A frame as a drawing of the translated code on the link of period one. -/
def toDrawing : (X.1.toLinkDiagram X.2).Drawing F.link.toPeriodOne where
  generic := F.isProjectionOf.isGeneric_toPeriodOne
  strand := PD.markingStrand X.2 F.comp F.par
  injective := (F.isMarking.isProjectionVia_markingStrand F.isProjectionOf).1
  mem_range := (F.isMarking.isProjectionVia_markingStrand F.isProjectionOf).2.1
  meets c := ((F.isMarking.isProjectionVia_markingStrand F.isProjectionOf).2.2.1 c).1
  higher c := ((F.isMarking.isProjectionVia_markingStrand F.isProjectionOf).2.2.1 c).2.1
  positive c := ((F.isMarking.isProjectionVia_markingStrand F.isProjectionOf).2.2.1 c).2.2
  next := (F.isMarking.isProjectionVia_markingStrand F.isProjectionOf).2.2.2.1
  free := (F.isMarking.isProjectionVia_markingStrand F.isProjectionOf).2.2.2.2
  freeCircle := F.loop.trans
    (Equiv.subtypeEquivRight fun i => (F.forall_markingStrand_ne_iff i).symm)

/-- A free circle is drawn as the component of its loop. -/
@[simp] theorem toDrawing_freeCircle (j : Fin X.1.loops) :
    ((F.toDrawing.freeCircle j).1 : Fin F.n) = (F.loop j).1 := rfl

/-- The component and parameter of a dart are those of its side of the crossing in the drawing,
up to whole turns. -/
theorem sameParam_strand (d : X.1.Dart) :
    SameParam (F.toDrawing.strand (d.1, X.1.isOver d)).1 (F.comp d)
      (2 * π * (F.toDrawing.strand (d.1, X.1.isOver d)).2) (F.par d) := by
  obtain ⟨c, a⟩ := d
  set e := X.1.slotDart X.2 (c, if X.1.isOver (c, a) then 1 else 0) with he
  have ho : X.1.isOver e = X.1.isOver (c, a) := by
    rw [he, PD.isOver_slotDart]
    cases X.1.isOver (c, a) <;> rfl
  obtain ⟨h₁, h₂⟩ := F.isMarking.eq_of_isOver_eq c e.2 a ho
  show SameParam (F.comp e) (F.comp (c, a)) (2 * π * Int.fract (F.par e / (2 * π))) (F.par (c, a))
  rw [← h₁, ← h₂]
  exact sameParam_fract _ _

/-- A dart lies on the component of its side of the crossing in the drawing. -/
theorem strand_fst (d : X.1.Dart) :
    (F.toDrawing.strand (d.1, X.1.isOver d)).1 = F.comp d :=
  (F.sameParam_strand d).1

/-- A crossing is drawn at the point of its darts. -/
theorem crossingPoint_toDrawing (d : X.1.Dart) :
    F.toDrawing.crossingPoint d.1 = coordPairL (F.dartPoint d) := by
  refine (shadow_toPeriodOne F.isProjectionOf _ _).trans (congrArg coordPairL ?_)
  refine (F.diagram.apply_eq_of_sameParam (sameParam_fract _ _)).trans ?_
  set e := X.1.slotDart X.2 (d.1, 1)
  exact (F.isMarking.apply_dart d.1 e.2).trans (F.isMarking.apply_dart d.1 d.2).symm

/-- The plane point of a parameter of period one of the drawn link. -/
theorem shadow_eq (i : Fin F.n) (t : ℝ) :
    F.link.toPeriodOne.shadow i t = coordPairL (F.diagram i (2 * π * t)) :=
  shadow_toPeriodOne F.isProjectionOf i t

end Frame

end Knot

import Canon.Bridge.Proofs.BarNatan.DressedPartner
import Canon.Bridge.Proofs.BarNatan.OtherLobe
import Canon.Bridge.Proofs.BarNatan.RealizedValue

/-!
# The reading of a first move at the other lobe

A reading of a first move at the other lobe than the one that sweeps a cobordism out has, twisted
at the two ends, the value as its map.

## Main results

* `Knot.MovieStep.exists_twistedValue_kink`, `exists_twistedValue_undoneKink`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan

namespace ReidemeisterOneData

variable {D D' E E' X Y : LinkDiagram} (M : ReidemeisterOneData D D')
  (N : ReidemeisterOneData E E') {pre : X.Relabelling D} {post : D'.Relabelling Y}
  {pre' : X.Relabelling E} {post' : E'.Relabelling Y}
  (h : DressedStep.stepRel ⟨D, D', pre, .move (.one M), post⟩ =
    DressedStep.stepRel ⟨E, E', pre', .move (.one N), post'⟩)
  (hs : N.s = M.s + 2)

include h hs in
/-- Read at the other lobe the crossing of the second reading has a monogon. -/
theorem isKink_other : E'.IsKink N.crossing (N.s + 2) := by
  set R := LinkDiagram.Relabelling.betweenSources post post'
  have ha : R.crossing N.crossing = M.crossing := post.crossing.injective
    ((LinkDiagram.Relabelling.crossing_betweenSources post post' _).trans (M.crossing_reading N h))
  have e : N.s + 2 = M.s := by rw [hs]; exact (by decide : ∀ s : Fin 4, s + 2 + 2 = s) M.s
  show E'.edge (N.crossing, N.s + 2) = (N.crossing, N.s + 2 + 1)
  refine (R.crossing.injective.prodMap Function.injective_id) ?_
  rw [R.edge_eq]
  simp only [Prod.map_apply, id, ha, e]
  exact M.isKink

theorem stepRel_move_otherLobe (hk : E'.IsKink N.crossing (N.s + 2)) :
    DressedStep.stepRel ⟨E, E', pre', .move (.one (N.otherLobe hk)), post'⟩ =
      DressedStep.stepRel ⟨E, E', pre', .move (.one N), post'⟩ := by
  simp only [DressedStep.stepRel, MovieStep.stepRel, N.stepRel_otherLobe hk]

theorem stepRel_unmove_otherLobe {pre₂ : X.Relabelling E'} {post₂ : E.Relabelling Y}
    (hk : E'.IsKink N.crossing (N.s + 2)) :
    DressedStep.stepRel ⟨E', E, pre₂, .unmove (.one (N.otherLobe hk)), post₂⟩ =
      DressedStep.stepRel ⟨E', E, pre₂, .unmove (.one N), post₂⟩ := by
  simp only [DressedStep.stepRel, MovieStep.stepRel, N.stepRel_otherLobe hk]

end ReidemeisterOneData

end Canon.LinkHomology

namespace Knot.MovieStep

open Canon Canon.BarNatan Canon.LinkHomology
open Canon.LinkDiagram (Relabelling)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
  {D D' A A' : Canon.LinkDiagram}

/-- The reading at the other lobe has the twisted value. -/
theorem exists_twistedValue_kink {M : ReidemeisterOneData D D'} {N : ReidemeisterOneData A A'}
    {pre : (X.1.toLinkDiagram X.2).Relabelling D} {post : D'.Relabelling (Y.1.toLinkDiagram Y.2)}
    {pre' : (X.1.toLinkDiagram X.2).Relabelling A}
    {post' : A'.Relabelling (Y.1.toLinkDiagram Y.2)}
    (h : DressedStep.stepRel ⟨D, D', pre, .move (.one M), post⟩ =
      DressedStep.stepRel ⟨A, A', pre', .move (.one N), post'⟩) (hs : N.s = M.s + 2)
    {V : D.Drawing F.link.toPeriodOne} {V' : D'.Drawing G.link.toPeriodOne}
    (h₀ : F.toDrawing.IsMatched V pre.crossing pre.circle)
    (h₁ : V'.IsMatched G.toDrawing post.crossing post.circle)
    (hw : (Canon.LinkHomology.MovieStep.move (.one M)).IsSweptOut T 0 1 V V')
    {g : _} {c : _} {c' : _} (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c')
    (hcc : DressedStep.Compat ⟨A, A', pre', .move (.one N), post'⟩ c c')
    (hg : DressedStep.IsKobMap ⟨A, A', pre', .move (.one N), post'⟩
      F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram g)
    (hT : E.toSlab.IsIsotopicRelBoundary T) :
    ∃ v, E.toSlab.IsFormalValue F.toDrawing G.toDrawing v ∧
      g = colourTwist F.toDrawing.isPlanar_ofLinkDiagram hc F.isLeftColouring_leftColour ≫ v ≫
        colourTwist G.toDrawing.isPlanar_ofLinkDiagram hc' G.isLeftColouring_leftColour := by
  have hk := M.isKink_other N h hs
  have h₂ := h.trans (N.stepRel_move_otherLobe hk).symm
  have hs₂ : (N.otherLobe hk).s = M.s := by
    show N.s + 2 = M.s
    rw [hs]; exact (by decide : ∀ s : Fin 4, s + 2 + 2 = s) M.s
  obtain ⟨v, he, hv, hE⟩ := isStepValue_move_of_move hT pre post pre' post' h₀ h₁ hw
    (M.hasFootprint_of_reading (N.otherLobe hk) h₂ hs₂)
  refine ⟨v, hE, DressedStep.eq_colourTwist_of_step pre' post' _ _ _ _ ?_ hc
    F.isLeftColouring_leftColour hc' G.isLeftColouring_leftColour hg hv hcc he⟩
  intro i₁ i₂ χ χ₂ d e d' e' hd hde hd' hde' hχ hχ₂ hdd hee
  rw [← N.toKobUpToSign_map_otherLobe (hk := hk) hd hde hd' hde' hdd hee hχ hχ₂, ← Category.assoc,
    colourTwist_mul_self, Category.id_comp]

/-- The undone reading at the other lobe has the twisted value. -/
theorem exists_twistedValue_undoneKink {M : ReidemeisterOneData D D'}
    {N : ReidemeisterOneData A A'}
    {pre : (X.1.toLinkDiagram X.2).Relabelling D'} {post : D.Relabelling (Y.1.toLinkDiagram Y.2)}
    {pre' : (X.1.toLinkDiagram X.2).Relabelling A'}
    {post' : A.Relabelling (Y.1.toLinkDiagram Y.2)}
    (h : DressedStep.stepRel ⟨D', D, pre, .unmove (.one M), post⟩ =
      DressedStep.stepRel ⟨A', A, pre', .unmove (.one N), post'⟩) (hs : N.s = M.s + 2)
    {V : D'.Drawing F.link.toPeriodOne} {V' : D.Drawing G.link.toPeriodOne}
    (h₀ : F.toDrawing.IsMatched V pre.crossing pre.circle)
    (h₁ : V'.IsMatched G.toDrawing post.crossing post.circle)
    (hw : (Canon.LinkHomology.MovieStep.unmove (.one M)).IsSweptOut T 0 1 V V')
    {g : _} {c : _} {c' : _} (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c')
    (hcc : DressedStep.Compat ⟨A', A, pre', .unmove (.one N), post'⟩ c c')
    (hg : DressedStep.IsKobMap ⟨A', A, pre', .unmove (.one N), post'⟩
      F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram g)
    (hT : E.toSlab.IsIsotopicRelBoundary T) :
    ∃ v, E.toSlab.IsFormalValue F.toDrawing G.toDrawing v ∧
      g = colourTwist F.toDrawing.isPlanar_ofLinkDiagram hc F.isLeftColouring_leftColour ≫ v ≫
        colourTwist G.toDrawing.isPlanar_ofLinkDiagram hc' G.isLeftColouring_leftColour := by
  have hinj := DressedStep.stepRel_unmove_inj h
  have hk := M.isKink_other N hinj hs
  have h₂ := DressedStep.stepRel_unmove_inj
    (h.trans (N.stepRel_unmove_otherLobe hk).symm)
  have hs₂ : (N.otherLobe hk).s = M.s := by
    show N.s + 2 = M.s
    rw [hs]; exact (by decide : ∀ s : Fin 4, s + 2 + 2 = s) M.s
  obtain ⟨v, he, hv, hE⟩ := isStepValue_unmove_of_unmove hT pre post pre' post' h₀ h₁ hw
    (n := .one (N.otherLobe hk)) (M.hasFootprint_of_reading (N.otherLobe hk) h₂ hs₂)
  refine ⟨v, hE, DressedStep.eq_colourTwist_of_step pre' post' _ _ _ _ ?_ hc
    F.isLeftColouring_leftColour hc' G.isLeftColouring_leftColour hg hv hcc he⟩
  intro i₁ i₂ χ χ₂ d e d' e' hd hde hd' hde' hχ hχ₂ hdd hee
  rw [← N.toKobUpToSign_map_inverse_otherLobe (hk := hk) hd' hde' hd hde hdd hee hχ hχ₂,
      ← Category.assoc,
    colourTwist_mul_self, Category.id_comp]

end Knot.MovieStep

end

/-
The reading of a second move at another bigon.
-/
import Canon.Bridge.Proofs.BarNatan.BigonClasses
import Canon.Bridge.Proofs.BarNatan.KinkPartner

/-!
# The reading of a second move at another bigon

A reading of a second move at another bigon than the one that sweeps a cobordism out has a partner
at that bigon, which has the value as its map, so the reading has it twisted at the two ends.
With the first moves at the other lobe this gives every reading of a Reidemeister step the twisted
value of a cobordism that one reading sweeps out.

## Main results

* `Knot.MovieStep.exists_twistedValue_bigon`, `exists_twistedValue_undoneBigon`;
* `Knot.MovieStep.hasTwistedValue_of_isSweptOut`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

variable {A A' A'' X Y : LinkDiagram}

/-- A second move renumbered after it has the relations of the one it renumbers to. -/
theorem DressedStep.stepRel_move_of_comp {m : ReidemeisterMove A A'} {m₂ : ReidemeisterMove A A''}
    {T : A''.Relabelling A'} (e : m₂.stepRel.comp (relabelRel T) = m.stepRel)
    {pre : X.Relabelling A} {post : A'.Relabelling Y} {post₂ : A''.Relabelling Y}
    (hc : ∀ c, post₂.crossing c = post.crossing (T.crossing c))
    (hl : ∀ l, post₂.circle l = post.circle (T.circle l)) :
    DressedStep.stepRel ⟨A, A'', pre, .move m₂, post₂⟩ =
      DressedStep.stepRel ⟨A, A', pre, .move m, post⟩ := by
  simp only [DressedStep.stepRel, MovieStep.stepRel, ← e, StepRel.comp, relabelRel,
    StepRel.mk.injEq, hc, hl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext a b <;> apply propext <;> aesop

end Canon.LinkHomology

namespace Knot.MovieStep

open Canon Canon.BarNatan Canon.LinkHomology
open Canon.LinkDiagram (Relabelling)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
  {D D' A A' : Canon.LinkDiagram}

/-- The reading at another bigon has the twisted value. -/
theorem exists_twistedValue_bigon {M : ReidemeisterTwoData D D'} {N : ReidemeisterTwoData A A'}
    {pre : (X.1.toLinkDiagram X.2).Relabelling D} {post : D'.Relabelling (Y.1.toLinkDiagram Y.2)}
    {pre' : (X.1.toLinkDiagram X.2).Relabelling A}
    {post' : A'.Relabelling (Y.1.toLinkDiagram Y.2)}
    (h : DressedStep.stepRel ⟨D, D', pre, .move (.two M), post⟩ =
      DressedStep.stepRel ⟨A, A', pre', .move (.two N), post'⟩)
    (hside : ¬ ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
      (Prod.map (Relabelling.betweenSources post post').crossing id x))
    (ho : DressedStep.HasOuterPoints ⟨A, A', pre', .move (.two N), post'⟩)
    {V : D.Drawing F.link.toPeriodOne} {V' : D'.Drawing G.link.toPeriodOne}
    (h₀ : F.toDrawing.IsMatched V pre.crossing pre.circle)
    (h₁ : V'.IsMatched G.toDrawing post.crossing post.circle)
    (hw : (Canon.LinkHomology.MovieStep.move (.two M)).IsSweptOut T 0 1 V V')
    {g : _} {c : _} {c' : _} (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c')
    (hcc : DressedStep.Compat ⟨A, A', pre', .move (.two N), post'⟩ c c')
    (hg : DressedStep.IsKobMap ⟨A, A', pre', .move (.two N), post'⟩
      F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram g)
    (hT : E.toSlab.IsIsotopicRelBoundary T) :
    ∃ v, E.toSlab.IsFormalValue F.toDrawing G.toDrawing v ∧
      g = colourTwist F.toDrawing.isPlanar_ofLinkDiagram hc F.isLeftColouring_leftColour ≫ v ≫
        colourTwist G.toDrawing.isPlanar_ofLinkDiagram hc' G.isLeftColouring_leftColour := by
  obtain ⟨centre, radius, hp, hd⟩ := hw
  obtain ⟨A'', N₂, S, P, hside₂⟩ := M.exists_isPartner N hg.2.1
    (fun k x e hx => ho k x e ((N.isNewSide_iff x).2 hx)) h hside
  let post₂ := Relabelling.between post' S.inverse
  have h₂ := h.trans (DressedStep.stepRel_move_of_comp (m := .two N) (m₂ := .two N₂) P.stepRel_eq
    (pre := pre') (post := post') (post₂ := post₂) (fun _ => rfl) fun _ => rfl).symm
  obtain ⟨N', hf, es, -, he⟩ := M.exists_hasFootprint_of_reading N₂ h₂ hside₂
    (fun k x e hx => not_isNewSide_of_isDrawnOver hd k x e ((M.isNewSide_iff x).2 hx)) P.outer
  obtain ⟨v, ⟨c₁, c₂, hp₁, hs, hp₂⟩, ⟨i₁, i₂, φ, χ, ψ, hφ, hχ, hψ, hv⟩, hE⟩ :=
    isStepValue_move_of_move hT pre post pre' post₂ h₀ h₁ (m := .two M)
      ⟨centre, radius, hp, hd⟩ hf
  refine ⟨v, hE, P.move _ _ pre' post' post₂ (fun _ => rfl) (fun _ => rfl) _ _ g v c _ c' _ hc
    F.isLeftColouring_leftColour hc' G.isLeftColouring_leftColour hg ?_ hcc ?_⟩
  · exact ⟨i₁, i₂, φ, χ, ψ, hφ,
      (ReidemeisterTwoData.formal_congr es (fun k B => (he k B).1) i₁ i₂).1 χ hχ, hψ, hv⟩
  · exact ⟨c₁, c₂, hp₁, (ReidemeisterTwoData.compat_congr es (fun k => (he k ∅).2) _ _).1 hs, hp₂⟩

/-- The undone reading at another bigon has the twisted value. -/
theorem exists_twistedValue_undoneBigon {M : ReidemeisterTwoData D D'}
    {N : ReidemeisterTwoData A A'}
    {pre : (X.1.toLinkDiagram X.2).Relabelling D'} {post : D.Relabelling (Y.1.toLinkDiagram Y.2)}
    {pre' : (X.1.toLinkDiagram X.2).Relabelling A'}
    {post' : A.Relabelling (Y.1.toLinkDiagram Y.2)}
    (h : DressedStep.stepRel ⟨D', D, pre, .unmove (.two M), post⟩ =
      DressedStep.stepRel ⟨A', A, pre', .unmove (.two N), post'⟩)
    (hside : ¬ ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
      (Prod.map (Relabelling.between pre pre').crossing id x))
    (ho : DressedStep.HasOuterPoints ⟨A', A, pre', .unmove (.two N), post'⟩)
    {V : D'.Drawing F.link.toPeriodOne} {V' : D.Drawing G.link.toPeriodOne}
    (h₀ : F.toDrawing.IsMatched V pre.crossing pre.circle)
    (h₁ : V'.IsMatched G.toDrawing post.crossing post.circle)
    (hw : (Canon.LinkHomology.MovieStep.unmove (.two M)).IsSweptOut T 0 1 V V')
    {g : _} {c : _} {c' : _} (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c')
    (hcc : DressedStep.Compat ⟨A', A, pre', .unmove (.two N), post'⟩ c c')
    (hg : DressedStep.IsKobMap ⟨A', A, pre', .unmove (.two N), post'⟩
      F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram g)
    (hT : E.toSlab.IsIsotopicRelBoundary T) :
    ∃ v, E.toSlab.IsFormalValue F.toDrawing G.toDrawing v ∧
      g = colourTwist F.toDrawing.isPlanar_ofLinkDiagram hc F.isLeftColouring_leftColour ≫ v ≫
        colourTwist G.toDrawing.isPlanar_ofLinkDiagram hc' G.isLeftColouring_leftColour := by
  obtain ⟨centre, radius, hp, hd⟩ := hw
  obtain ⟨A'', N₂, S, P, hside₂⟩ := M.exists_isPartner N hg.1
    (fun k x e hx => ho k x e ((N.isNewSide_iff x).2 hx)) (DressedStep.stepRel_unmove_inj h) hside
  let pre₂ := Relabelling.between S.inverse pre'.inverse
  have h₂ := (DressedStep.stepRel_unmove_inj h).trans
    (DressedStep.stepRel_move_of_comp (m := .two N) (m₂ := .two N₂) P.stepRel_eq
      (pre := post'.inverse) (post := pre'.inverse) (post₂ := pre₂.inverse) (fun _ => rfl)
      fun _ => rfl).symm
  obtain ⟨N', hf, es, -, he⟩ := M.exists_hasFootprint_of_reading N₂ h₂ hside₂
    (fun k x e hx => not_isNewSide_of_isDrawnOver hd k x e ((M.isNewSide_iff x).2 hx)) P.outer
  obtain ⟨v, ⟨c₁, c₂, hp₁, hs, hp₂⟩, ⟨i₁, i₂, φ, χ, ψ, hφ, hχ, hψ, hv⟩, hE⟩ :=
    isStepValue_unmove_of_unmove hT pre post pre₂ post' h₀ h₁ (m := .two M)
      ⟨centre, radius, hp, hd⟩ (n := .two N') hf
  refine ⟨v, hE, P.unmove _ _ pre' pre₂ post' (fun _ => (S.crossing.apply_symm_apply _).symm)
    (fun _ => (S.circle.apply_symm_apply _).symm) _ _ g v c _ c' _ hc
    F.isLeftColouring_leftColour hc' G.isLeftColouring_leftColour hg ?_ hcc ?_⟩
  · exact ⟨i₁, i₂, φ, χ, ψ, hφ,
      (ReidemeisterTwoData.formal_congr es (fun k B => (he k B).1) i₂ i₁).2 χ hχ, hψ, hv⟩
  · exact ⟨c₁, c₂, hp₁, (ReidemeisterTwoData.compat_congr es (fun k => (he k ∅).2) _ _).1 hs, hp₂⟩

variable {s : MovieStep X Y}

/-- **A Reidemeister step swept out by one of its readings has its twisted value.** -/
theorem hasTwistedValue_of_isSweptOut (hT : E.toSlab.IsIsotopicRelBoundary T)
    (hk : s.kind = .reidemeister)
    (ν : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) (hν : ν.Underlies s)
    (V : ν.source.Drawing F.link.toPeriodOne) (V' : ν.target.Drawing G.link.toPeriodOne)
    (h₀ : F.toDrawing.IsMatched V ν.pre.crossing ν.pre.circle)
    (h₁ : V'.IsMatched G.toDrawing ν.post.crossing ν.post.circle)
    (hw : ν.step.IsSweptOut T 0 1 V V') : s.HasTwistedValue F G E := by
  intro μ g c c' hc hc' hμ ho hcc hg
  rcases isStepValue_or_isAmbiguous ν μ hT hk hν hμ ho V V' h₀ h₁ hw with h | h
  · exact exists_twistedValue_of_isStepValue h μ.isTwistNatural hc hc' hcc hg
  cases h with
  | kink h hs => exact exists_twistedValue_kink h hs h₀ h₁ hw hc hc' hcc hg hT
  | bigon h hside => exact exists_twistedValue_bigon h hside ho h₀ h₁ hw hc hc' hcc hg hT
  | undoneKink h hs => exact exists_twistedValue_undoneKink h hs h₀ h₁ hw hc hc' hcc hg hT
  | undoneBigon h hside =>
    exact exists_twistedValue_undoneBigon h hside ho h₀ h₁ hw hc hc' hcc hg hT

end Knot.MovieStep

end

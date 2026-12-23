import Canon.Bridge.Proofs.BarNatan.BigonReading
import Canon.Bridge.Proofs.BarNatan.DressedTwist
import Canon.Bridge.Proofs.BarNatan.TriangleFootprint

/-!
# The readings of a Reidemeister step that have its value

Let a cobordism be swept out by one reading of a Reidemeister step.  A reading with the footprint
of that one, or the reversed one, is swept out over the same disc, so its map is the value as
well.  Readings of a third move always have such footprints, those of a first or second move
unless they take away another monogon or bigon.

## Main results

* `Knot.MovieStep.isStepValue_of_reading`, `isStepValue_move_of_move`,
  `isStepValue_unmove_of_unmove`, `isStepValue_move_of_unmove`,
  `isStepValue_unmove_of_move`, `isStepValue_or_isAmbiguous`.
-/

noncomputable section

open CategoryTheory

namespace Canon

open LinkHomology

namespace LinkHomology

variable {D D' X Y : LinkDiagram}

/-- An undone move read backwards has the swapped relations. -/
theorem DressedStep.stepRel_unmove_eq_swap (m : ReidemeisterMove D D') (pre : X.Relabelling D')
    (post : D.Relabelling Y) :
    DressedStep.stepRel ⟨D', D, pre, .unmove m, post⟩ =
      (DressedStep.stepRel ⟨D, D', post.inverse, .move m, pre.inverse⟩).swap := by
  simp only [DressedStep.stepRel, StepRel.comp, StepRel.swap, relabelRel, MovieStep.stepRel,
    StepRel.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext a b <;> simp [Function.swap]
  all_goals aesop

/-- An undone move has the relations of another exactly when, read backwards, the moves have the
same ones. -/
theorem DressedStep.stepRel_unmove_inj {E E' : LinkDiagram} {m : ReidemeisterMove D D'}
    {n : ReidemeisterMove E E'} {pre : X.Relabelling D'} {post : D.Relabelling Y}
    {pre' : X.Relabelling E'} {post' : E.Relabelling Y}
    (h : DressedStep.stepRel ⟨D', D, pre, .unmove m, post⟩ =
      DressedStep.stepRel ⟨E', E, pre', .unmove n, post'⟩) :
    DressedStep.stepRel ⟨D, D', post.inverse, .move m, pre.inverse⟩ =
      DressedStep.stepRel ⟨E, E', post'.inverse, .move n, pre'.inverse⟩ := by
  rw [stepRel_unmove_eq_swap, stepRel_unmove_eq_swap] at h
  have := congrArg StepRel.swap h
  exact this

/-- Two dressed first or second moves with one relation between their ends that take away
different monogons or bigons. -/
inductive DressedStep.IsAmbiguous : DressedStep X Y → DressedStep X Y → Prop
  /-- The two lobes of a crossing with two monogons. -/
  | kink {D D' E E' : LinkDiagram} {M : ReidemeisterOneData D D'} {N : ReidemeisterOneData E E'}
      {pre : X.Relabelling D} {post : D'.Relabelling Y} {pre' : X.Relabelling E}
      {post' : E'.Relabelling Y}
      (h : DressedStep.stepRel ⟨D, D', pre, .move (.one M), post⟩ =
        DressedStep.stepRel ⟨E, E', pre', .move (.one N), post'⟩)
      (hs : N.s = M.s + 2) :
      IsAmbiguous ⟨D, D', pre, .move (.one M), post⟩ ⟨E, E', pre', .move (.one N), post'⟩
  /-- Two bigons with the same two corners. -/
  | bigon {D D' E E' : LinkDiagram} {M : ReidemeisterTwoData D D'} {N : ReidemeisterTwoData E E'}
      {pre : X.Relabelling D} {post : D'.Relabelling Y} {pre' : X.Relabelling E}
      {post' : E'.Relabelling Y}
      (h : DressedStep.stepRel ⟨D, D', pre, .move (.two M), post⟩ =
        DressedStep.stepRel ⟨E, E', pre', .move (.two N), post'⟩)
      (hside : ¬ ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
        (Prod.map (LinkDiagram.Relabelling.betweenSources post post').crossing id x)) :
      IsAmbiguous ⟨D, D', pre, .move (.two M), post⟩ ⟨E, E', pre', .move (.two N), post'⟩
  /-- The two lobes, undone. -/
  | undoneKink {D D' E E' : LinkDiagram} {M : ReidemeisterOneData D D'}
      {N : ReidemeisterOneData E E'} {pre : X.Relabelling D'} {post : D.Relabelling Y}
      {pre' : X.Relabelling E'} {post' : E.Relabelling Y}
      (h : DressedStep.stepRel ⟨D', D, pre, .unmove (.one M), post⟩ =
        DressedStep.stepRel ⟨E', E, pre', .unmove (.one N), post'⟩)
      (hs : N.s = M.s + 2) :
      IsAmbiguous ⟨D', D, pre, .unmove (.one M), post⟩ ⟨E', E, pre', .unmove (.one N), post'⟩
  /-- Two bigons, undone. -/
  | undoneBigon {D D' E E' : LinkDiagram} {M : ReidemeisterTwoData D D'}
      {N : ReidemeisterTwoData E E'} {pre : X.Relabelling D'} {post : D.Relabelling Y}
      {pre' : X.Relabelling E'} {post' : E.Relabelling Y}
      (h : DressedStep.stepRel ⟨D', D, pre, .unmove (.two M), post⟩ =
        DressedStep.stepRel ⟨E', E, pre', .unmove (.two N), post'⟩)
      (hside : ¬ ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
        (Prod.map (LinkDiagram.Relabelling.between pre pre').crossing id x)) :
      IsAmbiguous ⟨D', D, pre, .unmove (.two M), post⟩ ⟨E', E, pre', .unmove (.two N), post'⟩

/-- A second move keeps its map and the colourings that agree when its points on the free circles
move along their circles. -/
theorem ReidemeisterTwoData.formal_congr {E E' : LinkDiagram} {N N' : ReidemeisterTwoData E E'}
    (hs : N'.s = N.s)
    (hc : ∀ k (B : Finset (Fin E.numCrossings)), markedCircle (N'.freeCircle k) (N.liftState B) =
      markedCircle (N.freeCircle k) (N.liftState B))
    (hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar)
    (hE' : (VirtualTangleDiagram.ofLinkDiagram E').IsPlanar) :
    (∀ φ, (MovieStep.move (.two N')).IsFormalStepMap ℤ hE hE' φ →
        (MovieStep.move (.two N)).IsFormalStepMap ℤ hE hE' φ) ∧
      ∀ φ, (MovieStep.unmove (.two N')).IsFormalStepMap ℤ hE' hE φ →
        (MovieStep.unmove (.two N)).IsFormalStepMap ℤ hE' hE φ :=
  ⟨fun _ h r B B' => (h r B B').trans (ReidemeisterTwoData.formalEntry_congr hs hc _ _),
    fun _ h r B' B => (h r B' B).trans (ReidemeisterTwoData.retractEntry_congr hs hc _ _)⟩

/-- The number of crossings that a move adds. -/
def ReidemeisterMove.addedCrossings : ReidemeisterMove D D' → ℕ
  | .one _ => 1
  | .two _ => 2
  | .three _ | .mirrorThree _ => 0

theorem ReidemeisterMove.numCrossings_add (m : ReidemeisterMove D D') :
    D.numCrossings + m.addedCrossings = D'.numCrossings := by
  cases m with
  | one M => exact M.numCrossings_eq
  | two M => exact M.numCrossings_eq
  | three M => exact (Nat.add_zero _).trans M.numCrossings_eq
  | mirrorThree M => exact (Nat.add_zero _).trans M.numCrossings_eq

end LinkHomology

end Canon

namespace Knot.MovieStep

open Canon Canon.BarNatan Canon.LinkHomology
open Canon.LinkDiagram (Relabelling)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}

/-- A cobordism swept out by one reading of a Reidemeister move gives the value of every reading
that is drawn over the same discs. -/
theorem isStepValue_of_reading {E : LinkCobordism F.link G.link}
    {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
    (hT : E.toSlab.IsIsotopicRelBoundary T) {D D' : Canon.LinkDiagram}
    (pre : (X.1.toLinkDiagram X.2).Relabelling D) (post : D'.Relabelling (Y.1.toLinkDiagram Y.2))
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (V : D.Drawing F.link.toPeriodOne) (V' : D'.Drawing G.link.toPeriodOne)
    (h₀ : F.toDrawing.IsMatched V pre.crossing pre.circle)
    (h₁ : V'.IsMatched G.toDrawing post.crossing post.circle)
    (N : μ.target.Relabelling D') (hNc : ∀ c, post.crossing (N.crossing c) = μ.post.crossing c)
    (hNk : ∀ k, post.circle (N.circle k) = μ.post.circle k)
    (hw : μ.step.IsSweptOut T 0 1 (V.pullback (LinkDiagram.Relabelling.between pre μ.pre))
      (V'.pullback N)) : IsStepValue μ F G E := by
  refine isStepValue_of_sweptOut hT μ _ _ ⟨fun c b => ?_, fun k => ?_⟩
    ⟨fun c b => ?_, fun k => ?_⟩ hw
  · show V.strand (pre.crossing (μ.pre.crossing.symm (μ.pre.crossing c)), b) = _
    rw [Equiv.symm_apply_apply]
    exact h₀.1 c b
  · show ((V.freeCircle (pre.circle (μ.pre.circle.symm (μ.pre.circle k)))).1 :
      Fin F.link.toPeriodOne.numComponents) = _
    rw [Equiv.symm_apply_apply]
    exact h₀.2 k
  · rw [← hNc]
    exact h₁.1 _ b
  · rw [← hNk]
    exact h₁.2 _

variable {E : LinkCobordism F.link G.link}
  {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
  (hT : E.toSlab.IsIsotopicRelBoundary T) {D D' A A' : Canon.LinkDiagram}
  (pre : (X.1.toLinkDiagram X.2).Relabelling D) (post : D'.Relabelling (Y.1.toLinkDiagram Y.2))
  (pre' : (X.1.toLinkDiagram X.2).Relabelling A) (post' : A'.Relabelling (Y.1.toLinkDiagram Y.2))
  {V : D.Drawing F.link.toPeriodOne} {V' : D'.Drawing G.link.toPeriodOne}
  (h₀ : F.toDrawing.IsMatched V pre.crossing pre.circle)
  (h₁ : V'.IsMatched G.toDrawing post.crossing post.circle)

include hT h₀ h₁

/-- A move with the footprint of the move that sweeps the cobordism out has its value. -/
theorem isStepValue_move_of_move {m : ReidemeisterMove D D'} {n : ReidemeisterMove A A'}
    (hw : (Canon.LinkHomology.MovieStep.move m).IsSweptOut T 0 1 V V')
    (hn : n.HasFootprint m (Relabelling.between pre pre')
      (Relabelling.betweenSources post post')) :
    IsStepValue ⟨A, A', pre', .move n, post'⟩ F G E := by
  obtain ⟨centre, radius, hp, hd⟩ := hw
  exact isStepValue_of_reading hT pre post ⟨A, A', pre', .move n, post'⟩ V V' h₀ h₁
    (Relabelling.betweenSources post post') (Relabelling.crossing_betweenSources post post')
    (Relabelling.circle_betweenSources post post') ⟨centre, radius, hp, hd.transfer hn⟩

/-- An undone move with the footprint of the one that sweeps the cobordism out has its value. -/
theorem isStepValue_unmove_of_unmove {m : ReidemeisterMove D' D} {n : ReidemeisterMove A' A}
    (hw : (Canon.LinkHomology.MovieStep.unmove m).IsSweptOut T 0 1 V V')
    (hn : n.HasFootprint m (Relabelling.betweenSources post post')
      (Relabelling.between pre pre')) :
    IsStepValue ⟨A, A', pre', .unmove n, post'⟩ F G E := by
  obtain ⟨centre, radius, hp, hd⟩ := hw
  exact isStepValue_of_reading hT pre post ⟨A, A', pre', .unmove n, post'⟩ V V' h₀ h₁
    (Relabelling.betweenSources post post') (Relabelling.crossing_betweenSources post post')
    (Relabelling.circle_betweenSources post post') ⟨centre, radius, hp, hd.transfer hn⟩

/-- A move with the reversed footprint of the undone move that sweeps the cobordism out has its
value. -/
theorem isStepValue_move_of_unmove {m : ReidemeisterMove D' D} {n : ReidemeisterMove A A'}
    (hw : (Canon.LinkHomology.MovieStep.unmove m).IsSweptOut T 0 1 V V')
    (hn : n.HasReversedFootprint m (Relabelling.between pre pre')
      (Relabelling.betweenSources post post')) :
    IsStepValue ⟨A, A', pre', .move n, post'⟩ F G E := by
  obtain ⟨centre, radius, hp, hd⟩ := hw
  exact isStepValue_of_reading hT pre post ⟨A, A', pre', .move n, post'⟩ V V' h₀ h₁
    (Relabelling.betweenSources post post') (Relabelling.crossing_betweenSources post post')
    (Relabelling.circle_betweenSources post post') ⟨centre, radius, hp, hd.transfer_reversed hn⟩

/-- An undone move with the reversed footprint of the move that sweeps the cobordism out has its
value. -/
theorem isStepValue_unmove_of_move {m : ReidemeisterMove D D'} {n : ReidemeisterMove A' A}
    (hw : (Canon.LinkHomology.MovieStep.move m).IsSweptOut T 0 1 V V')
    (hn : n.HasReversedFootprint m (Relabelling.betweenSources post post')
      (Relabelling.between pre pre')) :
    IsStepValue ⟨A, A', pre', .unmove n, post'⟩ F G E := by
  obtain ⟨centre, radius, hp, hd⟩ := hw
  exact isStepValue_of_reading hT pre post ⟨A, A', pre', .unmove n, post'⟩ V V' h₀ h₁
    (Relabelling.betweenSources post post') (Relabelling.crossing_betweenSources post post')
    (Relabelling.circle_betweenSources post post') ⟨centre, radius, hp, hd.transfer_reversed hn⟩

omit hT h₀ h₁

/-- **The readings of a Reidemeister step.**  Given one reading that sweeps the cobordism out,
every other reading has the value as its map, or is an ambiguous partner of that one. -/
theorem isStepValue_or_isAmbiguous {s : MovieStep X Y}
    (ν μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (hT : E.toSlab.IsIsotopicRelBoundary T) (hk : s.kind = .reidemeister)
    (hν : ν.Underlies s) (hμ : μ.Underlies s) (ho : μ.HasOuterPoints)
    (V : ν.source.Drawing F.link.toPeriodOne) (V' : ν.target.Drawing G.link.toPeriodOne)
    (h₀ : F.toDrawing.IsMatched V ν.pre.crossing ν.pre.circle)
    (h₁ : V'.IsMatched G.toDrawing ν.post.crossing ν.post.circle)
    (hw : ν.step.IsSweptOut T 0 1 V V') : IsStepValue μ F G E ∨ ν.IsAmbiguous μ := by
  have h := hν.stepRel_eq hμ
  have hkν := hν.1.trans hk
  have hkμ := hμ.1.trans hk
  obtain ⟨D, D', pre, step, post⟩ := ν
  obtain ⟨A, A', pre', step', post'⟩ := μ
  have nX := Fintype.card_congr pre.crossing
  have nX' := Fintype.card_congr pre'.crossing
  have nY := Fintype.card_congr post.crossing
  have nY' := Fintype.card_congr post'.crossing
  simp only [Fintype.card_fin] at nX nX' nY nY'
  have hcX := F.isLeftColouring_leftColour
  have hcY := G.isLeftColouring_leftColour
  cases step with
  | move m =>
    cases step' with
    | move n =>
      have a := m.numCrossings_add
      have b := n.numCrossings_add
      cases m with
      | one M =>
        cases n with
        | one N =>
          rcases M.slot_reading N h with e | e
          · exact .inl (isStepValue_move_of_move hT pre post pre' post' h₀ h₁ hw
              (M.hasFootprint_of_reading N h e))
          · exact .inr (.kink h e)
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
      | two M =>
        cases n with
        | two N =>
          by_cases hside : ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔
              (ReidemeisterMove.two M).IsNewSide
                (Prod.map (Relabelling.betweenSources post post').crossing id x)
          · obtain ⟨centre, radius, hp, hd⟩ := hw
            obtain ⟨N', hf, es, -, hc⟩ := M.exists_hasFootprint_of_reading N h hside
              (fun k x e hx => not_isNewSide_of_isDrawnOver hd k x e ((M.isNewSide_iff x).2 hx))
              (fun k x e hx => ho k x e ((N.isNewSide_iff x).2 hx))
            obtain ⟨g, ⟨c₁, c₂, hp₁, hs, hp₂⟩, ⟨i₁, i₂, φ, χ, ψ, hφ, hχ, hψ, hg⟩, hv⟩ :=
              isStepValue_move_of_move hT pre post pre' post' h₀ h₁ (m := .two M)
                ⟨centre, radius, hp, hd⟩ hf
            exact .inl ⟨g, ⟨c₁, c₂, hp₁,
              (ReidemeisterTwoData.compat_congr es (fun k => (hc k ∅).2) _ _).1 hs, hp₂⟩,
              ⟨i₁, i₂, φ, χ, ψ, hφ,
                (ReidemeisterTwoData.formal_congr es (fun k B => (hc k B).1) i₁ i₂).1 χ hχ, hψ, hg⟩,
              hv⟩
          · exact .inr (.bigon h hside)
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
      | three M =>
        cases n with
        | three N =>
          exact .inl (isStepValue_move_of_move hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_three h (.inl ⟨M, rfl⟩) (.inl ⟨N, rfl⟩)
              F.toDrawing hcX))
        | mirrorThree N =>
          exact .inl (isStepValue_move_of_move hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_three h (.inl ⟨M, rfl⟩) (.inr ⟨N, rfl⟩)
              F.toDrawing hcX))
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
      | mirrorThree M =>
        cases n with
        | three N =>
          exact .inl (isStepValue_move_of_move hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_three h (.inr ⟨M, rfl⟩) (.inl ⟨N, rfl⟩)
              F.toDrawing hcX))
        | mirrorThree N =>
          exact .inl (isStepValue_move_of_move hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_three h (.inr ⟨M, rfl⟩) (.inr ⟨N, rfl⟩)
              F.toDrawing hcX))
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
    | unmove n =>
      have a := m.numCrossings_add
      have b := n.numCrossings_add
      have hm : m.addedCrossings = 0 ∧ n.addedCrossings = 0 := by omega
      refine .inl (isStepValue_unmove_of_move hT pre post pre' post' h₀ h₁ hw
        (ReidemeisterMove.hasReversedFootprint_of_reading_unmove_three h ?_ ?_ G.toDrawing hcY))
      · cases m <;> simp_all [ReidemeisterMove.addedCrossings]
      · cases n <;> simp_all [ReidemeisterMove.addedCrossings]
    | _ => simp [Canon.LinkHomology.MovieStep.codeKind] at hkμ
  | unmove m =>
    cases step' with
    | move n =>
      have a := m.numCrossings_add
      have b := n.numCrossings_add
      have hm : m.addedCrossings = 0 ∧ n.addedCrossings = 0 := by omega
      refine .inl (isStepValue_move_of_unmove hT pre post pre' post' h₀ h₁ hw
        (ReidemeisterMove.hasReversedFootprint_of_reading_three h ?_ ?_ F.toDrawing hcX))
      · cases m <;> simp_all [ReidemeisterMove.addedCrossings]
      · cases n <;> simp_all [ReidemeisterMove.addedCrossings]
    | unmove n =>
      have a := m.numCrossings_add
      have b := n.numCrossings_add
      cases m with
      | one M =>
        cases n with
        | one N =>
          have h' := DressedStep.stepRel_unmove_inj h
          rcases M.slot_reading N h' with e | e
          · exact .inl (isStepValue_unmove_of_unmove hT pre post pre' post' h₀ h₁ hw
              (M.hasFootprint_of_reading N h' e))
          · exact .inr (.undoneKink h e)
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
      | two M =>
        cases n with
        | two N =>
          by_cases hside : ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔
              (ReidemeisterMove.two M).IsNewSide
                (Prod.map (Relabelling.between pre pre').crossing id x)
          · obtain ⟨centre, radius, hp, hd⟩ := hw
            obtain ⟨N', hf, es, -, hc⟩ := M.exists_hasFootprint_of_reading N
              (DressedStep.stepRel_unmove_inj h) hside
              (fun k x e hx => not_isNewSide_of_isDrawnOver hd k x e ((M.isNewSide_iff x).2 hx))
              (fun k x e hx => ho k x e ((N.isNewSide_iff x).2 hx))
            obtain ⟨g, ⟨c₁, c₂, hp₁, hs, hp₂⟩, ⟨i₁, i₂, φ, χ, ψ, hφ, hχ, hψ, hg⟩, hv⟩ :=
              isStepValue_unmove_of_unmove hT pre post pre' post' h₀ h₁ (m := .two M)
                ⟨centre, radius, hp, hd⟩ (n := .two N') hf
            exact .inl ⟨g, ⟨c₁, c₂, hp₁,
              (ReidemeisterTwoData.compat_congr es (fun k => (hc k ∅).2) _ _).1 hs, hp₂⟩,
              ⟨i₁, i₂, φ, χ, ψ, hφ,
                (ReidemeisterTwoData.formal_congr es (fun k B => (hc k B).1) i₂ i₁).2 χ hχ, hψ, hg⟩,
              hv⟩
          · exact .inr (.undoneBigon h hside)
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
      | three M =>
        cases n with
        | three N =>
          exact .inl (isStepValue_unmove_of_unmove hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_unmove_three h (.inl ⟨M, rfl⟩) (.inl ⟨N, rfl⟩)
              G.toDrawing hcY))
        | mirrorThree N =>
          exact .inl (isStepValue_unmove_of_unmove hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_unmove_three h (.inl ⟨M, rfl⟩) (.inr ⟨N, rfl⟩)
              G.toDrawing hcY))
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
      | mirrorThree M =>
        cases n with
        | three N =>
          exact .inl (isStepValue_unmove_of_unmove hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_unmove_three h (.inr ⟨M, rfl⟩) (.inl ⟨N, rfl⟩)
              G.toDrawing hcY))
        | mirrorThree N =>
          exact .inl (isStepValue_unmove_of_unmove hT pre post pre' post' h₀ h₁ hw
            (ReidemeisterMove.hasFootprint_of_reading_unmove_three h (.inr ⟨M, rfl⟩) (.inr ⟨N, rfl⟩)
              G.toDrawing hcY))
        | _ => simp only [ReidemeisterMove.addedCrossings] at a b; omega
    | _ => simp [Canon.LinkHomology.MovieStep.codeKind] at hkμ
  | _ => simp [Canon.LinkHomology.MovieStep.codeKind] at hkν

end Knot.MovieStep

end

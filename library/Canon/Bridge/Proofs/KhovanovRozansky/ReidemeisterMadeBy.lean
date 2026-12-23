import Canon.Bridge.Proofs.BarNatan.BigonSides
import Canon.Bridge.Proofs.KhovanovRozansky.ReidemeisterInside
import Canon.Bridge.Proofs.Knot.Movie.ReidemeisterTracks

/-!
# Matchings of Reidemeister moves

A matching made by a Reidemeister move or its inverse, dressed and translated, is made by every
step that has the relations of the dressed move away from the triangle and related darts only
along related crossings.

## Main results

* `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_of_follows`;
* `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching_reidemeister`.
-/

noncomputable section

open MvPolynomial

namespace Canon

open LinkHomology

namespace LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' S T : LinkDiagram} (pre : D.Relabelling S) (post : T.Relabelling D')
  (K : DiagramMatching S T)

/-- Dressing keeps the arcs inside the first diagram. -/
theorem HasOnlyArcs.dress {k : ℕ} (h : K.HasOnlyArcs k) :
    (DiagramMatching.dress pre post K).HasOnlyArcs k :=
  ⟨(card_dress pre post K).1.trans h.1, (card_dress pre post K).2.1.trans h.2.1,
    (card_dress pre post K).2.2.trans h.2.2⟩

/-- Dressing keeps the arcs inside the second diagram. -/
theorem HasOnlyArcs.dress_symm {k : ℕ} (h : K.symm.HasOnlyArcs k) :
    (DiagramMatching.dress pre post K).symm.HasOnlyArcs k :=
  ⟨(card_dress_symm pre post K).1.trans h.1, (card_dress_symm pre post K).2.1.trans h.2.1,
    (card_dress_symm pre post K).2.2.trans h.2.2⟩

/-- Dressing keeps the shape of a Reidemeister move. -/
theorem HasMoveShape.dress (h : K.HasMoveShape) :
    (DiagramMatching.dress pre post K).HasMoveShape := by
  rcases h with ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  exacts [.inl ⟨HasFace.dress pre post K h₁, HasFace.dress_symm pre post K h₂⟩,
    .inr ⟨k, hk, .inl ⟨HasOnlyArcs.dress pre post K h₁, HasFace.dress_symm pre post K h₂⟩⟩,
    .inr ⟨k, hk, .inr ⟨HasFace.dress pre post K h₁, HasOnlyArcs.dress_symm pre post K h₂⟩⟩]

end LinkHomology.KhovanovRozansky.DiagramMatching

namespace Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (LinkMarking DiagramMatching relabelMark)
open _root_.KhovanovRozansky (DiscMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}

/-- A translated matching whose inside has the shape of a Reidemeister move has that shape. -/
theorem hasShape_discMatching {m : _root_.KhovanovRozansky.LinkMarking X}
    {m' : _root_.KhovanovRozansky.LinkMarking Y}
    {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
    {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
    {h₁ h₂ h₃ h₄ h₅}
    (h : DiagramMatching.HasMoveShape (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩) :
    (discMatching m m' σ τ α).HasShape .reidemeister := by
  rcases h with ⟨hf, hf'⟩ | ⟨k, hk, ⟨ha, hf⟩ | ⟨hf, ha⟩⟩
  · exact .inl ⟨boundsFace_discMatching hf, boundsFace_symm_discMatching hf'⟩
  · exact .inr ⟨k, hk, .inl ⟨hasInside_discMatching_iff.2 ha, boundsFace_symm_discMatching hf⟩⟩
  · refine .inr ⟨k, hk, .inr ⟨boundsFace_discMatching hf, ?_⟩⟩
    exact (congrArg (fun L : DiscMatching Y X => L.HasInside 0 k 0)
      (symm_discMatching (σ := σ) (τ := τ) (α := α))).mpr (hasInside_discMatching_iff.2 ha)

/-- A matching that follows a step, dressed and translated, is made by every Reidemeister step
with the relations of the dressed one off the triangle. -/
theorem isMadeBy_discMatching_of_follows
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
    (hμ : μ.UnderliesOffTriangle s) (hk : s.kind = .reidemeister)
    {L₀ : DiagramMatching μ.source μ.target}
    (hbd : L₀.HasDistinctBoundary ∧ L₀.symm.HasDistinctBoundary)
    (hcross : ∀ c c', c' ∈ L₀.crossings c →
      μ.step.stepRel.crossing c c' ∧ ¬ μ.step.IsTriangleCrossing c)
    (hplace : L₀.PlacesFollow μ.step.stepRel) (htri : L₀.TriangleFollows μ.step.stepRel)
    (hshape : L₀.HasMoveShape) {m : _root_.KhovanovRozansky.LinkMarking X}
    {m' : _root_.KhovanovRozansky.LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅}
    (h : DiagramMatching.dress μ.pre μ.post L₀ =
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩) :
    (discMatching m m' σ τ α).IsMadeBy s := by
  obtain ⟨S, T, pre, step, post⟩ := μ
  obtain ⟨-, hsub, hsup, hloop, hld, hdl⟩ := hμ
  dsimp only at h
  have hbd₀ := hbd.1.dress pre post L₀
  have hbd₁ := hbd.2.dress_symm pre post L₀
  have hshape₀ := hshape.dress pre post L₀
  have hdart : ∀ c c', c' ∈ (DiagramMatching.dress pre post L₀).crossings c → ∀ k : Fin 4,
      s.dart (X.1.slotDart X.2 (c, k)) (Y.1.slotDart Y.2 (c', k)) := by
    intro c c' hc k
    obtain ⟨d, hd, rfl⟩ := (DiagramMatching.mem_crossings_dress pre post L₀ c c').1 hc
    refine hsup (c, k) (post.crossing d, k)
      ((DressedStep.stepRel_crossing_iff_symm _ _ _).2 ?_) rfl (.inl (hcross _ _ hd).2)
    exact (congrArg (step.stepRel.crossing (pre.crossing c))
      (post.crossing.symm_apply_apply d)).mpr (hcross _ _ hd).1
  have hplace₀ : ∀ u u', u' ∈ (DiagramMatching.dress pre post L₀).marks u →
      DiscMatching.LocationFollows s
        (Sum.map (fun y => X.1.slotDart X.2 y.1) id
          (LinkMarking.toMark (DiagramMatching.dress pre post L₀).marking u))
        (Sum.map (fun y => Y.1.slotDart Y.2 y.1) id
          (LinkMarking.toMark (DiagramMatching.dress pre post L₀).marking' u')) := by
    intro u u' hu
    obtain ⟨v, rfl⟩ := (DiagramMatching.preRelabelling pre L₀).mark.surjective u
    obtain ⟨v', rfl⟩ := (DiagramMatching.postRelabelling post L₀).mark.surjective u'
    obtain ⟨hff, hfy, hyg⟩ :=
      hplace v v' ((DiagramMatching.mem_marks_dress pre post L₀ v v').1 hu)
    rw [DiagramMatching.toMark_preRelabelling, DiagramMatching.toMark_postRelabelling]
    revert hff hfy hyg
    generalize L₀.marking.toMark v = z
    generalize L₀.marking'.toMark v' = z'
    intro hff hfy hyg
    rcases z with y | f <;> rcases z' with y' | g
    · trivial
    · refine .inl ((hdl (pre.crossing.symm y.1.1, y.1.2) (post.circle g)).2
        ((DressedStep.stepRel_slotCircle_iff_symm _ _ _).2 ?_))
      show step.stepRel.slotCircle (pre.crossing (pre.crossing.symm y.1.1), y.1.2)
        (post.circle.symm (post.circle g))
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact hyg y g rfl rfl
    · refine .inl ((hld (pre.circle.symm f) (post.crossing y'.1.1, y'.1.2)).2
        ((DressedStep.stepRel_circleSlot_iff_symm _ _ _).2 ?_))
      show step.stepRel.circleSlot (pre.circle (pre.circle.symm f))
        (post.crossing.symm (post.crossing y'.1.1), y'.1.2)
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact hfy f y' rfl rfl
    · refine .inl ((hloop (pre.circle.symm f) (post.circle g)).2
        ((DressedStep.stepRel_circle_iff_symm _ _ _).2 ?_))
      show step.stepRel.circle (pre.circle (pre.circle.symm f)) (post.circle.symm (post.circle g))
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact hff f g rfl rfl
  have htri₀ : ∀ x u, (DiagramMatching.dress pre post L₀).crossings x.1 = none →
      (DiagramMatching.dress pre post L₀).marking.slotVariable x = MvPolynomial.X u →
      (DiagramMatching.dress pre post L₀).marks u ≠ none →
      (DiagramMatching.dress pre post L₀).crossings
        ((X.1.toLinkDiagram X.2).edge ((X.1.toLinkDiagram X.2).opposite x)).1 = none →
      ∀ w, (DiagramMatching.dress pre post L₀).marking.slotVariable
          ((X.1.toLinkDiagram X.2).opposite x) = MvPolynomial.X w →
        (DiagramMatching.dress pre post L₀).marks w = none →
      ∀ y, s.dart (X.1.slotDart X.2
          ((X.1.toLinkDiagram X.2).edge ((X.1.toLinkDiagram X.2).opposite x)))
          (Y.1.slotDart Y.2 y) →
      ∀ u', (DiagramMatching.dress pre post L₀).marking'.slotVariable y = MvPolynomial.X u' →
        u' ∈ (DiagramMatching.dress pre post L₀).marks u := by
    intro x u hx hu hum he w hw hwm y hy u' hu'
    obtain ⟨hrel, hslot⟩ := hsub _ y hy
    replace hrel := (DressedStep.stepRel_crossing_iff_symm _ _ _).1 hrel
    obtain ⟨u₀, rfl⟩ := (DiagramMatching.preRelabelling pre L₀).mark.surjective u
    obtain ⟨w₀, rfl⟩ := (DiagramMatching.preRelabelling pre L₀).mark.surjective w
    obtain ⟨v₀, rfl⟩ := (DiagramMatching.postRelabelling post L₀).mark.surjective u'
    obtain ⟨x, rfl⟩ : ∃ z, (pre.crossing.symm z.1, z.2) = x :=
      ⟨(pre.crossing x.1, x.2), Prod.ext (pre.crossing.symm_apply_apply _) rfl⟩
    obtain ⟨y, rfl⟩ : ∃ z, (post.crossing z.1, z.2) = y :=
      ⟨(post.crossing.symm y.1, y.2), Prod.ext (post.crossing.apply_symm_apply _) rfl⟩
    have back : ∀ z v,
        (DiagramMatching.dress pre post L₀).marking.slotVariable (pre.crossing.symm z.1, z.2) =
          MvPolynomial.X ((DiagramMatching.preRelabelling pre L₀).mark v) →
        L₀.marking.slotVariable z = MvPolynomial.X v := fun z v hz => by
      obtain ⟨v₁, hv₁⟩ := L₀.marking.exists_endVariable_eq (.inl z)
      obtain rfl := (DiagramMatching.preRelabelling pre L₀).mark.injective
        (MvPolynomial.X_injective
          ((DiagramMatching.slotVariable_dress pre post L₀ hv₁).symm.trans hz))
      exact hv₁
    obtain ⟨v₁, hv₁⟩ := L₀.marking'.exists_endVariable_eq (.inl y)
    obtain rfl := (DiagramMatching.postRelabelling post L₀).mark.injective
      (MvPolynomial.X_injective
        ((DiagramMatching.slotVariable_dress' pre post L₀ hv₁).symm.trans hu'))
    have hedge : Prod.map pre.crossing id
        ((X.1.toLinkDiagram X.2).edge
          ((X.1.toLinkDiagram X.2).opposite (pre.crossing.symm x.1, x.2))) =
        S.edge (S.opposite x) := by
      rw [pre.edge_eq]
      exact congrArg S.edge (Prod.ext (pre.crossing.apply_symm_apply _) rfl)
    have hfst := congrArg Prod.fst hedge
    simp only [Prod.map_fst] at hfst
    refine (DiagramMatching.mem_marks_dress pre post L₀ u₀ v₁).2 (htri x u₀ ?_
      (back x u₀ hu) (mt (DiagramMatching.dress_marks_eq_none pre post L₀ u₀).2 hum) ?_
      w₀ (back (S.opposite x) w₀ hw)
      ((DiagramMatching.dress_marks_eq_none pre post L₀ w₀).1 hwm) y.1 ?_ v₁ ?_)
    · have := (DiagramMatching.dress_crossings_eq_none pre post L₀ _).1 hx
      rwa [Equiv.apply_symm_apply] at this
    · rw [← hfst]
      exact (DiagramMatching.dress_crossings_eq_none pre post L₀ _).1 he
    · have hrel' : step.stepRel.crossing (pre.crossing _)
          (post.crossing.symm (post.crossing y.1)) := hrel
      rw [Equiv.symm_apply_apply, hfst] at hrel'
      exact hrel'
    · have h2 : (S.edge (S.opposite x)).2 = y.2 :=
        (congrArg Prod.snd hedge).symm.trans hslot.symm
      rw [h2]
      exact hv₁
  rw [h] at hbd₀ hbd₁ hdart hplace₀ htri₀ hshape₀
  refine isMadeBy_discMatching rfl hbd₀ hbd₁ hdart hplace₀ (fun d hd hum he hwm a' ha' => ?_) ?_
  · obtain ⟨x, rfl⟩ := (X.1.slotDart X.2).surjective d
    obtain ⟨y, rfl⟩ := (Y.1.slotDart Y.2).surjective a'
    rw [← X.1.slotDart_opposite X.2] at he hwm ha'
    have e := X.1.slotDart_toLinkDiagram_edge X.2 ((X.1.toLinkDiagram X.2).opposite x)
    replace he := (congrArg (fun d : X.1.Dart => σ d.1) e).trans he
    replace ha' := (congrArg (fun d => s.dart d (Y.1.slotDart Y.2 y)) e).mpr ha'
    exact mem_markMatching.2 (htri₀ x _ hd (markAt_slotDart m x) (mt markMatching_eq_none.2 hum)
      he _ (markAt_slotDart m _) (markMatching_eq_none.1 hwm) y ha' _ (markAt_slotDart m' y))
  · rw [hk]
    exact hasShape_discMatching hshape₀

/-- The translated dressed matching of a Reidemeister move, or of its inverse, is made by every
step that it underlies off the triangle. -/
theorem isMadeBy_discMatching_reidemeister
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
    (hμ : μ.UnderliesOffTriangle s) (hk : s.kind = .reidemeister) (hout : μ.HasOuterPoints)
    {L₀ : DiagramMatching μ.source μ.target} (hL₀ : L₀.IsMadeBy μ.step)
    {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}
    {h₁ h₂ σ τ α h₃ h₄ h₅}
    (h : DiagramMatching.dress μ.pre μ.post L₀ =
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩) :
    (discMatching m m' σ τ α).IsMadeBy s := by
  obtain ⟨S, T, pre, step, post⟩ := μ
  have hkind : step.codeKind = .reidemeister := hμ.1.trans hk
  cases step with
  | move M =>
    obtain ⟨hbd, hcross, hplace, htri, -, hshape⟩ :=
      DiagramMatching.IsMove.followsMove (m := M) hL₀ (by
        cases M
        all_goals
          intro N e
          cases e
        exact hout)
    exact isMadeBy_discMatching_of_follows hμ hk hbd
      (fun c c' hc => ⟨(hcross c c' hc).1, (hcross c c' hc).2.1⟩) hplace htri hshape h
  | unmove M =>
    obtain ⟨hbd, hcross, hplace, -, htri, hshape⟩ :=
      DiagramMatching.IsMove.followsMove (m := M) (L := L₀.symm) hL₀ (by
        cases M
        all_goals
          intro N e
          cases e
        exact hout)
    exact isMadeBy_discMatching_of_follows hμ hk hbd.symm
      (fun c c' hc =>
        have hc' := hcross c' c ((PEquiv.mem_iff_mem L₀.crossings).2 hc)
        ⟨hc'.1, fun ⟨a, ha, hr⟩ => hc'.2.2 a ha hr⟩)
      hplace.symm htri hshape.symm h
  | relabel _ => exact Knot.MoveKind.noConfusion hkind
  | birth _ => exact Knot.MoveKind.noConfusion hkind
  | death _ => exact Knot.MoveKind.noConfusion hkind
  | saddle _ _ => exact Knot.MoveKind.noConfusion hkind

end Bridge.KhovanovRozansky

end Canon

end

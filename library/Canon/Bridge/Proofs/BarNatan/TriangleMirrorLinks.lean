/-
The links of a third move of the second configuration on the codes of the records.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleNamed
import Canon.Bridge.Proofs.BarNatan.TriangleEquation

/-!
# Links of a third move between mirror images

The links of a third move of the second configuration live on the mirror images of the renumbered
codes.  Turned upside down and pulled back to the codes of the records they are the graphs of the
tables of `TriangleTables`, read backwards, and these graphs cut down to the points off the small
circle; a circle of a mirror image at the complementary state is that of the point below.

## Main results

* `Canon.LinkDiagram.SlidTriangle.markedCircle_mirror_iff`: the circles;
* `Canon.LinkDiagram.pulledLink_mirror_cut`: the links through the circles of another state,
  for any map of points;
* `Canon.LinkDiagram.SlidTriangle.point_mirror_bigonPoint`, `point_mirror_crossingB`,
  `point_mirror_isotopyPoint`: the points of the move read on the codes;
* `BarNatan.OrientedPlanarArcCode.framePre`, `framePost`: the relabellings at a named triangle.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Canon.LinkHomology
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf closedCircleOf_eq_iff)

namespace Canon.LinkDiagram

variable {D D' S S' : LinkDiagram}

/-- Renamed points share a marked circle exactly when the points do. -/
theorem Relabelling.markedCircle_iff (M : D.Relabelling S) (B : Finset (Fin D.numCrossings))
    (p q : MarkedPoint D.toUnorientedDiagram) :
    markedCircle (M.point p) (B.image M.crossing) = markedCircle (M.point q) (B.image M.crossing) ↔
      markedCircle p B = markedCircle q B := by
  have h := M.slotMatch.circleOf_point_iff B p q
  rw [show M.slotMatch.stateEquiv B = B.image M.crossing from by
    simp [SlotMatch.stateEquiv, LinkDiagram.Relabelling.slotMatch, Finset.map_eq_image],
    slotMatch_point] at h
  exact h

/-- Circles of the mirror image of a renamed code at the complement of a renamed state. -/
theorem Relabelling.markedCircle_mirror_iff (M : D.Relabelling S)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) (B : Finset (Fin D.numCrossings))
    (p q : MarkedPoint S.mirror.toUnorientedDiagram) :
    markedCircle p ((B.image M.crossing)ᶜ : Finset (Fin S.numCrossings)) =
        markedCircle q ((B.image M.crossing)ᶜ : Finset (Fin S.numCrossings)) ↔
      closedCircleOf hD B (M.inverse.point (mirrorPoint S p)) =
        closedCircleOf hD B (M.inverse.point (mirrorPoint S q)) := by
  refine (ReidemeisterOneData.markedCircle_mirrorPoint_iff S _ p q).symm.trans ?_
  refine Iff.trans ?_ (closedCircleOf_eq_iff hD _ _).symm
  conv_lhs => rw [← M.point_point_inverse (mirrorPoint S p),
    ← M.point_point_inverse (mirrorPoint S q)]
  exact M.markedCircle_iff B _ _

/-- Links between mirror images turned upside down and pulled back, given on the points below. -/
theorem pulledLink_mirror_of_iff (pre : D.Relabelling S) (post : S'.Relabelling D')
    {R : MarkedPoint S.mirror.toUnorientedDiagram → MarkedPoint S'.mirror.toUnorientedDiagram →
      Prop}
    {P : MarkedPoint D'.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop}
    (hR : ∀ p q, R p q ↔ P (post.point (mirrorPoint S' q)) (pre.inverse.point (mirrorPoint S p))) :
    pulledLink post.inverse pre.inverse ((mirrorLinks (some R)).map flip) = some P := by
  refine congrArg some (funext fun y => funext fun x => propext ⟨?_, fun h => ?_⟩)
  · rintro ⟨_, ⟨p, q, h, rfl, hq⟩, rfl⟩
    have h' := (hR p q).1 h
    rw [hq, post.point_point_inverse] at h'
    exact h'
  · obtain ⟨p, hp⟩ := (mirrorPointEquiv S).surjective (pre.point x)
    obtain ⟨q, hq⟩ := (mirrorPointEquiv S').surjective (post.inverse.point y)
    have hp' : mirrorPoint S p = pre.point x := hp
    have hq' : mirrorPoint S' q = post.inverse.point y := hq
    refine ⟨_, ⟨p, q, (hR p q).2 ?_, hp', hq'⟩, (pre.point_inverse_point x).symm⟩
    rw [hp', hq', post.point_point_inverse, pre.point_inverse_point]
    exact h

/-- Links through the circles of one state, off one circle of another, turned upside down and
pulled back. -/
theorem pulledLink_mirror_cut (pre : D.Relabelling S) (post : S'.Relabelling D')
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    {B : MarkedPoint S.mirror.toUnorientedDiagram → MarkedPoint S'.mirror.toUnorientedDiagram}
    {F : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hB : ∀ p, post.point (mirrorPoint S' (B p)) = F (pre.inverse.point (mirrorPoint S p)))
    {z : MarkedPoint S'.mirror.toUnorientedDiagram} {z₀ : MarkedPoint D'.toUnorientedDiagram}
    (hz : post.point (mirrorPoint S' z) = z₀) (V U : Finset (Fin D'.numCrossings))
    {V' U' : Finset (Fin S'.numCrossings)} (hV : V' = (V.image post.inverse.crossing)ᶜ)
    (hU : U' = (U.image post.inverse.crossing)ᶜ) :
    pulledLink post.inverse pre.inverse ((mirrorLinks (D := S) (D' := S') (some fun p q =>
        markedCircle (B p) V' = markedCircle q V' ∧
          markedCircle q U' ≠ markedCircle z U')).map flip) =
      some (Function.swap fun p q => closedCircleOf hD' V (F p) = closedCircleOf hD' V q ∧
        closedCircleOf hD' U q ≠ closedCircleOf hD' U z₀) := by
  subst hV hU hz
  refine pulledLink_mirror_of_iff pre post fun p q => ?_
  show _ ↔ _ ∧ _
  rw [← hB]
  exact and_congr (post.inverse.markedCircle_mirror_iff hD' V _ _)
    (not_congr (post.inverse.markedCircle_mirror_iff hD' U _ _))

/-- A point of a mirror image is known by the renamed point below it. -/
theorem Relabelling.point_mirrorPoint_eq_iff (M : S.Relabelling D)
    (p q : MarkedPoint S.mirror.toUnorientedDiagram) :
    M.point (mirrorPoint S p) = M.point (mirrorPoint S q) ↔ p = q :=
  (Function.LeftInverse.injective M.point_inverse_point).eq_iff.trans
    (mirrorPointEquiv S).injective.eq_iff

namespace SlidTriangle

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (T : D.SlidTriangle (D.edgeAlong e))
  (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
  (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)
  (hmirror : (T.mirrorTriangle hsign).StartsStandard)

/-- The data of the dressed third move of the second configuration. -/
abbrev mirrorThreeData : ReidemeisterThreeData (D.renumber σ).mirror
    (D'.renumber (slidNumbering σ h3 (e := e))).mirror :=
  (T.mirrorTriangle hsign).standardData hmirror (D.renumberRelabelling σ).mirror
    (slidRenumber π σ h3).mirror rfl h3 hσ (slidNumbering_apply σ h3) π
    (fun c => congrArg (! ·) (hsign c))

theorem point_slidPost_mirror (p : MarkedPoint D'.mirror.toUnorientedDiagram) :
    (slidPost π σ h3 (e := e)).point
        (mirrorPoint (D'.renumber (slidNumbering σ h3 (e := e)))
          ((slidRenumber π σ h3).mirror.point p)) = mirrorPoint D' p := by
  rw [mirrorPoint_point]
  rcases mirrorPoint D' p with ⟨k, v⟩ | k
  · exact congrArg (fun z => Sum.inl (z, v))
      ((slidNumbering σ h3 (e := e)).symm_apply_apply k)
  · exact congrArg Sum.inr (π.apply_symm_apply k)

theorem point_renumber_mirror (p : MarkedPoint D.mirror.toUnorientedDiagram) :
    (D.renumberRelabelling σ).inverse.point
        (mirrorPoint (D.renumber σ) ((D.renumberRelabelling σ).mirror.point p)) =
      mirrorPoint D p := by
  rw [mirrorPoint_point, Relabelling.point_inverse_point]

/-- The slot of the mirror image at a slot. -/
abbrev mirrorImageSlot (D : LinkDiagram) :
    Fin D.numCrossings × Fin 4 → Fin D.mirror.numCrossings × Fin 4 :=
  turnSlot (D := D) (X := D.mirror) (Equiv.refl _) fun d => -D.mirrorShift d

include hsign in
/-- A slide and a table of slots between mirror images, read below. -/
theorem mirrorPoint_slide {f : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    {g : Fin D.mirror.numCrossings × Fin 4 → Fin D.mirror.numCrossings × Fin 4}
    (hfg : ∀ y, g (mirrorImageSlot D y) =
      mirrorImageSlot D (f y))
    (p : MarkedPoint D.mirror.toUnorientedDiagram) :
    mirrorPoint D' (Sum.map (fun x => Prod.map e id (g x)) π p) =
      Sum.map (fun y => Prod.map e id (f y)) π (mirrorPoint D p) := by
  rcases p with x | k
  · obtain ⟨y, rfl⟩ : ∃ y : Fin D.numCrossings × Fin 4, (y.1, y.2 + -D.mirrorShift y.1) = x :=
      ⟨(x.1, x.2 + D.mirrorShift x.1), Prod.ext rfl (add_neg_cancel_right _ _)⟩
    have hk : ∀ d, D'.mirrorShift (e d) = D.mirrorShift d := fun d => by
      simp [mirrorShift, hsign]
    have back : ∀ {A : LinkDiagram} (z : Fin A.numCrossings × Fin 4),
        mirrorPoint A (.inl (z.1, z.2 + -A.mirrorShift z.1)) = .inl z := fun {A} z =>
      congrArg Sum.inl (Prod.ext rfl (neg_add_cancel_right _ _))
    rw [back y]
    refine Eq.trans ?_ (back (Prod.map e id (f y)))
    refine congrArg (fun z => mirrorPoint D' (.inl z)) ?_
    refine (congrArg (Prod.map e id) (hfg y)).trans ?_
    exact Prod.ext rfl (congrArg (fun v => (f y).2 + -v) (hk _).symm)
  · rfl

theorem edge_turn (z : Fin D.numCrossings × Fin 4) :
    D.mirror.edge (mirrorImageSlot D z) =
      mirrorImageSlot D (D.edge z) := by
  simp only [mirrorImageSlot, turnSlot, ← sub_eq_add_neg]
  exact D.mirror_edge_sub z

/-- The points at the smoothing with the bigon, below. -/
theorem point_mirror_bigonPoint (p : MarkedPoint (D.renumber σ).mirror.toUnorientedDiagram) :
    (slidPost π σ h3 (e := e)).point (mirrorPoint (D'.renumber (slidNumbering σ h3 (e := e)))
        ((T.mirrorThreeData π hsign σ h3 hσ hmirror).bigonPoint p)) =
      Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.bigonSlot x))) π
        ((D.renumberRelabelling σ).inverse.point (mirrorPoint (D.renumber σ) p)) := by
  obtain ⟨q, rfl⟩ : ∃ q, (D.renumberRelabelling σ).mirror.point q = p :=
    ⟨_, Relabelling.point_point_inverse _ p⟩
  rw [point_renumber_mirror]
  have key := (T.mirrorTriangle hsign).bigonPoint_standardData hmirror
    (D.renumberRelabelling σ).mirror (slidRenumber π σ h3).mirror rfl h3 hσ
    (slidNumbering_apply σ h3) π (fun c => congrArg (! ·) (hsign c))
    (fun k => congrArg _ (π.symm_apply_apply k).symm) q
  rw [show (T.mirrorThreeData π hsign σ h3 hσ hmirror).bigonPoint
    ((D.renumberRelabelling σ).mirror.point q) = _ from key]
  refine (point_slidPost_mirror π σ h3 _).trans (mirrorPoint_slide
    (f := fun z => D.slideMove T.leave (T.bigonSlot z))
    (g := fun z => D.mirror.slideMove (T.mirrorTriangle hsign).leave
      ((T.mirrorTriangle hsign).bigonSlot z)) π hsign (fun y => ?_) q)
  refine (congrArg (D.mirror.slideMove (T.mirrorTriangle hsign).leave)
    (T.bigonSlot_turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) edge_turn
      (T.mirrorTriangle hsign) (fun _ => rfl) rfl y)).trans ?_
  exact T.slideMove_turnSlot (X := D.mirror) (Equiv.refl _)
    (fun d => -D.mirrorShift d) edge_turn _

/-- The points where the last corner has the smoothing `1`, below. -/
theorem point_mirror_isotopyPoint (p : MarkedPoint (D.renumber σ).mirror.toUnorientedDiagram) :
    (slidPost π σ h3 (e := e)).point (mirrorPoint (D'.renumber (slidNumbering σ h3 (e := e)))
        ((T.mirrorThreeData π hsign σ h3 hσ hmirror).isotopyPoint p)) =
      Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.isotopySlot x))) π
        ((D.renumberRelabelling σ).inverse.point (mirrorPoint (D.renumber σ) p)) := by
  obtain ⟨q, rfl⟩ : ∃ q, (D.renumberRelabelling σ).mirror.point q = p :=
    ⟨_, Relabelling.point_point_inverse _ p⟩
  rw [point_renumber_mirror]
  have key := (T.mirrorTriangle hsign).isotopyPoint_standardData hmirror
    (D.renumberRelabelling σ).mirror (slidRenumber π σ h3).mirror rfl h3 hσ
    (slidNumbering_apply σ h3) π (fun c => congrArg (! ·) (hsign c))
    (fun k => congrArg _ (π.symm_apply_apply k).symm) q
  rw [show (T.mirrorThreeData π hsign σ h3 hσ hmirror).isotopyPoint
    ((D.renumberRelabelling σ).mirror.point q) = _ from key]
  refine (point_slidPost_mirror π σ h3 _).trans (mirrorPoint_slide
    (f := fun z => D.slideMove T.leave (T.isotopySlot z))
    (g := fun z => D.mirror.slideMove (T.mirrorTriangle hsign).leave
      ((T.mirrorTriangle hsign).isotopySlot z)) π hsign (fun y => ?_) q)
  refine (congrArg (D.mirror.slideMove (T.mirrorTriangle hsign).leave)
    (T.isotopySlot_turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) edge_turn
      (T.mirrorTriangle hsign) (fun _ => rfl) rfl y)).trans ?_
  exact T.slideMove_turnSlot (X := D.mirror) (Equiv.refl _)
    (fun d => -D.mirrorShift d) edge_turn _

/-- The end of the first side, below. -/
theorem point_mirror_crossingB :
    let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
    (D.renumberRelabelling σ).inverse.point
        (mirrorPoint (D.renumber σ) (.inl (M.crossingB, M.t))) = .inl (D.edge (T.leave 0)) ∧
      (slidPost π σ h3 (e := e)).point (mirrorPoint (D'.renumber (slidNumbering σ h3 (e := e)))
          (M.slidPoint (.inl (M.crossingB, M.t)))) =
        .inl (Prod.map e id (D.slideMove T.leave (D.edge (T.leave 0)))) := by
  have hq : mirrorPoint D (.inl (D.mirror.edge ((T.mirrorTriangle hsign).leave 0))) =
      .inl (D.edge (T.leave 0)) := by
    rw [show (T.mirrorTriangle hsign).leave 0 =
      mirrorImageSlot D (T.leave 0) from rfl,
      edge_turn]
    exact congrArg Sum.inl (Prod.ext rfl (neg_add_cancel_right _ _))
  have h₁ := (named_standardData (T.mirrorTriangle hsign) hmirror
    (D.renumberRelabelling σ).mirror (slidRenumber π σ h3).mirror rfl h3 hσ
    (slidNumbering_apply σ h3) π (fun c => congrArg (! ·) (hsign c))).2.1
  have h₂ := (T.mirrorTriangle hsign).slidPoint_crossingB_standardData hmirror
    (D.renumberRelabelling σ).mirror (slidRenumber π σ h3).mirror rfl h3 hσ
    (slidNumbering_apply σ h3) π (fun c => congrArg (! ·) (hsign c))
  dsimp only at h₁ h₂ ⊢
  constructor
  · rw [h₁]
    exact (point_renumber_mirror σ (.inl _)).trans hq
  · rw [h₂]
    refine (point_slidPost_mirror π σ h3 _).trans ?_
    refine (mirrorPoint_slide (g := D.mirror.slideMove (T.mirrorTriangle hsign).leave) π hsign
      (fun y => T.slideMove_turnSlot (X := D.mirror) (Equiv.refl _)
    (fun d => -D.mirrorShift d) edge_turn y) (.inl _)).trans ?_
    exact congrArg (Sum.map _ π) hq

end SlidTriangle

end Canon.LinkDiagram

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram Canon.LinkDiagram
open OrientedTangleDiagram (triangle triangle' frameEnd bigonDart isotopyDart triangleFlip
  triangleTransfer)

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1))
    (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')
  (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
  (hmirror : ((frameTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard)

/-- The code after the move, renumbered. -/
abbrev frameTarget : Canon.LinkDiagram :=
  (secondRecord D T J' ν' hJ').linkCode.renumber
    (SlidTriangle.slidNumbering (D := (firstRecord D T J ν hJ).linkCode)
      (D' := (secondRecord D T J' ν' hJ').linkCode) σ h3
      (e := triangleCrossing D T J ν hJ J' ν' hJ'))

/-- The relabelling before the move. -/
abbrev framePre : (firstRecord D T J ν hJ).linkCode.Relabelling
    ((firstRecord D T J ν hJ).linkCode.renumber σ) :=
  (firstRecord D T J ν hJ).linkCode.renumberRelabelling σ

/-- The relabelling after the move. -/
abbrev framePost : (frameTarget D T J ν hJ J' ν' hJ' σ h3).Relabelling
    (secondRecord D T J' ν' hJ').linkCode :=
  SlidTriangle.slidPost (MovieStep.thirdCircle D T J ν hJ J' ν' hJ') σ h3

end BarNatan.OrientedPlanarArcCode

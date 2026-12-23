/-
The links of a third move in standard position, read on the two composites.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleMirrorLinks
import Canon.Bridge.Proofs.BarNatan.TriangleTables
import Canon.Bridge.Proofs.BarNatan.TriangleUnderlies
import Canon.Bridge.Proofs.BarNatan.TransferLinks

/-!
# Links at the triangle

The codes of the two composites of a third move are renumbered so that the named triangle comes
last.  Pulled back along the renumberings, the links of the move in standard position are the
graphs of the maps of marked points that follow two tables of darts in the hole, the identity off
the small circle, and the links through the state with the bigon.

## Main results

* `Canon.LinkHomology.markedCircle_relabelled_iff`: circles in a renumbered code;
* `Canon.LinkHomology.pulledLink_graph`, `pulledLink_ne`, `pulledLink_through`: relations of the
  three shapes, pulled back;
* `BarNatan.MovieStep.pulledLink_bigonPoint`, `pulledLink_isotopyPoint`, `pulledLink_leftSaddle`,
  `pulledLink_rightSaddle`: the relations of the move between the composites.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology

variable {D D₁ D₂ D' : LinkDiagram}

/-- Points of a renumbered code lie on one circle exactly when the points do. -/
theorem markedCircle_relabelled_iff (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (M : D.Relabelling D₁)
    (B : Finset (Fin D.numCrossings)) (p q : MarkedPoint D.toUnorientedDiagram) :
    markedCircle (M.point p) (B.image M.crossing) =
        markedCircle (M.point q) (B.image M.crossing) ↔
      UnorientedVirtualTangleDiagram.closedCircleOf hD B p =
        UnorientedVirtualTangleDiagram.closedCircleOf hD B q :=
  (M.markedCircle_iff B p q).trans
    (UnorientedVirtualTangleDiagram.closedCircleOf_eq_iff hD _ _).symm

/-- Equality pulled back is equality. -/
theorem pulledLink_eq (M : D.Relabelling D₁) :
    pulledLink M M.inverse (some Eq) = some Eq := by
  refine congrArg some (funext fun p => funext fun q => propext ⟨?_, ?_⟩)
  · rintro ⟨_, rfl, rfl⟩
    exact (M.point_inverse_point p).symm
  · rintro rfl
    exact ⟨_, rfl, (M.point_inverse_point p).symm⟩

/-- A graph pulled back is the graph of the conjugated map. -/
theorem pulledLink_graph (M : D.Relabelling D₁) (N : D₂.Relabelling D')
    {f : MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram}
    {g : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hf : ∀ p, N.point (f (M.point p)) = g p) :
    pulledLink M N (some fun p q => q = f p) = some fun p q => q = g p := by
  refine congrArg some (funext fun p => funext fun q => propext ⟨?_, ?_⟩)
  · rintro ⟨_, rfl, rfl⟩
    exact hf p
  · rintro rfl
    exact ⟨_, rfl, (hf p).symm⟩

/-- The identity off a circle, pulled back. -/
theorem pulledLink_ne (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (M : D.Relabelling D₁)
    (U : Finset (Fin D.numCrossings)) (p₀ : MarkedPoint D.toUnorientedDiagram) :
    pulledLink M M.inverse (some fun p q => q = p ∧ markedCircle p (U.image M.crossing) ≠
        markedCircle (M.point p₀) (U.image M.crossing)) =
      some fun p q => q = p ∧ UnorientedVirtualTangleDiagram.closedCircleOf hD U p ≠
        UnorientedVirtualTangleDiagram.closedCircleOf hD U p₀ := by
  refine congrArg some (funext fun p => funext fun q => propext ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨rfl, hp⟩, rfl⟩
    exact ⟨M.point_inverse_point p,
      fun e => hp ((markedCircle_relabelled_iff hD M U p p₀).2 e)⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨_, ⟨rfl, fun e => hp ((markedCircle_relabelled_iff hD M U _ p₀).1 e)⟩,
      (M.point_inverse_point _).symm⟩

/-- The links through equal circles at one state, off a circle at another, pulled back. -/
theorem pulledLink_through (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (M : D.Relabelling D₁) (N : D₂.Relabelling D')
    {f : MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram}
    {g : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hf : ∀ p, N.point (f (M.point p)) = g p)
    (W U : Finset (Fin D'.numCrossings)) {q₁ : MarkedPoint D₂.toUnorientedDiagram}
    {p₁ : MarkedPoint D'.toUnorientedDiagram} (h₀ : N.point q₁ = p₁) :
    pulledLink M N (some fun p q =>
        markedCircle (f p) (W.image N.inverse.crossing) =
            markedCircle q (W.image N.inverse.crossing) ∧
          markedCircle q (U.image N.inverse.crossing) ≠
            markedCircle q₁ (U.image N.inverse.crossing)) =
      some fun p q =>
        UnorientedVirtualTangleDiagram.closedCircleOf hD' W (g p) =
            UnorientedVirtualTangleDiagram.closedCircleOf hD' W q ∧
          UnorientedVirtualTangleDiagram.closedCircleOf hD' U q ≠
            UnorientedVirtualTangleDiagram.closedCircleOf hD' U p₁ := by
  have key : ∀ (S : Finset (Fin D'.numCrossings)) x y,
      markedCircle x (S.image N.inverse.crossing) = markedCircle y (S.image N.inverse.crossing) ↔
        UnorientedVirtualTangleDiagram.closedCircleOf hD' S (N.point x) =
          UnorientedVirtualTangleDiagram.closedCircleOf hD' S (N.point y) := fun S x y => by
    have := markedCircle_relabelled_iff hD' N.inverse S (N.point x) (N.point y)
    rwa [N.point_inverse_point, N.point_inverse_point] at this
  refine congrArg some (funext fun p => funext fun q => propext ⟨?_, ?_⟩)
  · rintro ⟨q₂, ⟨he, hn⟩, rfl⟩
    refine ⟨?_, fun e => hn ((key U _ _).2 (e.trans (congrArg _ h₀.symm)))⟩
    rw [← hf p]
    exact (key W _ _).1 he
  · rintro ⟨he, hn⟩
    refine ⟨N.inverse.point q, ⟨(key W _ _).2 ?_, fun e => hn ?_⟩, (N.point_point_inverse q).symm⟩
    · rw [hf p, N.point_point_inverse]
      exact he
    · have := (key U _ _).1 e
      rwa [N.point_point_inverse, h₀] at this

end Canon.LinkHomology

namespace Canon.LinkDiagram.SlidTriangle

open LinkHomology

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (T : D.SlidTriangle (D.edgeAlong e)) (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
  (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i) (hover : T.StartsStandard)

/-- The move in standard position of `dressedThree`. -/
abbrev renumberedData :
    ReidemeisterThreeData (D.renumber σ) (D'.renumber (slidNumbering σ h3 (e := e))) :=
  T.standardData hover (D.renumberRelabelling σ) (slidRenumber π σ h3) rfl h3 hσ
    (slidNumbering_apply σ h3) π hsign

/-- The slide of a slot, in the codes themselves. -/
theorem point_slidPost_slidPoint (x : Fin D.numCrossings × Fin 4) :
    (slidPost π σ h3).point ((T.renumberedData π hsign σ h3 hσ hover).slidPoint
      (.inl (Prod.map σ id x))) =
      .inl (Prod.map e id (D.slideMove T.leave x)) := by
  show Sum.inl (Prod.map _ id (slidSlot (D := (D.renumber σ).toUnorientedDiagram)
    (D' := (D'.renumber (slidNumbering σ h3 (e := e))).toUnorientedDiagram) rfl h3 (T.leave 0).2
    (D.edge (T.leave 0)).2 (D.edge (T.leave 1)).2
    (Prod.map (D.renumberRelabelling σ).crossing id x))) = _
  rw [T.slidSlot_relabelled hover (D.renumberRelabelling σ) (slidRenumber π σ h3) rfl h3 hσ
    (slidNumbering_apply σ h3)]
  exact congrArg Sum.inl (Prod.ext ((slidNumbering σ h3 (e := e)).symm_apply_apply _) rfl)

include hσ hover in
/-- The named slots of the move in standard position, in the code itself. -/
theorem map_renumber_sides :
    let M := T.renumberedData π hsign σ h3 hσ hover
    let R : Fin D.numCrossings × Fin 4 → Fin (D.renumber σ).numCrossings × Fin 4 := Prod.map σ id
    R (T.leave 0) = (M.crossingA, M.s) ∧ R (D.edge (T.leave 0)) = (M.crossingB, M.t) ∧
      R (T.leave 1) = (M.crossingB, M.t + cornerTurn M.s) ∧
      R (D.edge (T.leave 1)) = (M.crossingC, M.u) ∧
      R (T.leave 2) = (M.crossingC, M.u + cornerTurn M.s) ∧
      R (D.edge (T.leave 2)) = (M.crossingA, M.s - cornerTurn M.s) := by
  intro M R
  have hb : ∀ i, σ (D.edge (T.leave i)).1 = lastThreeCrossing h3 (i + 1) := fun i =>
    (congrArg σ (T.edge_leave_fst i)).trans (hσ _)
  have hs : cornerTurn M.s = T.step := hover.step.symm
  rw [hs]
  exact ⟨Prod.ext (hσ 0) rfl, Prod.ext (hb 0) rfl, Prod.ext (hσ 1) (T.edge_leave_snd 0).symm,
    Prod.ext (hb 1) rfl, Prod.ext (hσ 2) (T.edge_leave_snd 1).symm,
    Prod.ext (hb 2) (eq_sub_of_add_eq (T.edge_leave_snd 2))⟩

/-- A point, renumbered and back. -/
theorem point_slidPost_slidRenumber (p : MarkedPoint D'.toUnorientedDiagram) :
    (slidPost π σ h3 (e := e)).point ((slidRenumber π σ h3 (e := e)).point p) = p := by
  rcases p with ⟨k, v⟩ | k
  · exact congrArg (fun z => Sum.inl (z, v))
      ((slidNumbering σ h3 (e := e)).symm_apply_apply k)
  · exact congrArg Sum.inr (π.apply_symm_apply k)

/-- The points at the bigon, in the codes themselves. -/
theorem point_slidPost_bigonPoint (p : MarkedPoint D.toUnorientedDiagram) :
    (slidPost π σ h3).point ((T.renumberedData π hsign σ h3 hσ hover).bigonPoint
      ((D.renumberRelabelling σ).point p)) =
      Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.bigonSlot x))) π p := by
  rw [T.bigonPoint_standardData hover (D.renumberRelabelling σ) (slidRenumber π σ h3) rfl h3 hσ
    (slidNumbering_apply σ h3) π hsign fun k => congrArg _ (π.symm_apply_apply k).symm]
  exact point_slidPost_slidRenumber π σ h3 _

/-- The points where the apex has the smoothing `1`, in the codes themselves. -/
theorem point_slidPost_isotopyPoint (p : MarkedPoint D.toUnorientedDiagram) :
    (slidPost π σ h3).point ((T.renumberedData π hsign σ h3 hσ hover).isotopyPoint
      ((D.renumberRelabelling σ).point p)) =
      Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.isotopySlot x))) π p := by
  rw [T.isotopyPoint_standardData hover (D.renumberRelabelling σ) (slidRenumber π σ h3) rfl h3 hσ
    (slidNumbering_apply σ h3) π hsign fun k => congrArg _ (π.symm_apply_apply k).symm]
  exact point_slidPost_slidRenumber π σ h3 _

end Canon.LinkDiagram.SlidTriangle

namespace BarNatan.MovieStep

open ArcDiagram OrientedPlanarArcCode OrientedTangleDiagram
open Canon.LinkHomology (lastThreeCrossing cornerTurn MarkedPoint pulledLink markedCircle)
open Canon.LinkDiagram (SlidTriangle)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

section Third

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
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

variable (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
  (hover : (frameTriangle D T J ν hJ J' ν' hJ').StartsStandard)

/-- The move in standard position. -/
abbrev frameData :=
  (frameTriangle D T J ν hJ J' ν' hJ').renumberedData (thirdCircle D T J ν hJ J' ν' hJ')
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hover

include hσ hover in
/-- The points at the bigon follow their table. -/
theorem point_bigonPoint (p : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram) :
    (framePost D T J ν hJ J' ν' hJ' σ h3).point
        ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).bigonPoint
          ((framePre D T J ν hJ σ).point p)) =
      D.actPoint (triangleTransfer h a b c) (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p :=
  ((frameTriangle D T J ν hJ J' ν' hJ').point_slidPost_bigonPoint
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
    σ h3 hσ hover p).trans (map_bigonSlot_eq_actPoint D T J ν hJ J' ν' hJ' p)

include hσ hover in
/-- The points where the apex has the smoothing `1` follow their table. -/
theorem point_isotopyPoint
    (p : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram) :
    (framePost D T J ν hJ J' ν' hJ' σ h3).point
        ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).isotopyPoint
          ((framePre D T J ν hJ σ).point p)) =
      D.actPoint (triangleTransfer h a b c) (isotopyDart (heightBits h)) T J ν hJ J' ν' hJ' p :=
  ((frameTriangle D T J ν hJ J' ν' hJ').point_slidPost_isotopyPoint
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
    σ h3 hσ hover p).trans (map_isotopySlot_eq_actPoint D T J ν hJ J' ν' hJ' p)

include hσ hover in
/-- The point on the small circle before the move. -/
theorem point_holePoint_frameEnd :
    (framePre D T J ν hJ σ).point (D.holePoint T J ν hJ (frameEnd (heightBits h) 1)) =
      Sum.inl ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).crossingB,
        (frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).t) :=
  (congrArg (fun z => Sum.inl (Prod.map σ id z))
    (edge_leave_frameTriangle D T J ν hJ J' ν' hJ' 0).symm).trans (congrArg Sum.inl
    ((frameTriangle D T J ν hJ J' ν' hJ').map_renumber_sides
      (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
      σ h3 hσ hover).2.1)

include hσ hover in
/-- The point on the small circle after the move. -/
theorem point_slidPoint_crossingB :
    (framePost D T J ν hJ J' ν' hJ' σ h3).point
        ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).slidPoint
          (Sum.inl ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).crossingB,
            (frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).t))) =
      D.holePoint T J' ν' hJ' (triangleFlip (frameEnd (heightBits h) 1)) := by
  rw [← point_holePoint_frameEnd D T J ν hJ J' ν' hJ' σ h3 hσ hover]
  exact ((frameTriangle D T J ν hJ J' ν' hJ').point_slidPost_slidPoint
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
    σ h3 hσ hover _).trans (congrArg Sum.inl
    ((slideMove_frameTriangle D T J ν hJ J' ν' hJ' 0 _).trans
      (congrArg (fun z => D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ' ⟨0, z⟩)
        (OrientedTangleDiagram.triangleTransfer_dart h a b c _))))

/-! ### The relations of the move -/

include hσ hover in
/-- The identification at the bigon, between the composites. -/
theorem pulledLink_bigonPoint :
    pulledLink (framePre D T J ν hJ σ) (framePost D T J ν hJ J' ν' hJ' σ h3)
        (some fun p q => q = (frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).bigonPoint p) =
      some fun p q => q =
        D.actPoint (triangleTransfer h a b c) (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p :=
  Canon.LinkHomology.pulledLink_graph _ _ (point_bigonPoint D T J ν hJ J' ν' hJ' σ h3 hσ hover)

include hσ hover in
/-- The planar isotopy where the apex has the smoothing `1`, between the composites. -/
theorem pulledLink_isotopyPoint :
    pulledLink (framePre D T J ν hJ σ) (framePost D T J ν hJ J' ν' hJ' σ h3)
        (some fun p q => q = (frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).isotopyPoint p) =
      some fun p q => q =
        D.actPoint (triangleTransfer h a b c) (isotopyDart (heightBits h)) T J ν hJ J' ν' hJ' p :=
  Canon.LinkHomology.pulledLink_graph _ _ (point_isotopyPoint D T J ν hJ J' ν' hJ' σ h3 hσ hover)

variable (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
  (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)

include hσ hover in
/-- The saddle with a disc on the small circle before the move. -/
theorem pulledLink_leftSaddle (U : Finset (Fin (firstRecord D T J ν hJ).numCrossings)) :
    pulledLink (framePre D T J ν hJ σ) (framePre D T J ν hJ σ).inverse
        (some fun p q => q = p ∧ markedCircle p (U.image (framePre D T J ν hJ σ).crossing) ≠
          markedCircle (Sum.inl ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).crossingB,
            (frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).t))
            (U.image (framePre D T J ν hJ σ).crossing)) =
      some fun p q => q = p ∧ closedCircleOf hX U p ≠
        closedCircleOf hX U (D.holePoint T J ν hJ (frameEnd (heightBits h) 1)) := by
  rw [← point_holePoint_frameEnd D T J ν hJ J' ν' hJ' σ h3 hσ hover]
  exact Canon.LinkHomology.pulledLink_ne hX (framePre D T J ν hJ σ) U _

include hσ hover in
/-- The saddle with a disc on the small circle after the move. -/
theorem pulledLink_rightSaddle (W U : Finset (Fin (secondRecord D T J' ν' hJ').numCrossings)) :
    pulledLink (framePre D T J ν hJ σ) (framePost D T J ν hJ J' ν' hJ' σ h3)
        (some fun p q =>
          markedCircle ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).bigonPoint p)
              (W.image (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing) =
            markedCircle q (W.image (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing) ∧
          markedCircle q (U.image (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing) ≠
            markedCircle ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).slidPoint
              (Sum.inl ((frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).crossingB,
                (frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).t)))
              (U.image (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing)) =
      some fun p q =>
        closedCircleOf hY W (D.actPoint (triangleTransfer h a b c) (bigonDart (heightBits h))
            T J ν hJ J' ν' hJ' p) = closedCircleOf hY W q ∧
          closedCircleOf hY U q ≠
            closedCircleOf hY U (D.holePoint T J' ν' hJ'
              (triangleFlip (frameEnd (heightBits h) 1))) :=
  Canon.LinkHomology.pulledLink_through hY _ _
    (point_bigonPoint D T J ν hJ J' ν' hJ' σ h3 hσ hover) W U
    (point_slidPoint_crossingB D T J ν hJ J' ν' hJ' σ h3 hσ hover)

end Third

end BarNatan.MovieStep

end

/-
The surfaces in the hole of a third move are the links of the move between the renumbered codes.
-/
import Canon.BarNatan.MovieMap.Proofs.AllReadings
import Canon.Bridge.Proofs.BarNatan.TriangleColumns
import Canon.Bridge.Proofs.BarNatan.TriangleRows
import Canon.Bridge.Proofs.BarNatan.TriangleSurface

/-!
# Third moves of records are moves of codes

The disks in the hole of a third move are, read on the codes of the two composites, the links of
the third move in standard position, between the codes or between their mirror images as the apex
is `0`- or `1`-smoothed in the state with the circle.  So the move between the renumbered codes has
the map of the movie step, and all steps between records have readings.

## Main results

* `BarNatan.OrientedPlanarArcCode.codeEntry_actEntry_leftLink`,
  `codeEntry_actEntry_rightLink`: the links;
* `BarNatan.MovieStep.hasMoveReading_thirdStep`: the reading;
* `BarNatan.hasReadings`: the readings of all steps.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkDiagram

open LinkHomology

/-- Every set is numbered from one along a relabelling read backwards. -/
theorem Relabelling.exists_image_inverse {S D' : LinkDiagram} (M : S.Relabelling D')
    (B : Finset (Fin S.numCrossings)) :
    ∃ A : Finset (Fin D'.numCrossings), A.image M.inverse.crossing = B :=
  ⟨B.image M.crossing, Finset.image_image.trans ((Finset.image_congr fun z _ =>
    (M.crossing_inverse (M.crossing z)).trans (M.crossing.symm_apply_apply z)).trans
      Finset.image_id)⟩

/-- A dressed third move is a move between two relabellings. -/
theorem SlidTriangle.exists_move_dressedThree {D D' : LinkDiagram}
    {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (T : D.SlidTriangle (D.edgeAlong e)) (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    (hsign : ∀ k, D'.isPositive (e k) = D.isPositive k)
    (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
    (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i) (hover : T.StartsStandard)
    {P : DressedStep D D' → Prop} (hP : P (T.dressedThree π hsign σ h3 hσ hover)) :
    ∃ (S S' : LinkDiagram) (m : ReidemeisterMove S S') (pre : D.Relabelling S)
      (post : S'.Relabelling D'), P ⟨S, S', pre, .move m, post⟩ :=
  ⟨_, _, _, _, _, hP⟩

/-- A dressed third move of the second configuration is a move between two relabellings. -/
theorem SlidTriangle.exists_move_dressedMirrorThree {D D' : LinkDiagram}
    {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (T : D.SlidTriangle (D.edgeAlong e)) (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    (hsign : ∀ k, D'.isPositive (e k) = D.isPositive k)
    (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
    (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)
    (hmirror : (T.mirrorTriangle hsign).StartsStandard)
    {P : DressedStep D D' → Prop} (hP : P (T.dressedMirrorThree π hsign σ h3 hσ hmirror)) :
    ∃ (S S' : LinkDiagram) (m : ReidemeisterMove S S') (pre : D.Relabelling S)
      (post : S'.Relabelling D'), P ⟨S, S', pre, .move m, post⟩ :=
  ⟨_, _, _, _, _, hP⟩

end Canon.LinkDiagram

namespace Canon.LinkHomology

/-- Every set faces some image along a bijection. -/
theorem exists_facing_image {n m : ℕ} (v : Bool) (φ : Fin n ≃ Fin m) (W : Finset (Fin m)) :
    ∃ A : Finset (Fin n), facing v (A.image φ) = W :=
  ⟨(facing v W).image φ.symm, (congrArg (facing v) (Finset.image_image.trans
    ((Finset.image_congr fun z _ => φ.apply_symm_apply z).trans Finset.image_id))).trans
      (facing_facing v W)⟩

end Canon.LinkHomology

namespace BarNatan

open ArcDiagram
open CategoryTheory

namespace OrientedTangleDiagram

/-- The state opposite to the circle is its own counterpart. -/
theorem triangleIdent_opposite (o : Fin 3 → Bool) (hv : o 0 = o 1 ∨ o 1 = o 2) :
    triangleIdent o (triangleOpposite o) = triangleOpposite o ∧
      triangleOpposite o ≠ triangleCircle o := by
  revert o
  decide +kernel

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

open OrientedTangleDiagram (triangle triangle' codeEntry frameCorner_two triangleIdent_opposite)
open Canon.LinkHomology (linkEntry pulledLink lastThreeCrossing markedCircle)

section Entry

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (s : (D.composite (withActive L T) J ν hJ).State)
  (t : (D.composite (withActive L' T) J' ν' hJ').State)

/-- Between diagrams with as many negative crossings the disks induce the disks in the hole. -/
theorem actEntry_diskEntry (hn : L.numNegative = L'.numNegative) :
    D.actEntry (diskEntry L L') T J ν hJ J' ν' hJ' s t =
      D.headEntry T J ν hJ J' ν' hJ' s t (Cob3l.homMk (D.holeDisks T J ν hJ J' ν' hJ' s t)) :=
  (D.actEntry_eq_headEntry T J ν hJ J' ν' hJ' s t _).trans
    ((congrArg (· • _) ((Even.mul_right (hn ▸ Even.add_self _) _).neg_one_pow)).trans
      (one_smul _ _))

end Entry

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
  (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
  (hover : (frameTriangle D T J ν hJ J' ν' hJ').StartsStandard)
  (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
  (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
  (ha : triangleCircle (heightBits h) (triangleApex (heightBits h)) = false)

include ha in
/-- **The disks from the state opposite to the circle to the state with the circle** are the link
of the saddle with a disc. -/
theorem codeEntry_actEntry_leftLink (s u : (firstRecord D T J ν hJ).State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u)
    (hs : headState₁ D T J ν hJ s = triangleOpposite (heightBits h))
    (hu : headState₁ D T J ν hJ u = triangleCircle (heightBits h)) :
    codeEntry hX hX (D.actEntry (diskEntry (triangle h a b c) (triangle h a b c)) T J ν hJ J ν
        hJ s u) =
      linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode) hX hX
        ((firstRecord D T J ν hJ).stateSet s) ((firstRecord D T J ν hJ).stateSet u)
        (pulledLink (framePre D T J ν hJ σ) (framePre D T J ν hJ σ).inverse
          ((MovieStep.frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).leftLink
            (((firstRecord D T J ν hJ).stateSet s).image (framePre D T J ν hJ σ).crossing)
            (((firstRecord D T J ν hJ).stateSet u).image (framePre D T J ν hJ σ).crossing))) := by
  have hv₀ := TriangleEntryValues.oddOver_cases h
  have hs₀ : ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s) :=
    hs.symm ▸ (TriangleEntryValues.face _ hv₀).2.2.2.2.2.2.2
  obtain ⟨hl, hc⟩ := left_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s hs₀ u
  have hne : u ≠ s := fun e => (triangleIdent_opposite _ hv₀).2
    (hs.symm.trans ((congrArg (headState₁ D T J ν hJ) e.symm).trans hu))
  rw [D.actEntry_diskEntry T J ν hJ J ν hJ s u rfl,
    (D.codeEntry_disks_circle T J ν hJ hX hag hs hu).1,
    show (MovieStep.frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).leftLink
        (((firstRecord D T J ν hJ).stateSet s).image (framePre D T J ν hJ σ).crossing)
        (((firstRecord D T J ν hJ).stateSet u).image (framePre D T J ν hJ σ).crossing) = _ from
      (if_neg fun e => hne (hl.1 e)).trans (if_pos (hc.2 ⟨hag, hs, hu⟩)),
    MovieStep.pulledLink_leftSaddle D T J ν hJ J' ν' hJ' σ h3 hσ hover hX]
  rfl

include ha in
/-- **The disks between the two triangles** are the links of the move. -/
theorem codeEntry_actEntry_rightLink (s : (firstRecord D T J ν hJ).State)
    (t : (secondRecord D T J' ν' hJ').State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t)
    (hs : ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s))
    (hst : headState₂ D T J' ν' hJ' t = triangleIdent (heightBits h) (headState₁ D T J ν hJ s) ∨
      (headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
        headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h))) :
    codeEntry hX hY (D.actEntry (diskEntry (triangle h a b c) (triangle' h a b c)) T J ν hJ J'
        ν' hJ' s t) =
      linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode) hX hY
        ((firstRecord D T J ν hJ).stateSet s) ((secondRecord D T J' ν' hJ').stateSet t)
        (pulledLink (framePre D T J ν hJ σ) (framePost D T J ν hJ J' ν' hJ' σ h3)
          ((MovieStep.frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover).rightLink
            (((firstRecord D T J ν hJ).stateSet s).image (framePre D T J ν hJ σ).crossing)
            (((secondRecord D T J' ν' hJ').stateSet t).image
              (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing))) := by
  classical
  have hv₀ := TriangleEntryValues.oddOver_cases h
  let M := MovieStep.frameData D T J ν hJ J' ν' hJ' σ h3 hσ hover
  let SA := ((firstRecord D T J ν hJ).stateSet s).image (framePre D T J ν hJ σ).crossing
  let TA := fun v : (secondRecord D T J' ν' hJ').State =>
    ((secondRecord D T J' ν' hJ').stateSet v).image
      (framePost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing
  have hsame : ∀ B : Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings),
      B.image M.samePlace = B := fun _ => Finset.image_id
  have hTA : ∀ v, facedSet₂ D T J ν hJ J' ν' hJ' σ h3 false v = TA v := fun v =>
    Canon.LinkDiagram.SlidTriangle.image_slidPost_inverse
      (D := (firstRecord D T J ν hJ).linkCode) (D' := (secondRecord D T J' ν' hJ').linkCode)
      (e := triangleCrossing D T J ν hJ J' ν' hJ') (MovieStep.thirdCircle D T J ν hJ J' ν' hJ') σ h3
      _
  rw [D.actEntry_diskEntry T J ν hJ J' ν' hJ' s t
    (OrientedTangleDiagram.numNegative_triangle_eq h _ _ rfl rfl)]
  obtain ⟨hin, hnin⟩ := right_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s hs t
  by_cases hC : lastThreeCrossing h3 2 ∈ facedSet₁ D T J ν hJ σ false s
  · have hap : headState₁ D T J ν hJ s (triangleApex (heightBits h)) ≠
        triangleCircle (heightBits h) (triangleApex (heightBits h)) := by
      rw [ha, ← frameCorner_two,
        (mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ s false 2).1 hC]
      decide
    have ht := hst.resolve_right fun e => (hin hC).1 e.1
    rw [(D.codeEntry_disks_isotopy T J ν hJ J' ν' hJ' hX hY hag hap ht).1,
      show M.rightLink SA (TA t) = _ from (if_pos hC).trans
        (if_pos ((hTA t).symm.trans (((hin hC).2.2 ⟨hag, ht⟩).trans (hsame _).symm))),
      MovieStep.pulledLink_isotopyPoint D T J ν hJ J' ν' hJ' σ h3 hσ hover]
    rfl
  obtain ⟨ho, hbig, hcirc⟩ := hnin hC
  rcases hst with ht | ⟨-, ht⟩
  · rw [(D.codeEntry_disks_bigon T J ν hJ J' ν' hJ' hX hY hag ho
        (ht.trans ((congrArg _ ho).trans (triangleIdent_opposite _ hv₀).1))).1,
      show M.rightLink SA (TA t) = _ from (if_neg hC).trans (if_pos ((hTA t).symm.trans
        ((hbig.2 ⟨hag, ht⟩).trans
          (congrArg (fun z => insert _ (Finset.erase z _)) (hsame _).symm)))),
      MovieStep.pulledLink_bigonPoint D T J ν hJ J' ν' hJ' σ h3 hσ hover]
    rfl
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, TA t₁ = insert (M.samePlace M.crossingB)
      ((SA.image M.samePlace).erase (M.samePlace M.crossingA)) := by
    obtain ⟨A, hA⟩ := (framePost D T J ν hJ J' ν' hJ' σ h3).exists_image_inverse
      (insert (M.samePlace M.crossingB)
        ((SA.image M.samePlace).erase (M.samePlace M.crossingA)))
    obtain ⟨t₁, rfl⟩ := (secondRecord D T J' ν' hJ').stateEquiv.surjective A
    exact ⟨t₁, hA⟩
  obtain ⟨hag₁, ho₁⟩ := ((right_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s hs t₁).2 hC).2.1.1
    ((hTA t₁).trans (ht₁.trans (congrArg (fun z => insert _ (Finset.erase z _)) (hsame _))))
  have hne : TA t ≠ insert (M.samePlace M.crossingB)
      ((SA.image M.samePlace).erase (M.samePlace M.crossingA)) := fun e =>
    (triangleIdent_opposite _ hv₀).2
      (((hbig.1 ((hTA t).trans (e.trans
        (congrArg (fun z => insert _ (Finset.erase z _)) (hsame _))))).2.trans
          ((congrArg _ ho).trans (triangleIdent_opposite _ hv₀).1)).symm.trans ht)
  rw [(D.codeEntry_disks_through T J ν hJ J' ν' hJ' hX hY hag₁ hag ho
      (ho₁.trans ((congrArg _ ho).trans (triangleIdent_opposite _ hv₀).1)) ht).1,
    show M.rightLink SA (TA t) = _ from (if_neg hC).trans ((if_neg hne).trans
      (if_pos ((hTA t).symm.trans ((hcirc.2 ⟨hag, ht⟩).trans (hsame _).symm)))),
    ← ht₁, MovieStep.pulledLink_rightSaddle D T J ν hJ J' ν' hJ' σ h3 hσ hover hY]
  rfl

section Mirror

variable (hmirror : ((frameTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard)
  (hv : triangleCircle (heightBits h) (triangleApex (heightBits h)) = true)

include hv in
/-- **The disks from the state with the circle to the one opposite to it** are the link of the
projection of the first code. -/
theorem codeEntry_actEntry_projectionLink (u s : (firstRecord D T J ν hJ).State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u)
    (hs : headState₁ D T J ν hJ s = triangleOpposite (heightBits h))
    (hu : headState₁ D T J ν hJ u = triangleCircle (heightBits h)) :
    codeEntry hX hX (D.actEntry (diskEntry (triangle h a b c) (triangle h a b c)) T J ν hJ J ν
        hJ u s) =
      linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (firstRecord D T J ν hJ).linkCode) hX hX
        ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s)
        (thirdProjectionLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror u s) := by
  have hv₀ := TriangleEntryValues.oddOver_cases h
  obtain ⟨hl, hc⟩ := left_states D T J ν hJ J' ν' hJ' σ h3 hσ hv s
    (hs.symm ▸ (TriangleEntryValues.face _ hv₀).2.2.2.2.2.2.2) u
  have hne : u ≠ s := fun e => (triangleIdent_opposite _ hv₀).2
    (hs.symm.trans ((congrArg (headState₁ D T J ν hJ) e.symm).trans hu))
  rw [D.actEntry_diskEntry T J ν hJ J ν hJ u s rfl,
    (D.codeEntry_disks_circle T J ν hJ hX hag hs hu).2,
    projectionLink_circle D T J ν hJ J' ν' hJ' σ h3 hσ hmirror hX (fun e => hne (hl.1 e))
      (hc.2 ⟨hag, hs, hu⟩)]
  rfl

include hv in
/-- **The disks from the second triangle to the first** are the links of the projection of the
second code. -/
theorem codeEntry_actEntry_columnLink (t : (secondRecord D T J' ν' hJ').State)
    (s : (firstRecord D T J ν hJ).State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t)
    (hs : ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s))
    (hst : headState₂ D T J' ν' hJ' t = triangleIdent (heightBits h) (headState₁ D T J ν hJ s) ∨
      (headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
        headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h))) :
    codeEntry hY hX (D.actEntry (diskEntry (triangle' h a b c) (triangle h a b c)) T J' ν' hJ' J
        ν hJ t s) =
      linkEntry ℤ (D := (secondRecord D T J' ν' hJ').linkCode)
        (D' := (firstRecord D T J ν hJ).linkCode) hY hX
        ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s)
        (thirdColumnLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror t s) := by
  classical
  have hv₀ := TriangleEntryValues.oddOver_cases h
  rw [D.actEntry_diskEntry T J' ν' hJ' J ν hJ t s
    (OrientedTangleDiagram.numNegative_triangle_eq h _ _ rfl rfl).symm]
  obtain ⟨hin, hnin⟩ := right_states D T J ν hJ J' ν' hJ' σ h3 hσ hv s hs t
  by_cases hC : lastThreeCrossing h3 2 ∈ facedSet₁ D T J ν hJ σ true s
  · have hap : headState₁ D T J ν hJ s (triangleApex (heightBits h)) ≠
        triangleCircle (heightBits h) (triangleApex (heightBits h)) := by
      rw [hv, ← frameCorner_two,
        (mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ s true 2).1 hC]
      decide
    have ht := hst.resolve_right fun e => (hin hC).1 e.1
    rw [(D.codeEntry_disks_isotopy T J ν hJ J' ν' hJ' hX hY hag hap ht).2,
      columnLink_isotopy D T J ν hJ J' ν' hJ' σ h3 hσ hmirror hC ((hin hC).2.2 ⟨hag, ht⟩)]
    rfl
  obtain ⟨ho, hbig, hcirc⟩ := hnin hC
  rcases hst with ht | ⟨-, ht⟩
  · rw [(D.codeEntry_disks_bigon T J ν hJ J' ν' hJ' hX hY hag ho
        (ht.trans ((congrArg _ ho).trans (triangleIdent_opposite _ hv₀).1))).2,
      columnLink_bigon D T J ν hJ J' ν' hJ' σ h3 hσ hmirror hC (hbig.2 ⟨hag, ht⟩)]
    rfl
  obtain ⟨A, hA⟩ := Canon.LinkHomology.exists_facing_image true
    (secondNumbering D T J ν hJ J' ν' hJ' σ h3)
    (insert (lastThreeCrossing h3 1)
      ((facedSet₁ D T J ν hJ σ true s).erase (lastThreeCrossing h3 0)))
  obtain ⟨t₁, rfl⟩ := (secondRecord D T J' ν' hJ').stateEquiv.surjective A
  obtain ⟨hag₁, ho₁⟩ := ((right_states D T J ν hJ J' ν' hJ' σ h3 hσ hv s hs t₁).2 hC).2.1.1 hA
  rw [(D.codeEntry_disks_through T J ν hJ J' ν' hJ' hX hY hag₁ hag ho
      (ho₁.trans ((congrArg _ ho).trans (triangleIdent_opposite _ hv₀).1)) ht).2,
    columnLink_through D T J ν hJ J' ν' hJ' σ h3 hσ hmirror hY hC
      (fun e => (triangleIdent_opposite _ hv₀).2
        (((hbig.1 e).2.trans ((congrArg _ ho).trans (triangleIdent_opposite _ hv₀).1)).symm.trans
          ht))
      (hcirc.2 ⟨hag, ht⟩) hA]
  rfl

end Mirror

end OrientedPlanarArcCode

namespace MovieStep

open OrientedPlanarArcCode
open OrientedTangleDiagram (triangle triangle')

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

/-- **A third move with the apex `0`-smoothed in the state with the circle is read as a third
move between relabellings.** -/
theorem hasMoveReading_thirdStep_of_apex
    (ha : triangleCircle (heightBits h) (triangleApex (heightBits h)) = false) :
    (thirdStep D T J ν hJ J' ν' hJ').HasMoveReading := by
  intro hX hY so so'
  have hover := startsStandard_frameTriangle D T J ν hJ J' ν' hJ' ha
  let T₃ := frameTriangle D T J ν hJ J' ν' hJ'
  obtain ⟨σ, hσ⟩ := Fin.exists_perm_lastThree T₃.three_le T₃.corner_injective
  exact T₃.exists_move_dressedThree _ _ σ T₃.three_le hσ hover
    (P := fun μ => μ.Underlies (thirdStep D T J ν hJ J' ν' hJ').toKnot ∧
      μ.Compat (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour ∧
      μ.IsKobMap hX hY ((Canon.BarNatan.toKobUpToSign ℤ).map (OrientedTangleDiagram.codeMap hX hY
        so so' ((thirdStep D T J ν hJ J' ν' hJ').map so so'))))
    ⟨underlies_dressedThree D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hover,
    compat_dressedThree D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hover,
    isKobMap_dressedThree_of_links D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hover hX hY ha
      (codeEntry_actEntry_leftLink D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hover hX ha)
      (codeEntry_actEntry_rightLink D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hover hX hY ha)⟩

/-- **A third move is read as a third move between relabellings**, of one of the two
configurations. -/
theorem hasMoveReading_thirdStep : (thirdStep D T J ν hJ J' ν' hJ').HasMoveReading := by
  rcases Bool.eq_false_or_eq_true (triangleCircle (heightBits h) (triangleApex (heightBits h)))
    with hv | hv
  swap
  · exact hasMoveReading_thirdStep_of_apex D T J ν hJ J' ν' hJ' hv
  intro hX hY so so'
  have hm := startsStandard_mirror_frameTriangle D T J ν hJ J' ν' hJ' hv
  let T₃ := frameTriangle D T J ν hJ J' ν' hJ'
  obtain ⟨σ, hσ⟩ := Fin.exists_perm_lastThree T₃.three_le T₃.corner_injective
  exact T₃.exists_move_dressedMirrorThree _ _ σ T₃.three_le hσ hm
    (P := fun μ => μ.Underlies (thirdStep D T J ν hJ J' ν' hJ').toKnot ∧
      μ.Compat (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour ∧
      μ.IsKobMap hX hY ((Canon.BarNatan.toKobUpToSign ℤ).map (OrientedTangleDiagram.codeMap hX hY
        so so' ((thirdStep D T J ν hJ J' ν' hJ').map so so'))))
    ⟨underlies_dressedMirrorThree D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hm,
    compat_dressedMirrorThree D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hm,
    isKobMap_dressedMirrorThree_of_links D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hm hX hY hv
      (codeEntry_actEntry_projectionLink D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hX hm hv)
      (codeEntry_actEntry_columnLink D T J ν hJ J' ν' hJ' σ T₃.three_le hσ hX hY hm hv)⟩

end MovieStep

/-- **Every step between records has a reading** with its points off the bigon. -/
theorem hasReadings : HasReadings :=
  hasReadings_of_thirdSteps fun D T _ J ν hJ _ J' ν' hJ' =>
    MovieStep.hasMoveReading_thirdStep D T J ν hJ J' ν' hJ'

end BarNatan

end

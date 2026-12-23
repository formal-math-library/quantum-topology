/-
The chain map of a third move of the second configuration is the map of the move on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleMirrorLinks
import Canon.Bridge.Proofs.BarNatan.TriangleRows
import Canon.Bridge.Proofs.BarNatan.TriangleSurface
import Canon.Lemmas.BarNatan.TriangleColumn

/-!
# The columns of a third move

With the apex `1`-smoothed in the state with the circle, the chain map of a third move of records
has, on the codes, the map of the third move in standard position between the mirror images, as
soon as the disks in the hole read as the links of its two projections.

## Main definitions and results

* `Canon.LinkDiagram.SlidTriangle.columnLink`, `projectionLink`: the links of the two projections
  on the codes, and their values at the states;
* `Canon.LinkDiagram.SlidTriangle.columnSign`, `projectionSign`: the signs of the projections;
* `BarNatan.OrientedPlanarArcCode.columnLink_isotopy`, `columnLink_bigon`,
  `columnLink_through`, `projectionLink_circle`: the links at a named triangle;
* `BarNatan.OrientedPlanarArcCode.isKobMap_dressedMirrorThree_of_links`: the map.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkDiagram.SlidTriangle

open LinkHomology
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

section Links

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (T : D.SlidTriangle (D.edgeAlong e)) (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
  (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)
  (hmirror : (T.mirrorTriangle hsign).StartsStandard)

/-- The renamed set of a state of the first code, facing the second configuration. -/
abbrev mirrorFirst (C : Finset (Fin D.numCrossings)) : Finset (Fin D.numCrossings) :=
  facing true (C.image σ)

/-- The renamed set of a state of the second code, facing the second configuration. -/
abbrev mirrorSecond (U : Finset (Fin D'.numCrossings)) : Finset (Fin D.numCrossings) :=
  facing true (U.image (slidNumbering σ h3 (e := e)))

/-- The links of the projection of the second code, turned upside down and pulled back. -/
def columnLink (U : Finset (Fin D'.numCrossings)) (C : Finset (Fin D.numCrossings)) :
    Option (MarkedPoint D'.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop) :=
  pulledLink (slidPost π σ h3 (e := e)).inverse (D.renumberRelabelling σ).inverse
    ((mirrorLinks ((T.mirrorThreeData π hsign σ h3 hσ hmirror).rightLink
      ((C.image (D.renumberRelabelling σ).crossing)ᶜ : Finset (Fin (D.renumber σ).numCrossings))
      ((U.image (slidPost π σ h3 (e := e)).inverse.crossing)ᶜ :
        Finset (Fin (D'.renumber (slidNumbering σ h3 (e := e))).numCrossings)))).map flip)

/-- The links of the projection of the first code, turned upside down and pulled back. -/
def projectionLink (B C : Finset (Fin D.numCrossings)) :
    Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop) :=
  pulledLink (D.renumberRelabelling σ) (D.renumberRelabelling σ).inverse
    ((mirrorLinks ((T.mirrorThreeData π hsign σ h3 hσ hmirror).leftLink
      ((C.image (D.renumberRelabelling σ).crossing)ᶜ : Finset (Fin (D.renumber σ).numCrossings))
      ((B.image (D.renumberRelabelling σ).crossing)ᶜ :
        Finset (Fin (D.renumber σ).numCrossings)))).map flip)

/-- The renumbering back, read on the states. -/
theorem compl_image_slidPost_inverse (U : Finset (Fin D'.numCrossings)) :
    ((U.image (slidPost π σ h3 (e := e)).inverse.crossing)ᶜ :
        Finset (Fin (D'.renumber (slidNumbering σ h3 (e := e))).numCrossings)) =
      mirrorSecond (e := e) σ h3 U :=
  congrArg compl (image_slidPost_inverse π σ h3 U).symm

theorem samePlace_image (B : Finset (Fin D.numCrossings)) :
    B.image (T.mirrorThreeData π hsign σ h3 hσ hmirror).samePlace = B :=
  Finset.image_id

variable {U V : Finset (Fin D'.numCrossings)} {B C : Finset (Fin D.numCrossings)}

/-- Where the apex has the smoothing `1` the links are those of the table. -/
theorem columnLink_eq_isotopy (hC : lastThreeCrossing h3 2 ∈ mirrorFirst σ C)
    (hU : mirrorSecond (e := e) σ h3 U = mirrorFirst σ C) :
    T.columnLink π hsign σ h3 hσ hmirror U C = some (Function.swap fun p q =>
      q = Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.isotopySlot x))) π p) := by
  let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
  unfold columnLink
  refine (congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
    (((if_pos hC).trans (if_pos ((compl_image_slidPost_inverse π σ h3 U).trans
      (hU.trans (T.samePlace_image π hsign σ h3 hσ hmirror _).symm)))) :
      M.rightLink _ _ = some fun p q => q = M.isotopyPoint p)).trans ?_
  refine pulledLink_mirror_of_iff _ _ fun p q => ?_
  show _ ↔ _ = _
  rw [← T.point_mirror_isotopyPoint π hsign σ h3 hσ hmirror p]
  exact ((slidPost π σ h3 (e := e)).point_mirrorPoint_eq_iff _ _).symm

/-- The links to the smoothing with the bigon. -/
theorem columnLink_eq_bigon (hC : lastThreeCrossing h3 2 ∉ mirrorFirst σ C)
    (hU : mirrorSecond (e := e) σ h3 U =
      insert (lastThreeCrossing h3 1) ((mirrorFirst σ C).erase (lastThreeCrossing h3 0))) :
    T.columnLink π hsign σ h3 hσ hmirror U C = some (Function.swap fun p q =>
      q = Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.bigonSlot x))) π p) := by
  let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
  unfold columnLink
  refine (congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
    (((if_neg hC).trans (if_pos ((compl_image_slidPost_inverse π σ h3 U).trans (hU.trans
      (congrArg (fun z => insert (lastThreeCrossing h3 1) (Finset.erase z (lastThreeCrossing h3 0)))
        (T.samePlace_image π hsign σ h3 hσ hmirror _).symm))))) :
      M.rightLink _ _ = some fun p q => q = M.bigonPoint p)).trans ?_
  refine pulledLink_mirror_of_iff _ _ fun p q => ?_
  show _ ↔ _ = _
  rw [← T.point_mirror_bigonPoint π hsign σ h3 hσ hmirror p]
  exact ((slidPost π σ h3 (e := e)).point_mirrorPoint_eq_iff _ _).symm

/-- The links through the smoothing with the bigon, off the small circle. -/
theorem columnLink_eq_through (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (hC : lastThreeCrossing h3 2 ∉ mirrorFirst σ C)
    (hne : mirrorSecond (e := e) σ h3 U ≠
      insert (lastThreeCrossing h3 1) ((mirrorFirst σ C).erase (lastThreeCrossing h3 0)))
    (hU : mirrorSecond (e := e) σ h3 U = mirrorFirst σ C)
    (hV : mirrorSecond (e := e) σ h3 V =
      insert (lastThreeCrossing h3 1) ((mirrorFirst σ C).erase (lastThreeCrossing h3 0))) :
    T.columnLink π hsign σ h3 hσ hmirror U C = some (Function.swap fun p q =>
      closedCircleOf hD' V
          (Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.bigonSlot x))) π p) =
        closedCircleOf hD' V q ∧
      closedCircleOf hD' U q ≠ closedCircleOf hD' U
        (.inl (Prod.map e id (D.slideMove T.leave (D.edge (T.leave 0)))))) := by
  let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
  have hsame := congrArg
    (fun z => insert (lastThreeCrossing h3 1) (Finset.erase z (lastThreeCrossing h3 0)))
    (T.samePlace_image π hsign σ h3 hσ hmirror (mirrorFirst σ C))
  unfold columnLink
  refine (congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
    ((if_neg hC).trans ((if_neg fun e =>
      hne ((compl_image_slidPost_inverse π σ h3 U).symm.trans (e.trans hsame))).trans
    (if_pos ((compl_image_slidPost_inverse π σ h3 U).trans
      (hU.trans (T.samePlace_image π hsign σ h3 hσ hmirror _).symm)))))).trans ?_
  exact pulledLink_mirror_cut (D.renumberRelabelling σ) (slidPost π σ h3 (e := e)) hD'
    (T.point_mirror_bigonPoint π hsign σ h3 hσ hmirror)
    (T.point_mirror_crossingB π hsign σ h3 hσ hmirror).2 V U
    (hsame.trans (hV.symm.trans (compl_image_slidPost_inverse π σ h3 V).symm)) rfl

/-- Other states are not linked to a state of the summand. -/
theorem columnLink_eq_none
    (hin : lastThreeCrossing h3 2 ∈ mirrorFirst σ C →
      mirrorSecond (e := e) σ h3 U ≠ mirrorFirst σ C)
    (hnin : lastThreeCrossing h3 2 ∉ mirrorFirst σ C →
      mirrorSecond (e := e) σ h3 U ≠
          insert (lastThreeCrossing h3 1) ((mirrorFirst σ C).erase (lastThreeCrossing h3 0)) ∧
        mirrorSecond (e := e) σ h3 U ≠ mirrorFirst σ C) :
    T.columnLink π hsign σ h3 hσ hmirror U C = none := by
  let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
  have hs := T.samePlace_image π hsign σ h3 hσ hmirror (mirrorFirst σ C)
  have hU := (compl_image_slidPost_inverse (e := e) π σ h3 U).symm
  unfold columnLink
  by_cases hC : lastThreeCrossing h3 2 ∈ mirrorFirst σ C
  · exact congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
      (((if_pos hC).trans (if_neg fun e => hin hC (hU.trans (e.trans hs)))) :
        M.rightLink _ _ = none)
  · exact congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
      (((if_neg hC).trans ((if_neg fun e => (hnin hC).1 (hU.trans (e.trans (congrArg
        (fun z => insert (lastThreeCrossing h3 1) (Finset.erase z (lastThreeCrossing h3 0)))
        hs)))).trans (if_neg fun e => (hnin hC).2 (hU.trans (e.trans hs))))) :
        M.rightLink _ _ = none)

/-- A state of the summand is linked to itself by the identity. -/
theorem projectionLink_self :
    T.projectionLink π hsign σ h3 hσ hmirror C C = some Eq := by
  let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
  unfold projectionLink
  refine (congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
    (if_pos rfl : M.leftLink _ _ = some Eq)).trans ?_
  exact pulledLink_mirror_of_iff (D.renumberRelabelling σ) (D.renumberRelabelling σ).inverse
    fun p q =>
      eq_comm.trans ((D.renumberRelabelling σ).inverse.point_mirrorPoint_eq_iff q p).symm

/-- The links to the state with the small circle, off that circle. -/
theorem projectionLink_eq_circle (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hne : mirrorFirst σ B ≠ mirrorFirst σ C)
    (hB : lastThreeCrossing h3 2 ∉ mirrorFirst σ C ∧ mirrorFirst σ B =
      insert (lastThreeCrossing h3 1) ((mirrorFirst σ C).erase (lastThreeCrossing h3 0))) :
    T.projectionLink π hsign σ h3 hσ hmirror B C = some (Function.swap fun p q =>
      q = p ∧ closedCircleOf hD B p ≠ closedCircleOf hD B (.inl (D.edge (T.leave 0)))) := by
  let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
  unfold projectionLink
  refine (congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
    ((if_neg hne).trans (if_pos hB))).trans ?_
  refine pulledLink_mirror_of_iff (D.renumberRelabelling σ) (D.renumberRelabelling σ).inverse
    fun p q => ?_
  refine and_congr ((D.renumberRelabelling σ).inverse.point_mirrorPoint_eq_iff q p).symm
    (not_congr ?_)
  rw [← (T.point_mirror_crossingB π hsign σ h3 hσ hmirror).1]
  exact (D.renumberRelabelling σ).markedCircle_mirror_iff hD B p _

/-- Other states are not linked by the projection. -/
theorem projectionLink_eq_none (hne : mirrorFirst σ B ≠ mirrorFirst σ C)
    (hB : ¬(lastThreeCrossing h3 2 ∉ mirrorFirst σ C ∧ mirrorFirst σ B =
      insert (lastThreeCrossing h3 1) ((mirrorFirst σ C).erase (lastThreeCrossing h3 0)))) :
    T.projectionLink π hsign σ h3 hσ hmirror B C = none := by
  let M := T.mirrorThreeData π hsign σ h3 hσ hmirror
  unfold projectionLink
  exact congrArg (fun l => pulledLink _ _ ((mirrorLinks l).map flip))
    ((if_neg hne).trans (if_neg hB) : M.leftLink _ _ = none)

end Links

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)

/-- The sign of the projection of the second code between two states. -/
def columnSign (U : Finset (Fin D'.numCrossings)) (C : Finset (Fin D.numCrossings)) : ℤ :=
  mirrorSign (U.image (slidPost π σ h3 (e := e)).inverse.crossing)
      (C.image (D.renumberRelabelling σ).crossing) *
    pulledSign (slidPost π σ h3 (e := e)).inverse (D.renumberRelabelling σ).inverse U
      (C.image (D.renumberRelabelling σ).crossing)

/-- The sign of the projection of the first code between two states. -/
def projectionSign (B C : Finset (Fin D.numCrossings)) : ℤ :=
  mirrorSign (B.image (D.renumberRelabelling σ).crossing)
      (C.image (D.renumberRelabelling σ).crossing) *
    pulledSign (D.renumberRelabelling σ) (D.renumberRelabelling σ).inverse B
      (C.image (D.renumberRelabelling σ).crossing)

theorem columnSign_eq (U : Finset (Fin D'.numCrossings)) (C : Finset (Fin D.numCrossings)) :
    columnSign (e := e) π σ h3 U C =
      (-1) ^ ((∑ x ∈ C, (σ x : ℕ)) + ∑ x ∈ U, (slidNumbering σ h3 (e := e) x : ℕ)) *
        (-1) ^ (inversionsOn σ C + inversionsOn (slidNumbering σ h3 (e := e)) U) := by
  have h₁ := mirrorSign_image (D₁ := D'.renumber (slidNumbering σ h3 (e := e)))
    (D₂ := D.renumber σ) rfl (slidPost π σ h3 (e := e)).inverse (D.renumberRelabelling σ) U C
  have h₂ := pulledSign_image_inverse (slidPost π σ h3 (e := e)).inverse
    (D.renumberRelabelling σ).inverse U C
  rw [columnSign, h₁]
  exact congrArg₂ (· * ·) (congrArg ((-1 : ℤ) ^ ·) (add_comm _ _))
    (h₂.trans (congrArg ((-1 : ℤ) ^ ·) (add_comm _ _)))

theorem projectionSign_eq (B C : Finset (Fin D.numCrossings)) :
    projectionSign σ B C = (-1) ^ ((∑ x ∈ B, (σ x : ℕ)) + ∑ x ∈ C, (σ x : ℕ)) *
      (-1) ^ (inversionsOn σ B + inversionsOn σ C) :=
  congrArg₂ (· * ·)
    (mirrorSign_image (D₁ := D.renumber σ) rfl (D.renumberRelabelling σ) (D.renumberRelabelling σ)
      B C)
    (pulledSign_image_inverse (D.renumberRelabelling σ) (D.renumberRelabelling σ).inverse B C)

theorem projectionSign_self (C : Finset (Fin D.numCrossings)) : projectionSign σ C C = 1 := by
  rw [projectionSign_eq, Even.neg_one_pow (Even.add_self _), Even.neg_one_pow (Even.add_self _),
    one_mul]

end Canon.LinkDiagram.SlidTriangle

namespace BarNatan.OrientedTangleDiagram

open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (linkEntry lastThreeCrossing)
open Canon.LinkDiagram.SlidTriangle (mirrorFirst columnSign projectionSign slidPost
  isPlanar_of_relabelling)

variable {X Y : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar)
  (hY : Y.linkTangle.IsPlanar) {so : LinearOrder X.State} {so' : LinearOrder Y.State}
  (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
  (hm : IsChainMap X Y m) {e : Fin X.linkCode.numCrossings ≃ Fin Y.linkCode.numCrossings}
  (T : X.linkCode.SlidTriangle (X.linkCode.edgeAlong e))
  (π : Fin X.linkCode.numFreeCircles ≃ Fin Y.linkCode.numFreeCircles)
  (hsign : ∀ k, Y.linkCode.isPositive (e k) = X.linkCode.isPositive k)
  (σ : Equiv.Perm (Fin X.linkCode.numCrossings)) (h3 : 3 ≤ X.linkCode.numCrossings)
  (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)
  (hmirror : (T.mirrorTriangle hsign).StartsStandard)

/-- **The map of a dressed third move of the second configuration from columns.** -/
theorem isKobMap_dressedMirrorThree_of_columns
    (hcol : ∀ c : X.State,
      (lastThreeCrossing h3 2 ∈ mirrorFirst σ (X.stateSet c) ∨
        (lastThreeCrossing h3 0 ∈ mirrorFirst σ (X.stateSet c) ∧
          lastThreeCrossing h3 1 ∉ mirrorFirst σ (X.stateSet c))) →
      ∃ C : ∀ u : Y.State, Cob3l.of (Y.smoothing u) ⟶ Cob3l.of (X.smoothing c),
        (∀ u, codeEntry hY hX (C u) =
          columnSign (e := e) π σ h3 (Y.stateSet u) (X.stateSet c) •
            linkEntry ℤ (D := Y.linkCode) (D' := X.linkCode) hY hX (Y.stateSet u) (X.stateSet c)
              (T.columnLink π hsign σ h3 hσ hmirror (Y.stateSet u) (X.stateSet c))) ∧
        ∀ b, codeEntry hX hX (∑ u, m b u ≫ C u) =
          projectionSign σ (X.stateSet b) (X.stateSet c) •
            linkEntry ℤ (D := X.linkCode) (D' := X.linkCode) hX hX (X.stateSet b) (X.stateSet c)
              (T.projectionLink π hsign σ h3 hσ hmirror (X.stateSet b) (X.stateSet c))) :
    (T.dressedMirrorThree π hsign σ h3 hσ hmirror).IsKobMap hX hY
      ((toKobUpToSign ℤ).map (codeMap hX hY so so' (bracketMap X Y so so' m hm))) := by
  refine isKobMap_mirrorThree_of_columns hX hY m hm (X.linkCode.renumberRelabelling σ)
    (slidPost π σ h3 (e := e))
    (isPlanar_of_relabelling (X.linkCode.renumberRelabelling σ).inverse hX)
    (isPlanar_of_relabelling (slidPost π σ h3 (e := e)) hY) 1
    (T.mirrorThreeData π hsign σ h3 hσ hmirror) fun c hc => ?_
  obtain ⟨C, hC, hb⟩ := hcol c hc
  refine ⟨1, C, fun u => ((one_smul ℤ _).trans (hC u)).symm, fun b _ => ?_⟩
  rw [one_smul, Units.val_one, one_mul]
  exact hb b

end BarNatan.OrientedTangleDiagram

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open OrientedTangleDiagram (triangle triangle' codeEntry codeEntry_zero codeEntry_zsmul codeEntry_id
  codeMap frameEnd bigonDart isotopyDart triangleFlip triangleTransfer stateOnes placeSign
  placeParity signs_mirror place_facts)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (linkEntry lastThreeCrossing)
open Canon.LinkDiagram.SlidTriangle (mirrorFirst mirrorSecond columnSign projectionSign)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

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
  (hmirror : ((frameTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard)

/-- The links of the projection of the second composite. -/
abbrev thirdColumnLink (t : (secondRecord D T J' ν' hJ').State)
    (s : (firstRecord D T J ν hJ).State) :=
  (frameTriangle D T J ν hJ J' ν' hJ').columnLink (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror
    ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s)

/-- The links of the projection of the first composite. -/
abbrev thirdProjectionLink (u s : (firstRecord D T J ν hJ).State) :=
  (frameTriangle D T J ν hJ J' ν' hJ').projectionLink (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror
    ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s)

variable {s u : (firstRecord D T J ν hJ).State} {t t' : (secondRecord D T J' ν' hJ').State}

/-- The links where the apex has the smoothing `1`. -/
theorem columnLink_isotopy
    (hC : lastThreeCrossing h3 2 ∈ facedSet₁ D T J ν hJ σ true s)
    (ht : facedSet₂ D T J ν hJ J' ν' hJ' σ h3 true t = facedSet₁ D T J ν hJ σ true s) :
    thirdColumnLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror t s = some (Function.swap fun p q =>
      q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
        (isotopyDart (heightBits h)) T J ν hJ J' ν' hJ' p) :=
  ((frameTriangle D T J ν hJ J' ν' hJ').columnLink_eq_isotopy _ _ σ h3 hσ hmirror hC ht).trans
    (congrArg (fun F => some (Function.swap fun p q => q = F p))
      (funext (map_isotopySlot_eq_actPoint D T J ν hJ J' ν' hJ')))

/-- The links to the smoothing with the bigon. -/
theorem columnLink_bigon
    (hC : lastThreeCrossing h3 2 ∉ facedSet₁ D T J ν hJ σ true s)
    (ht : facedSet₂ D T J ν hJ J' ν' hJ' σ h3 true t = insert (lastThreeCrossing h3 1)
      ((facedSet₁ D T J ν hJ σ true s).erase (lastThreeCrossing h3 0))) :
    thirdColumnLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror t s = some (Function.swap fun p q =>
      q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
        (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p) :=
  ((frameTriangle D T J ν hJ J' ν' hJ').columnLink_eq_bigon _ _ σ h3 hσ hmirror hC ht).trans
    (congrArg (fun F => some (Function.swap fun p q => q = F p))
      (funext (map_bigonSlot_eq_actPoint D T J ν hJ J' ν' hJ')))

/-- The links through the smoothing with the bigon, off the small circle. -/
theorem columnLink_through (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
    (hC : lastThreeCrossing h3 2 ∉ facedSet₁ D T J ν hJ σ true s)
    (hne : facedSet₂ D T J ν hJ J' ν' hJ' σ h3 true t ≠ insert (lastThreeCrossing h3 1)
      ((facedSet₁ D T J ν hJ σ true s).erase (lastThreeCrossing h3 0)))
    (ht : facedSet₂ D T J ν hJ J' ν' hJ' σ h3 true t = facedSet₁ D T J ν hJ σ true s)
    (ht' : facedSet₂ D T J ν hJ J' ν' hJ' σ h3 true t' = insert (lastThreeCrossing h3 1)
      ((facedSet₁ D T J ν hJ σ true s).erase (lastThreeCrossing h3 0))) :
    thirdColumnLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror t s = some (Function.swap fun p q =>
      closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t')
          (D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
            (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p) =
        closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t') q ∧
      closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t) q ≠
        closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t)
          (D.holePoint (L := triangle' h a b c) T J' ν' hJ'
            (triangleFlip (frameEnd (heightBits h) 1)))) :=
  ((frameTriangle D T J ν hJ J' ν' hJ').columnLink_eq_through _ _ σ h3 hσ hmirror hY hC hne ht
    ht').trans (congrArg₂ (fun F z => some (Function.swap fun p q =>
      closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t') (F p) =
        closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t') q ∧
      closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t) q ≠
        closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t) z))
      (funext (map_bigonSlot_eq_actPoint D T J ν hJ J' ν' hJ'))
      (slide_edge_leave_zero D T J ν hJ J' ν' hJ'))

/-- The links to the state with the small circle, off that circle. -/
theorem projectionLink_circle (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
    (hne : facedSet₁ D T J ν hJ σ true u ≠ facedSet₁ D T J ν hJ σ true s)
    (hu : lastThreeCrossing h3 2 ∉ facedSet₁ D T J ν hJ σ true s ∧
      facedSet₁ D T J ν hJ σ true u = insert (lastThreeCrossing h3 1)
        ((facedSet₁ D T J ν hJ σ true s).erase (lastThreeCrossing h3 0))) :
    thirdProjectionLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror u s = some (Function.swap fun p q =>
      q = p ∧ closedCircleOf hX ((firstRecord D T J ν hJ).stateSet u) p ≠
        closedCircleOf hX ((firstRecord D T J ν hJ).stateSet u)
          (D.holePoint (L := triangle h a b c) T J ν hJ (frameEnd (heightBits h) 1))) :=
  ((frameTriangle D T J ν hJ J' ν' hJ').projectionLink_eq_circle _ _ σ h3 hσ hmirror hX hne
    hu).trans (congrArg (fun z => some (Function.swap fun p q =>
      q = p ∧ closedCircleOf hX ((firstRecord D T J ν hJ).stateSet u) p ≠
        closedCircleOf hX ((firstRecord D T J ν hJ).stateSet u) z))
      (congrArg Sum.inl (edge_leave_frameTriangle D T J ν hJ J' ν' hJ' 0)))

variable (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
  (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
  {so : LinearOrder (firstRecord D T J ν hJ).State}
  {so' : LinearOrder (secondRecord D T J' ν' hJ').State}

/-- **The map of a third move with the apex `1`-smoothed in the state with the circle.** -/
theorem isKobMap_dressedMirrorThree_of_links
    (ha : triangleCircle (heightBits h) (triangleApex (heightBits h)) = true)
    (hleft : ∀ u s,
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u →
      headState₁ D T J ν hJ s = triangleOpposite (heightBits h) →
      headState₁ D T J ν hJ u = triangleCircle (heightBits h) →
      codeEntry hX hX (D.actEntry (diskEntry (triangle h a b c) (triangle h a b c)) T J ν hJ J ν
          hJ u s) =
        linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode)
          (D' := (firstRecord D T J ν hJ).linkCode) hX hX
          ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s)
          (thirdProjectionLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror u s))
    (hright : ∀ t s,
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t →
      ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s) →
      (headState₂ D T J' ν' hJ' t = triangleIdent (heightBits h) (headState₁ D T J ν hJ s) ∨
        (headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
          headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h))) →
      codeEntry hY hX (D.actEntry (diskEntry (triangle' h a b c) (triangle h a b c)) T J' ν' hJ' J
          ν hJ t s) =
        linkEntry ℤ (D := (secondRecord D T J' ν' hJ').linkCode)
          (D' := (firstRecord D T J ν hJ).linkCode) hY hX
          ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s)
          (thirdColumnLink D T J ν hJ J' ν' hJ' σ h3 hσ hmirror t s)) :
    ((frameTriangle D T J ν hJ J' ν' hJ').dressedMirrorThree
        (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
        (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror).IsKobMap hX hY
      ((toKobUpToSign ℤ).map (codeMap hX hY so so'
        ((MovieStep.thirdStep D T J ν hJ J' ν' hJ').map so so'))) := by
  classical
  have hv₀ := TriangleEntryValues.oddOver_cases h
  let T₀ := frameTriangle D T J ν hJ J' ν' hJ'
  refine OrientedTangleDiagram.isKobMap_dressedMirrorThree_of_columns hX hY _ _ T₀
    (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror fun s hs => ?_
  have hs₀ := (mem_summand_iff D T J ν hJ J' ν' hJ' σ h3 hσ ha s).1 hs
  let Cloc : ∀ (x' : (triangle' h a b c).State) (x : (triangle h a b c).State),
      Cob3l.of ((triangle' h a b c).smoothing x') ⟶ Cob3l.of ((triangle h a b c).smoothing x) :=
    fun x' x => if x' = triangleIdent (heightBits h) x then
        triangleSign (heightBits h) x • diskEntry (triangle' h a b c) (triangle h a b c) x' x
      else if x' = triangleCircle (heightBits h) ∧ x = triangleOpposite (heightBits h) then
        (-triangleOppositeSign (heightBits h)) •
          diskEntry (triangle' h a b c) (triangle h a b c) x' x
      else 0
  refine ⟨fun t => D.actEntry Cloc T J' ν' hJ' J ν hJ t s, fun t => ?_, fun u => ?_⟩
  · beta_reduce
    obtain ⟨hin, hnin⟩ := right_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s hs₀ t
    have hnone : ¬(D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J'
          ν' hJ' s t ∧
        (headState₂ D T J' ν' hJ' t = triangleIdent (heightBits h) (headState₁ D T J ν hJ s) ∨
          (headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
            headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h)))) →
        T₀.columnLink (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror
          ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s) =
            none := fun hn =>
      T₀.columnLink_eq_none (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
        (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror
        (fun hC e => hn (((hin hC).2.1 e).imp_right Or.inl))
        fun hC => ⟨fun e => hn (((hnin hC).2.1.1 e).imp_right Or.inl),
          fun e => hn (((hnin hC).2.2.1 e).imp_right fun e' => .inr ⟨(hnin hC).1, e'⟩)⟩
    rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ
      J' ν' hJ' s t) with hag | hag
    swap
    · rw [D.actEntry_eq_zero_of_not_agree T J' ν' hJ' J ν hJ t s fun hts =>
        hag (D.agreeOutside_symm T J' ν' hJ' J ν hJ hts), codeEntry_zero,
        hnone fun e => hag e.1]
      exact (smul_zero _).symm
    have hsigns := numbering_sign_secondRecord D T J ν hJ J' ν' hJ' σ h3 hσ hag
    have hsign : ∀ x, headState₂ D T J' ν' hJ' t = x →
        (stateOnes (headState₁ D T J ν hJ s)).card = (stateOnes x).card →
        columnSign (D := (firstRecord D T J ν hJ).linkCode)
            (D' := (secondRecord D T J' ν' hJ').linkCode)
            (e := triangleCrossing D T J ν hJ J' ν' hJ')
            (MovieStep.thirdCircle D T J ν hJ J' ν' hJ') σ h3
            ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s) =
          placeParity (OrientedTangleDiagram.slidPlace (heightBits h))
              (OrientedTangleDiagram.cornerPlace (heightBits h)) x (headState₁ D T J ν hJ s) *
            placeSign (OrientedTangleDiagram.slidPlace (heightBits h))
              (OrientedTangleDiagram.cornerPlace (heightBits h)) x (headState₁ D T J ν hJ s) := by
      rintro x rfl hc
      refine (Canon.LinkDiagram.SlidTriangle.columnSign_eq _ σ h3 _ _).trans
        (congrArg₂ (· * ·) ((hsigns hc).2.trans ?_) ((hsigns hc).1.trans ?_))
      · exact congrArg ((-1 : ℤ) ^ ·) (add_comm _ _)
      · exact congrArg ((-1 : ℤ) ^ ·) (add_comm _ _)
    by_cases hi : headState₂ D T J' ν' hJ' t =
        triangleIdent (heightBits h) (headState₁ D T J ν hJ s)
    · rw [D.actEntry_congr_head T J' ν' hJ' J ν hJ t s
          (g := fun x' x => triangleSign (heightBits h) (headState₁ D T J ν hJ s) •
            diskEntry (triangle' h a b c) (triangle h a b c) x' x) (if_pos hi),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul,
        hright t s hag hs₀ (.inl hi)]
      refine congrArg (· • _) (Eq.symm ((hsign _ hi ?_).trans (signs_mirror _ hv₀ ha _ hs₀).1))
      exact ((place_facts _ hv₀).2.2.1 _ hs₀).symm
    by_cases hp : headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h) ∧
        headState₁ D T J ν hJ s = triangleOpposite (heightBits h)
    · rw [D.actEntry_congr_head T J' ν' hJ' J ν hJ t s
          (g := fun x' x => (-triangleOppositeSign (heightBits h)) •
            diskEntry (triangle' h a b c) (triangle h a b c) x' x)
          ((if_neg hi).trans (if_pos hp)),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul,
        hright t s hag hs₀ (.inr ⟨hp.2, hp.1⟩)]
      refine congrArg (· • _) (Eq.symm ((hsign _ hp.1 ?_).trans
        ((signs_mirror _ hv₀ ha _ hs₀).2 hp.2).1))
      exact (congrArg (fun z => (stateOnes z).card) hp.2).trans (place_facts _ hv₀).2.2.2.symm
    · rw [D.actEntry_eq_zero_head T J' ν' hJ' J ν hJ t s ((if_neg hi).trans (if_neg hp)),
        codeEntry_zero, hnone fun e => e.2.elim hi fun e' => hp ⟨e'.2, e'.1⟩]
      exact (smul_zero _).symm
  · have hm : ∀ x y, (MovieStep.thirdStep D T J ν hJ J' ν' hJ').entry x y =
        D.actEntry (LocalStep.r3 h a b c).entry T J ν hJ J' ν' hJ' x y := fun _ _ => rfl
    simp only [hm]
    rw [D.sum_actEntry_comp_actEntry (LocalStep.r3 h a b c).entry Cloc T J ν hJ J' ν' hJ' J ν hJ
      u s]
    obtain ⟨hl, hc⟩ := left_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s hs₀ u
    have hval := fun x => sum_triangleEntry_comp_column h ha hs₀ x
      (C := fun x' => Cloc x' (headState₁ D T J ν hJ s)) fun _ => rfl
    by_cases hu : u = s
    · subst hu
      have hne : ¬ (headState₁ D T J ν hJ u = triangleCircle (heightBits h) ∧
          headState₁ D T J ν hJ u = triangleOpposite (heightBits h)) := fun e =>
        hs₀ (.inr (.inl e.1))
      rw [D.actEntry_congr_head T J ν hJ J ν hJ u u
          (g := fun x x' => cubeDelta (fun u => Cob3l.of ((triangle h a b c).smoothing u)) x x')
          ((hval _).trans ((congrArg (_ + ·) (if_neg hne)).trans (add_zero _))),
        D.actEntry_cubeDelta, cubeDelta_self, codeEntry_id,
        T₀.projectionLink_self (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror,
        Canon.LinkDiagram.SlidTriangle.projectionSign_self, one_smul]
      rfl
    have hnone : ¬(D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν
          hJ s u ∧ headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
        headState₁ D T J ν hJ u = triangleCircle (heightBits h)) →
        T₀.projectionLink (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror
          ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s) =
            none := fun hn =>
      T₀.projectionLink_eq_none (MovieStep.thirdCircle D T J ν hJ J' ν' hJ')
        (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror
        (fun e => hu (hl.1 e)) fun e => hn (hc.1 e)
    rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
      J ν hJ s u) with hag | hag
    swap
    · rw [D.actEntry_eq_zero_of_not_agree T J ν hJ J ν hJ u s fun hus =>
        hag (D.agreeOutside_symm T J ν hJ J ν hJ hus), codeEntry_zero, hnone fun e => hag e.1]
      exact (smul_zero _).symm
    have hne : headState₁ D T J ν hJ u ≠ headState₁ D T J ν hJ s := fun e =>
      hu (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag e.symm).symm
    by_cases hp : headState₁ D T J ν hJ u = triangleCircle (heightBits h) ∧
        headState₁ D T J ν hJ s = triangleOpposite (heightBits h)
    · rw [D.actEntry_congr_head T J ν hJ J ν hJ u s
          (g := fun x x' => triangleOppositeSign (heightBits h) •
            diskEntry (triangle h a b c) (triangle h a b c) x x')
          ((hval _).trans
            ((congrArg₂ (· + ·) (cubeDelta_of_ne _ hne) (if_pos hp)).trans (zero_add _))),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul, hleft u s hag hp.2 hp.1]
      refine congrArg (· • _) (Eq.symm ((Canon.LinkDiagram.SlidTriangle.projectionSign_eq σ
        ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s)).trans ?_))
      have hsigns := numbering_sign_firstRecord D T J ν hJ J' ν' hJ' σ h3 hσ
        (D.agreeOutside_symm T J ν hJ J ν hJ hag)
        ((congrArg (fun z => (stateOnes z).card) hp.1).trans ((place_facts _ hv₀).2.2.2.trans
          (congrArg (fun z => (stateOnes z).card) hp.2).symm))
      refine (congrArg₂ (· * ·) hsigns.2 hsigns.1).trans ?_
      exact (congrArg₂ (· * ·) (congrArg (fun z => placeParity _ _ z _) hp.1)
        (congrArg (fun z => placeSign _ _ z _) hp.1)).trans
          ((signs_mirror _ hv₀ ha _ hs₀).2 hp.2).2
    · rw [D.actEntry_eq_zero_head T J ν hJ J ν hJ u s
          ((hval _).trans
            ((congrArg₂ (· + ·) (cubeDelta_of_ne _ hne) (if_neg hp)).trans (add_zero _))),
        codeEntry_zero, hnone fun e => hp ⟨e.2.2, e.2.1⟩]
      exact (smul_zero _).symm

end BarNatan.OrientedPlanarArcCode

end

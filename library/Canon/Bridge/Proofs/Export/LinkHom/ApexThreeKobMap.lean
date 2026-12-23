/-
The map of a third move of the first configuration at the apex.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleRows
import Canon.Bridge.Proofs.Export.LinkHom.ApexHomotopy
import Canon.Bridge.Proofs.Export.LinkHom.ApexNumbering
import Canon.Bridge.Proofs.Export.LinkHom.PulledJoins

/-!
# The first configuration at the apex

Where the orthogonal layer comes last, the move between the codes renumbered at the apex has the
map that the chain map cut at the apex induces: the row of a state of the retract consists of the
surfaces of the outer points, with the signs of the places of the corners.

## Main results

* `ClarkMorrisonWalker.codeEntry_apexLeft`, `codeEntry_apexRight`: the surfaces;
* `ClarkMorrisonWalker.isKobMap_dressedApex`: the map.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.ReidemeisterThreeData

open Canon.ClarkMorrisonWalker

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') {B : Finset (Fin D.numCrossings)}

/-- Only the state itself and, from a straight one, the changed one are linked on the own side. -/
theorem leftLink_eq_none_of_not (hB : M.InSummand B) {A : Finset (Fin D.numCrossings)}
    (h : ¬(A = B ∨ (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight B ∧
      A = (ClarkMorrisonWalker.Triangle.ofThree M).toggle B)) : M.leftLink B A = none := by
  rw [leftLink, if_neg fun e => h (.inl e), if_neg]
  rintro ⟨hc, hA⟩
  have hs := (three_isStraight_iff M).2 ⟨hc, hB.resolve_left hc⟩
  exact h (.inr ⟨hs, hA.trans (three_toggle_eq M hs).symm⟩)

/-- Only the state at the positions and, from a straight one, the changed one there are linked on
the other side. -/
theorem rightLink_eq_none_of_not (hB : M.InSummand B) {B' : Finset (Fin D'.numCrossings)}
    (h : ¬(B' = B.image (finCongr M.numCrossings_eq) ∨
      (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight B ∧
        B' = ((ClarkMorrisonWalker.Triangle.ofThree M).toggle B).image
          (finCongr M.numCrossings_eq))) : M.rightLink B B' = none := by
  by_cases hc : M.crossingC ∈ B
  · rw [rightLink, if_pos hc]
    exact if_neg fun e => h (.inl e)
  · have hs := (three_isStraight_iff M).2 ⟨hc, hB.resolve_left hc⟩
    rw [rightLink, if_neg hc]
    refine (if_neg fun e => h (.inr ⟨hs, ?_⟩)).trans (if_neg fun e => h (.inl e))
    rw [e, three_toggle_eq M hs, Finset.image_insert,
      Finset.image_erase (finCongr M.numCrossings_eq).injective]
    rfl

end Canon.LinkHomology.ReidemeisterThreeData

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep CategoryTheory
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleTransfer codeEntry codeEntry_id
  codeEntry_zero codeEntry_zsmul stateOnes placeSign codeMap)
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (lastThreeCrossing linkEntry pulledLink pulledSign pulledSign_image_inverse
  MarkedPoint ReidemeisterThreeData)
open Canon.BarNatan (toKobUpToSign)
open Canon.ClarkMorrisonWalker.Triangle (ofThree)
open Triangle (heights apex apexMap)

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
  (hσ : ∀ i, σ ((apexTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
  (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
  (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)

/-- The renumbering of the first code. -/
abbrev apexPre : (firstRecord D T J ν hJ).linkCode.Relabelling
    ((firstRecord D T J ν hJ).linkCode.renumber σ) :=
  (firstRecord D T J ν hJ).linkCode.renumberRelabelling σ

/-- The renumbering back of the second code. -/
abbrev apexPost : ((secondRecord D T J' ν' hJ').linkCode.renumber
      (apexNumbering D T J ν hJ J' ν' hJ' σ h3)).Relabelling
    (secondRecord D T J' ν' hJ').linkCode :=
  SlidTriangle.slidPost (D := (firstRecord D T J ν hJ).linkCode)
    (D' := (secondRecord D T J' ν' hJ').linkCode) (e := triangleCrossing D T J ν hJ J' ν' hJ')
    (thirdCircle D T J ν hJ J' ν' hJ') σ h3

/-- The renamed set of a state of the first composite. -/
abbrev apexSet₁ (s : (firstRecord D T J ν hJ).State) :
    Finset (Fin ((firstRecord D T J ν hJ).linkCode.renumber σ).numCrossings) :=
  ((firstRecord D T J ν hJ).stateSet s).image (apexPre D T J ν hJ σ).crossing

/-- The renamed set of a state of the second composite. -/
abbrev apexSet₂ (t : (secondRecord D T J' ν' hJ').State) :
    Finset (Fin ((secondRecord D T J' ν' hJ').linkCode.renumber
      (apexNumbering D T J ν hJ J' ν' hJ' σ h3)).numCrossings) :=
  ((secondRecord D T J' ν' hJ').stateSet t).image
    (apexPost D T J ν hJ J' ν' hJ' σ h3).inverse.crossing

variable (ha : triangleCircle (heights h) (apex h) = false)

/-- The move between the renumbered codes. -/
abbrev apexData : ReidemeisterThreeData ((firstRecord D T J ν hJ).linkCode.renumber σ)
    ((secondRecord D T J' ν' hJ').linkCode.renumber
      (apexNumbering D T J ν hJ J' ν' hJ' σ h3)) :=
  (apexTriangle D T J ν hJ J' ν' hJ').renumberedData (thirdCircle D T J ν hJ J' ν' hJ')
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
    (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha)

/-- The retract, the targets on the own side and those across, in the hole. -/
theorem apex_states (s : (firstRecord D T J ν hJ).State) :
    ((apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).InSummand (apexSet₁ D T J ν hJ σ s) ↔
      Triangle.IsRetractState h (pieceState (withActive (triangle h a b c) T) s 0)) ∧
    (∀ u, (apexSet₁ D T J ν hJ σ u = apexSet₁ D T J ν hJ σ s ∨
        (ofThree (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).IsStraight (apexSet₁ D T J ν hJ σ s) ∧
          apexSet₁ D T J ν hJ σ u =
            (ofThree (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).toggle
              (apexSet₁ D T J ν hJ σ s)) ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
        Triangle.IncludesTo h (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle h a b c) T) u 0)) ∧
    ∀ t, (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).InSummand (apexSet₁ D T J ν hJ σ s) →
      ((apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t = (apexSet₁ D T J ν hJ σ s).image
          (finCongr (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).numCrossings_eq) ∨
        (ofThree (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).IsStraight (apexSet₁ D T J ν hJ σ s) ∧
          apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t =
            ((ofThree (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).toggle
              (apexSet₁ D T J ν hJ σ s)).image
              (finCongr (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).numCrossings_eq)) ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
        Triangle.SlidesTo h (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0)) := by
  have hU := isHoleTriangle_three D T J ν hJ J' ν' hJ' σ h3 hσ ha
  refine ⟨(Canon.ClarkMorrisonWalker.three_inSummand_iff _).symm.trans (hU.inSummand_iff s),
    fun u => ?_, fun t hs => ?_⟩
  · refine Iff.trans (or_congr_left ⟨fun e => ?_, fun e => by rw [e]⟩) (hU.includesTo_iff σ s u)
    exact (firstRecord D T J ν hJ).stateEquiv.injective
      (Finset.image_injective (apexPre D T J ν hJ σ).crossing.injective e)
  · have e : apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t = ((secondRecord D T J' ν' hJ').stateSet t).image
        (apexNumbering D T J ν hJ J' ν' hJ' σ h3) :=
      (SlidTriangle.image_slidPost_inverse _ σ h3 _).symm
    rw [e]
    exact hU.slidesTo_iff σ s t ((Canon.ClarkMorrisonWalker.three_inSummand_iff _).2 hs)

/-- The outer points linked to themselves, pulled back. -/
theorem apex_keepLink (p q : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram) :
    (∃ q₀, (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).keepLink
        ((apexPre D T J ν hJ σ).point p) q₀ ∧ q = (apexPre D T J ν hJ σ).inverse.point q₀) ↔
      IsOffInner D T J ν hJ p ∧
        q = D.actPoint (OrientedTangleDiagram.DartTransfer.refl (triangle h a b c))
          (OrientedTangleDiagram.DartTransfer.refl (triangle h a b c)).dart T J ν hJ J ν hJ p := by
  have ho := (isHoleStates_three D T J ν hJ J' ν' hJ' σ h3 hσ ha).outer_iff p
  have hj := ((apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).isOuterPoint_oldSides_iff
    ((apexPre D T J ν hJ σ).point p)).symm.trans ho
  rw [D.actPoint_refl]
  constructor
  · rintro ⟨q₀, ⟨hp, rfl⟩, rfl⟩
    refine ⟨hj.1 hp, ?_⟩
    refine Eq.trans (congrArg _ ?_) ((apexPre D T J ν hJ σ).point_inverse_point p)
    generalize (apexPre D T J ν hJ σ).point p = z
    rcases z with x | k <;> rfl
  · rintro ⟨hp, rfl⟩
    refine ⟨_, ⟨hj.2 hp, rfl⟩, ?_⟩
    refine ((apexPre D T J ν hJ σ).point_inverse_point q).symm.trans (congrArg _ ?_)
    generalize (apexPre D T J ν hJ σ).point q = z
    rcases z with x | k <;> rfl

/-- The outer points linked to where they slide, pulled back. -/
theorem apex_slideLink (p : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram)
    (q : MarkedPoint (secondRecord D T J' ν' hJ').linkCode.toUnorientedDiagram) :
    (∃ q₀, (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).slideLink
        ((apexPre D T J ν hJ σ).point p) q₀ ∧
          q = (apexPost D T J ν hJ J' ν' hJ' σ h3).point q₀) ↔
      IsOffInner D T J ν hJ p ∧ q = D.actPoint (triangleTransfer h a b c)
        (triangleTransfer h a b c).dart T J ν hJ J' ν' hJ' p := by
  have hU := isHoleStates_three D T J ν hJ J' ν' hJ' σ h3 hσ ha
  have hj := ((apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).isOuterPoint_oldSides_iff
    ((apexPre D T J ν hJ σ).point p)).symm.trans (hU.outer_iff p)
  have hs : (apexPost D T J ν hJ J' ν' hJ' σ h3).point (Sum.map
      (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).slideEquiv
      (finCongr (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).numFreeCircles_eq)
      ((apexPre D T J ν hJ σ).point p)) =
      D.actPoint (triangleTransfer h a b c) (triangleTransfer h a b c).dart T J ν hJ J' ν' hJ'
        p := by
    rw [← ReidemeisterThreeData.slidPoint_eq_map]
    refine (congrArg _ (hU.slide_eq p)).trans ?_
    rw [apexPost, ← SlidTriangle.slidRenumber_inverse]
    exact Canon.LinkDiagram.Relabelling.point_inverse_point _ _
  constructor
  · rintro ⟨q₀, ⟨hp, rfl⟩, rfl⟩
    exact ⟨hj.1 hp, hs⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨_, ⟨hj.2 hp, rfl⟩, hs.symm⟩

/-- **The disks from the straight state to the state with the circle** are the link of the
correction. -/
theorem codeEntry_apexLeft (s u : (firstRecord D T J ν hJ).State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u)
    (hs : pieceState (withActive (triangle h a b c) T) s 0 = Triangle.straightState h)
    (hu : pieceState (withActive (triangle h a b c) T) u 0 = triangleCircle (heights h)) :
    codeEntry hX hX (D.actEntry (diskEntry (triangle h a b c) (triangle h a b c)) T J ν hJ J ν
        hJ s u) =
      linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode) hX hX
        ((firstRecord D T J ν hJ).stateSet s) ((firstRecord D T J ν hJ).stateSet u)
        (pulledLink (apexPre D T J ν hJ σ) (apexPre D T J ν hJ σ).inverse
          ((apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).leftLink
            (apexSet₁ D T J ν hJ σ s) (apexSet₁ D T J ν hJ σ u))) := by
  have hU := isHoleTriangle_three D T J ν hJ J' ν' hJ' σ h3 hσ ha
  have hstr : (ofThree (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).IsStraight
      (apexSet₁ D T J ν hJ σ s) := (hU.isStraight_iff s).2 hs
  have htog := (((apex_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s).2.1 u).2
    ⟨hag, .inr ⟨hs, hu⟩⟩).resolve_left fun e =>
      (Triangle.cornerIndex_facts h).2.2.2 (hs.symm.trans ((congrArg
        (fun z => pieceState (withActive (triangle h a b c) T) z 0)
        ((firstRecord D T J ν hJ).stateEquiv.injective
          (Finset.image_injective (apexPre D T J ν hJ σ).crossing.injective e)).symm).trans hu))
  obtain ⟨R, hR, hj⟩ := (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).exists_leftLink_circleJoins hstr
  rw [← htog.2] at hR hj
  rw [hR, Export.linkEntry_pulledLink_congr (apexPre D T J ν hJ σ)
    (apexPre D T J ν hJ σ).inverse rfl
    (Canon.LinkHomology.image_inverse_image (apexPre D T J ν hJ σ) _).symm hj
    (apex_keepLink D T J ν hJ J' ν' hJ' σ h3 hσ ha)]
  refine Export.codeEntry_actEntry_offInner D
    (OrientedTangleDiagram.DartTransfer.refl (triangle h a b c)) T J ν hJ J ν hJ hX hX
    (OrientedTangleDiagram.loops_triangle h a b c) rfl hag ?_
  rw [hs, hu]
  exact ((Triangle.joinsArcs_apex h (.inr rfl)).2.2 rfl).1

/-- **The disks between the two triangles** are the links of the move. -/
theorem codeEntry_apexRight (s : (firstRecord D T J ν hJ).State)
    (t : (secondRecord D T J' ν' hJ').State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t)
    (hs : Triangle.IsRetractState h (pieceState (withActive (triangle h a b c) T) s 0))
    (hst : Triangle.SlidesTo h (pieceState (withActive (triangle h a b c) T) s 0)
      (pieceState (withActive (triangle' h a b c) T) t 0)) :
    codeEntry hX hY (D.actEntry (diskEntry (triangle h a b c) (triangle' h a b c)) T J ν hJ J'
        ν' hJ' s t) =
      linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode) hX hY
        ((firstRecord D T J ν hJ).stateSet s) ((secondRecord D T J' ν' hJ').stateSet t)
        (pulledLink (apexPre D T J ν hJ σ) (apexPost D T J ν hJ J' ν' hJ' σ h3)
          ((apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).rightLink (apexSet₁ D T J ν hJ σ s)
            (apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t))) := by
  obtain ⟨hsum, -, hslide⟩ := apex_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s
  have hB := hsum.2 hs
  obtain ⟨R, hR, hj⟩ : ∃ R, (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).rightLink
        (apexSet₁ D T J ν hJ σ s) (apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t) = some R ∧
      Canon.ClarkMorrisonWalker.circleJoins (apexSet₁ D T J ν hJ σ s)
          (apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t) R =
        Canon.ClarkMorrisonWalker.circleJoins (apexSet₁ D T J ν hJ σ s)
          (apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t)
          (apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha).slideLink := by
    rcases (hslide t hB).2 ⟨hag, hst⟩ with e | ⟨hstr, e⟩
    · rw [e]
      rcases (Canon.ClarkMorrisonWalker.three_inSummand_iff _).2 hB with hi | hstr
      · exact ReidemeisterThreeData.exists_rightLink_circleJoins_of_inIsotopyLayer _ hi
      · exact (ReidemeisterThreeData.exists_rightLink_circleJoins_of_isStraight _ hstr).2
    · rw [e]
      exact (ReidemeisterThreeData.exists_rightLink_circleJoins_of_isStraight _ hstr).1
  rw [hR, Export.linkEntry_pulledLink_congr (apexPre D T J ν hJ σ)
    (apexPost D T J ν hJ J' ν' hJ' σ h3) rfl
    (Canon.LinkHomology.image_image_inverse (apexPost D T J ν hJ J' ν' hJ' σ h3) _).symm hj
    (apex_slideLink D T J ν hJ J' ν' hJ' σ h3 hσ ha)]
  refine Export.codeEntry_actEntry_offInner D (triangleTransfer h a b c) T J ν hJ J' ν' hJ' hX hY
    (OrientedTangleDiagram.loops_triangle h a b c)
    (OrientedTangleDiagram.numNegative_triangle_eq h _ _ rfl rfl) hag ?_
  rcases hst with e | ⟨e, e'⟩
  · rw [e]
    exact (Triangle.joinsArcs_apex h hs).1
  · rw [e, e']
    exact ((Triangle.joinsArcs_apex h (.inr rfl)).2.2 rfl).2.2.1

/-- The chain map cut at the apex, between the triangles with their directions. -/
abbrev apexEntry (x : (triangle h a b c).State) (y : (triangle' h a b c).State) :
    Cob3l.of ((triangle h a b c).smoothing x) ⟶ Cob3l.of ((triangle' h a b c).smoothing y) :=
  apexMap h x y

/-- The map of the two composites that it induces. -/
abbrev apexBracketMap (so : LinearOrder (firstRecord D T J ν hJ).State)
    (so' : LinearOrder (secondRecord D T J' ν' hJ').State) :=
  bracketMap (firstRecord D T J ν hJ) (secondRecord D T J' ν' hJ') so so'
    (D.actEntry (apexEntry (h := h) (a := a) (b := b) (c := c)) T J ν hJ J' ν' hJ')
    (D.isChainMap_actEntry (apexEntry (h := h) (a := a) (b := b) (c := c)) T J ν hJ J' ν' hJ'
      (Triangle.isChainMap_apexMap h a b c))

variable {so : LinearOrder (firstRecord D T J ν hJ).State}
  {so' : LinearOrder (secondRecord D T J' ν' hJ').State}

set_option maxHeartbeats 1600000 in
/-- **The map of a third move of the first configuration at the apex.** -/
theorem isKobMap_dressedApex :
    ((apexTriangle D T J ν hJ J' ν' hJ').dressedThree (thirdCircle D T J ν hJ J' ν' hJ')
        (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
        (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha)).IsKobMap hX hY
      ((toKobUpToSign ℤ).map (codeMap hX hY so so'
        (apexBracketMap D T J ν hJ J' ν' hJ' so so'))) := by
  let M := apexData D T J ν hJ J' ν' hJ' σ h3 hσ ha
  let Rloc : ∀ (x x' : (triangle h a b c).State),
      Cob3l.of ((triangle h a b c).smoothing x) ⟶ Cob3l.of ((triangle h a b c).smoothing x') :=
    fun x x' => cubeDelta (fun u => Cob3l.of ((triangle h a b c).smoothing u)) x x' +
      if x = Triangle.straightState h ∧ x' = triangleCircle (heights h) then
        diskEntry (triangle h a b c) (triangle h a b c) x x' else 0
  obtain ⟨-, -, hcard, hsc⟩ := Triangle.cornerIndex_facts h
  refine OrientedTangleDiagram.isKobMap_three_of_rows hX hY _ _ (apexPre D T J ν hJ σ)
    (apexPost D T J ν hJ J' ν' hJ' σ h3)
    (SlidTriangle.isPlanar_of_relabelling (apexPre D T J ν hJ σ).inverse hX)
    (SlidTriangle.isPlanar_of_relabelling (apexPost D T J ν hJ J' ν' hJ' σ h3) hY) 1 M
    fun s hs => ?_
  obtain ⟨hsum, hincl, hslide⟩ := apex_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s
  have hs₀ := hsum.1 hs
  have hsigns := Triangle.signs_apex h ha _ hs₀
  refine ⟨1, fun u => D.actEntry Rloc T J ν hJ J ν hJ s u, fun u => ?_, fun t _ => ?_⟩
  · beta_reduce
    rw [one_smul]
    by_cases hu : u = s
    · subst hu
      have hne : ¬ (pieceState (withActive (triangle h a b c) T) u 0 = Triangle.straightState h ∧
          pieceState (withActive (triangle h a b c) T) u 0 = triangleCircle (heights h)) :=
        fun e => hsc (e.1.symm.trans e.2)
      rw [D.actEntry_congr_head T J ν hJ J ν hJ u u
          (g := fun x x' => cubeDelta (fun u => Cob3l.of ((triangle h a b c).smoothing u)) x x')
          ((congrArg (_ + ·) (if_neg hne)).trans (add_zero _)),
        D.actEntry_cubeDelta, cubeDelta_self, codeEntry_id,
        show M.leftLink (apexSet₁ D T J ν hJ σ u) (apexSet₁ D T J ν hJ σ u) = _ from if_pos rfl]
      have h1 : pulledSign (apexPre D T J ν hJ σ) (apexPre D T J ν hJ σ).inverse
          ((firstRecord D T J ν hJ).stateSet u) (apexSet₁ D T J ν hJ σ u) = 1 :=
        (pulledSign_image_inverse (apexPre D T J ν hJ σ) (apexPre D T J ν hJ σ).inverse _ _).trans
          (Even.neg_one_pow (Even.add_self _))
      rw [h1, one_smul, Canon.LinkHomology.pulledLink_eq]
      rfl
    by_cases hp : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ
          s u ∧
        pieceState (withActive (triangle h a b c) T) s 0 = Triangle.straightState h ∧
        pieceState (withActive (triangle h a b c) T) u 0 = triangleCircle (heights h)
    · obtain ⟨hag, hp⟩ := hp
      have hne : pieceState (withActive (triangle h a b c) T) s 0 ≠
          pieceState (withActive (triangle h a b c) T) u 0 := fun e =>
        hu (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag e).symm
      rw [D.actEntry_congr_head T J ν hJ J ν hJ s u
          (g := diskEntry (triangle h a b c) (triangle h a b c))
          ((congrArg₂ (· + ·) (cubeDelta_of_ne _ hne) (if_pos hp)).trans (zero_add _)),
        codeEntry_apexLeft D T J ν hJ J' ν' hJ' σ h3 hσ hX ha s u hag hp.1 hp.2]
      have h1 : pulledSign (apexPre D T J ν hJ σ) (apexPre D T J ν hJ σ).inverse
          ((firstRecord D T J ν hJ).stateSet s) (apexSet₁ D T J ν hJ σ u) = 1 := by
        refine (pulledSign_image_inverse (apexPre D T J ν hJ σ)
          (apexPre D T J ν hJ σ).inverse _ _).trans
          ((apex_sign_firstRecord D T J ν hJ J' ν' hJ' σ h3 hσ hag ?_).1.trans ?_)
        · rw [hp.1, hp.2]
          exact hcard.symm
        · rw [hp.2]
          exact (hsigns.2 hp.1).1
      rw [h1, one_smul]
    · have hnone : M.leftLink (apexSet₁ D T J ν hJ σ s) (apexSet₁ D T J ν hJ σ u) = none :=
        ReidemeisterThreeData.leftLink_eq_none_of_not M hs fun e => by
          obtain ⟨hag, e | e⟩ := (hincl u).1 e
          · exact hu (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag e.symm).symm
          · exact hp ⟨hag, e⟩
      rw [hnone]
      refine (smul_zero _).trans (Eq.symm ?_)
      refine (congrArg (codeEntry hX hX) ?_).trans (codeEntry_zero hX hX)
      rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
        J ν hJ s u) with hag | hag
      · refine D.actEntry_eq_zero_head T J ν hJ J ν hJ s u
          ((congrArg₂ (· + ·) (cubeDelta_of_ne _ fun e => hu ?_)
            (if_neg fun e => hp ⟨hag, e⟩)).trans (add_zero _))
        exact (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag e).symm
      · exact D.actEntry_eq_zero_of_not_agree T J ν hJ J ν hJ s u hag
  · rw [one_smul, D.sum_actEntry_comp_actEntry Rloc (apexEntry (h := h) (a := a) (b := b) (c := c)) T J ν hJ J ν hJ J'
      ν' hJ' s t, Units.val_one, one_mul]
    rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ
          J' ν' hJ' s t ∧
        Triangle.SlidesTo h (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0)) with hp | hp
    · obtain ⟨hag, hst⟩ := hp
      rw [D.actEntry_congr_head T J ν hJ J' ν' hJ' s t
          (g := fun x x' => Triangle.apexSign h (pieceState (withActive (triangle h a b c) T) s 0) •
            diskEntry (triangle h a b c) (triangle' h a b c) x x')
          ((Triangle.sum_retract_comp_apexMap h ha hs₀ _).trans (if_pos hst)),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul,
        codeEntry_apexRight D T J ν hJ J' ν' hJ' σ h3 hσ hX hY ha s t hag hs₀ hst]
      refine congrArg (· • _) (Eq.symm ?_)
      refine (pulledSign_image_inverse (apexPre D T J ν hJ σ)
        (apexPost D T J ν hJ J' ν' hJ' σ h3) _ _).trans
        ((apex_sign_secondRecord D T J ν hJ J' ν' hJ' σ h3 hσ hag ?_).1.trans ?_)
      · rcases hst with e | ⟨e, e'⟩
        · rw [e]
          exact ((Triangle.cornerIndex_facts h).2.1 _ hs₀).symm
        · rw [e, e']
          exact hcard.symm
      · rcases hst with e | ⟨e, e'⟩
        · rw [e]
          exact hsigns.1
        · rw [e']
          exact (hsigns.2 e).2
    · rw [ReidemeisterThreeData.rightLink_eq_none_of_not M hs fun e => hp ((hslide t hs).1 e)]
      refine (congrArg (codeEntry hX hY) ?_).trans
        ((codeEntry_zero hX hY).trans (smul_zero _).symm)
      rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ
        J' ν' hJ' s t) with hag | hag
      · exact D.actEntry_eq_zero_head T J ν hJ J' ν' hJ' s t
          ((Triangle.sum_retract_comp_apexMap h ha hs₀ _).trans (if_neg fun e => hp ⟨hag, e⟩))
      · exact D.actEntry_eq_zero_of_not_agree T J ν hJ J' ν' hJ' s t hag

end ClarkMorrisonWalker

end

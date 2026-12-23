/-
The map of a third move of the second configuration at the apex.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ApexThreeKobMap

/-!
# The second configuration at the apex

Where the orthogonal layer comes first, the move between the mirror images of the codes renumbered
at the apex has the map that the chain map cut at the apex induces: the column of a state of the
retract consists of the surfaces of the outer points, with the signs of the places of the corners.

## Main results

* `ClarkMorrisonWalker.codeEntry_apexProjection`, `codeEntry_apexColumn`: the surfaces;
* `ClarkMorrisonWalker.isKobMap_dressedMirrorApex`: the map.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.ReidemeisterThreeData

open Canon.ClarkMorrisonWalker

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)
  {J : Finset (Fin D.numCrossings)}

/-- The straight states of the switched triangle are the complements of those of the triangle. -/
theorem isStraight_of_compl
    (h : (ClarkMorrisonWalker.Triangle.ofThree M).IsStraight (Jᶜ : Finset (Fin D.numCrossings))) :
    (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J :=
  (mirrorThree_isStraight_iff M).2 ((three_isStraight_iff M).1 h)

/-- Only the state itself and, from a straight one, the changed one are linked on the own side of
the mirror image. -/
theorem mirror_leftLink_eq_none
    (hJ : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).InSummand J)
    {A : Finset (Fin D.numCrossings)}
    (h : ¬(A = J ∨ (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J ∧
      A = (ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J)) :
    M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D.numCrossings)) = none := by
  refine M.leftLink_eq_none_of_not ((mirrorThree_inSummand_iff M).1 hJ) fun e => h ?_
  rcases e with e | ⟨hs, e⟩
  · exact .inl (compl_injective e)
  · refine .inr ⟨M.isStraight_of_compl hs, compl_injective ?_⟩
    exact e.trans (M.toggle_compl (M.isStraight_of_compl hs)).symm

/-- Only the state at the positions and, from a straight one, the changed one there are linked on
the other side of the mirror image. -/
theorem mirror_rightLink_eq_none
    (hJ : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).InSummand J)
    {B' : Finset (Fin D'.numCrossings)}
    (h : ¬(B' = J.image (ClarkMorrisonWalker.Triangle.ofMirrorThree M).position ∨
      (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J ∧
        B' = ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J).image
          (ClarkMorrisonWalker.Triangle.ofMirrorThree M).position)) :
    M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (B'ᶜ : Finset (Fin D'.numCrossings)) = none := by
  refine M.rightLink_eq_none_of_not ((mirrorThree_inSummand_iff M).1 hJ) fun e => h ?_
  rcases e with e | ⟨hs, e⟩
  · exact .inl (compl_injective (e.trans (mirrorThree_compl_image M J).symm))
  · refine .inr ⟨M.isStraight_of_compl hs, compl_injective ?_⟩
    refine (e.trans ?_).trans (mirrorThree_compl_image M _).symm
    exact congrArg (Finset.image _) (M.toggle_compl (M.isStraight_of_compl hs)).symm

/-- The slide of the switched triangle, on points. -/
theorem mirrorSlide_eq_map (p : MarkedPoint D.toUnorientedDiagram) :
    (ClarkMorrisonWalker.Triangle.ofMirrorThree M).slide p =
      Sum.map M.mirrorSlideEquiv (finCongr M.numFreeCircles_eq) p := by
  rcases p with x | k
  · show mirrorPoint D' (M.slidPoint (Sum.inl _)) = _
    rw [M.slidPoint_inl]
    rfl
  · rfl

/-- The links across of the mirror image, pulled back and turned round. -/
theorem mirrorSlideLink_pulled_iff {X Y : LinkDiagram} (pre : X.Relabelling D)
    (post : D'.Relabelling Y)
    {out : MarkedPoint X.toUnorientedDiagram → Prop}
    {act : MarkedPoint X.toUnorientedDiagram → MarkedPoint Y.toUnorientedDiagram}
    (hout : ∀ x, IsOuterPoint (ClarkMorrisonWalker.Triangle.ofMirrorThree M).sides (pre.point x) ↔
      out x)
    (hslide : ∀ x, post.point ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).slide (pre.point x)) =
      act x) (p : MarkedPoint Y.toUnorientedDiagram) (q : MarkedPoint X.toUnorientedDiagram) :
    (∃ q₀, M.mirrorSlideLink q₀ (post.inverse.point p) ∧ q = pre.inverse.point q₀) ↔
      out q ∧ p = act q := by
  have hj := fun x => (M.isOuterPoint_mirror_oldSides_iff (pre.point x)).symm.trans (hout x)
  constructor
  · rintro ⟨q₀, ⟨hq, he⟩, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x, pre.point x = q₀ := ⟨_, pre.point_point_inverse q₀⟩
    rw [pre.point_inverse_point]
    refine ⟨(hj x).1 hq, ?_⟩
    rw [← hslide, M.mirrorSlide_eq_map]
    exact (post.point_point_inverse p).symm.trans (congrArg post.point he)
  · rintro ⟨hq, rfl⟩
    refine ⟨pre.point q, ⟨(hj q).2 hq, ?_⟩, (pre.point_inverse_point q).symm⟩
    rw [← hslide, M.mirrorSlide_eq_map]
    exact post.point_inverse_point _

/-- From a state of the retract the links across of the mirror image join what outer points join. -/
theorem exists_mirror_rightLink_of_inSummand
    (hJ : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).InSummand J)
    {B' : Finset (Fin D'.numCrossings)}
    (h : B' = J.image (ClarkMorrisonWalker.Triangle.ofMirrorThree M).position ∨
      (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight J ∧
        B' = ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle J).image
          (ClarkMorrisonWalker.Triangle.ofMirrorThree M).position) :
    ∃ R, M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (B'ᶜ : Finset (Fin D'.numCrossings)) = some R ∧
      circleJoins J B' (mirrorLink R) = circleJoins J B' M.mirrorSlideLink := by
  rcases h with e | ⟨hs, e⟩
  · rcases hJ with hi | hs
    · rw [e]
      exact M.exists_rightLink_circleJoins_mirror_of_inIsotopyLayer hi
    · exact M.exists_rightLink_circleJoins_mirror_of_isStraight hs (.inl e)
  · exact M.exists_rightLink_circleJoins_mirror_of_isStraight hs (.inr e)

/-- From a state of the retract the links across of the mirror image, pulled back and turned
round, span what outer points linked to where they slide do. -/
theorem linkEntry_mirror_rightLink {X Y : LinkDiagram} (pre : X.Relabelling D)
    (post : D'.Relabelling Y) {S : Finset (Fin X.numCrossings)} {S' : Finset (Fin Y.numCrossings)}
    {hX : (VirtualTangleDiagram.ofLinkDiagram X).IsPlanar}
    {hY : (VirtualTangleDiagram.ofLinkDiagram Y).IsPlanar}
    {out : MarkedPoint X.toUnorientedDiagram → Prop}
    {act : MarkedPoint X.toUnorientedDiagram → MarkedPoint Y.toUnorientedDiagram}
    (hout : ∀ x, IsOuterPoint (ClarkMorrisonWalker.Triangle.ofMirrorThree M).sides (pre.point x) ↔
      out x)
    (hslide : ∀ x, post.point ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).slide (pre.point x)) =
      act x)
    (hJ : (ClarkMorrisonWalker.Triangle.ofMirrorThree M).InSummand (S.image pre.crossing))
    (h : S'.image post.inverse.crossing =
        (S.image pre.crossing).image (ClarkMorrisonWalker.Triangle.ofMirrorThree M).position ∨
      (ClarkMorrisonWalker.Triangle.ofMirrorThree M).IsStraight (S.image pre.crossing) ∧
        S'.image post.inverse.crossing =
          ((ClarkMorrisonWalker.Triangle.ofMirrorThree M).toggle (S.image pre.crossing)).image
            (ClarkMorrisonWalker.Triangle.ofMirrorThree M).position) :
    linkEntry ℤ hY hX S' S (pulledLink post.inverse pre.inverse ((mirrorLinks (M.rightLink
        ((S.image pre.crossing)ᶜ : Finset (Fin D.numCrossings))
        ((S'.image post.inverse.crossing)ᶜ : Finset (Fin D'.numCrossings)))).map flip)) =
      linkEntry ℤ hY hX S' S (some fun p q => out q ∧ p = act q) := by
  obtain ⟨R, hR, hj⟩ := M.exists_mirror_rightLink_of_inSummand hJ h
  erw [hR]
  exact Export.linkEntry_pulledLink_mirror_congr post.inverse pre.inverse rfl
    (image_inverse_image pre S).symm hj (M.mirrorSlideLink_pulled_iff pre post hout hslide)

end Canon.LinkHomology.ReidemeisterThreeData

namespace Canon.LinkDiagram.SlidTriangle

open LinkHomology

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (T : D.SlidTriangle (D.edgeAlong e))
  (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ k, D'.isPositive (e k) = D.isPositive k)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
  (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)
  (hmirror : (T.mirrorTriangle hsign).StartsStandard)

/-- The switched triangle between the renumbered codes. -/
abbrev mirrorApex : Canon.ClarkMorrisonWalker.Triangle (D.renumber σ)
    (D'.renumber (slidNumbering σ h3 (e := e))) :=
  Canon.ClarkMorrisonWalker.Triangle.ofMirrorThree (T.mirrorThreeData π hsign σ h3 hσ hmirror)

variable {C : Finset (Fin D.numCrossings)} {U : Finset (Fin D'.numCrossings)}

/-- The states of the summand, facing the second configuration. -/
theorem inSummand_mirrorApex (h : lastThreeCrossing h3 2 ∈ mirrorFirst σ C ∨
    (lastThreeCrossing h3 0 ∈ mirrorFirst σ C ∧ lastThreeCrossing h3 1 ∉ mirrorFirst σ C)) :
    (T.mirrorApex π hsign σ h3 hσ hmirror).InSummand (C.image (D.renumberRelabelling σ).crossing) :=
  (Canon.ClarkMorrisonWalker.mirrorThree_inSummand_iff _).2 h

variable (hC : (T.mirrorApex π hsign σ h3 hσ hmirror).InSummand
  (C.image (D.renumberRelabelling σ).crossing))

include hC

/-- States off the targets are not linked to a state of the summand. -/
theorem columnLink_eq_none_of_not
    (h : ¬(U.image (slidPost π σ h3 (e := e)).inverse.crossing =
        (C.image (D.renumberRelabelling σ).crossing).image
          (T.mirrorApex π hsign σ h3 hσ hmirror).position ∨
      (T.mirrorApex π hsign σ h3 hσ hmirror).IsStraight (C.image (D.renumberRelabelling σ).crossing) ∧
        U.image (slidPost π σ h3 (e := e)).inverse.crossing =
          ((T.mirrorApex π hsign σ h3 hσ hmirror).toggle
            (C.image (D.renumberRelabelling σ).crossing)).image
              (T.mirrorApex π hsign σ h3 hσ hmirror).position)) :
    T.columnLink π hsign σ h3 hσ hmirror U C = none := by
  unfold columnLink
  erw [(T.mirrorThreeData π hsign σ h3 hσ hmirror).mirror_rightLink_eq_none hC h]
  rfl

/-- States off the targets on the own side are not linked to a state of the summand. -/
theorem projectionLink_eq_none_of_not {B : Finset (Fin D.numCrossings)}
    (h : ¬(B.image (D.renumberRelabelling σ).crossing = C.image (D.renumberRelabelling σ).crossing ∨
      (T.mirrorApex π hsign σ h3 hσ hmirror).IsStraight (C.image (D.renumberRelabelling σ).crossing) ∧
        B.image (D.renumberRelabelling σ).crossing =
          (T.mirrorApex π hsign σ h3 hσ hmirror).toggle
            (C.image (D.renumberRelabelling σ).crossing))) :
    T.projectionLink π hsign σ h3 hσ hmirror B C = none := by
  unfold projectionLink
  erw [(T.mirrorThreeData π hsign σ h3 hσ hmirror).mirror_leftLink_eq_none hC h]
  rfl

/-- **The column of a state of the summand** is spanned by outer points linked to where they
slide. -/
theorem linkEntry_columnLink {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
    {out : MarkedPoint D.toUnorientedDiagram → Prop}
    {act : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hout : ∀ x, Canon.ClarkMorrisonWalker.IsOuterPoint
      (T.mirrorApex π hsign σ h3 hσ hmirror).sides ((D.renumberRelabelling σ).point x) ↔ out x)
    (hslide : ∀ x, (slidPost π σ h3 (e := e)).point ((T.mirrorApex π hsign σ h3 hσ hmirror).slide
      ((D.renumberRelabelling σ).point x)) = act x)
    (h : U.image (slidPost π σ h3 (e := e)).inverse.crossing =
        (C.image (D.renumberRelabelling σ).crossing).image
          (T.mirrorApex π hsign σ h3 hσ hmirror).position ∨
      (T.mirrorApex π hsign σ h3 hσ hmirror).IsStraight (C.image (D.renumberRelabelling σ).crossing) ∧
        U.image (slidPost π σ h3 (e := e)).inverse.crossing =
          ((T.mirrorApex π hsign σ h3 hσ hmirror).toggle
            (C.image (D.renumberRelabelling σ).crossing)).image
              (T.mirrorApex π hsign σ h3 hσ hmirror).position) :
    linkEntry ℤ hD' hD U C (T.columnLink π hsign σ h3 hσ hmirror U C) =
      linkEntry ℤ hD' hD U C (some fun p q => out q ∧ p = act q) :=
  (T.mirrorThreeData π hsign σ h3 hσ hmirror).linkEntry_mirror_rightLink
    (D.renumberRelabelling σ) (slidPost π σ h3 (e := e)) hout hslide hC h

omit hC in
/-- **The correction on the own side** is spanned by outer points linked to themselves. -/
theorem linkEntry_projectionLink {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {out : MarkedPoint D.toUnorientedDiagram → Prop}
    (hout : ∀ x, Canon.ClarkMorrisonWalker.IsOuterPoint
      (T.mirrorApex π hsign σ h3 hσ hmirror).sides ((D.renumberRelabelling σ).point x) ↔ out x)
    {B : Finset (Fin D.numCrossings)}
    (hs : (T.mirrorApex π hsign σ h3 hσ hmirror).IsStraight
      (C.image (D.renumberRelabelling σ).crossing))
    (h : B.image (D.renumberRelabelling σ).crossing =
      (T.mirrorApex π hsign σ h3 hσ hmirror).toggle (C.image (D.renumberRelabelling σ).crossing)) :
    linkEntry ℤ hD hD B C (T.projectionLink π hsign σ h3 hσ hmirror B C) =
      linkEntry ℤ hD hD B C (some fun p q => out q ∧ p = q) := by
  obtain ⟨R, hR, hj⟩ :=
    (T.mirrorThreeData π hsign σ h3 hσ hmirror).exists_leftLink_circleJoins_mirror hs
  rw [← h] at hR hj
  unfold projectionLink
  erw [hR]
  refine Export.linkEntry_pulledLink_mirror_congr (D.renumberRelabelling σ)
    (D.renumberRelabelling σ).inverse rfl (image_inverse_image _ C).symm hj fun p q => ?_
  have hj' := fun x =>
    ((T.mirrorThreeData π hsign σ h3 hσ hmirror).isOuterPoint_mirror_oldSides_iff
      ((D.renumberRelabelling σ).point x)).symm.trans (hout x)
  have hmap : ∀ z : MarkedPoint (D.renumber σ).toUnorientedDiagram,
      Sum.map (Equiv.refl _) (Equiv.refl _) z = z := by rintro (x | k) <;> rfl
  constructor
  · rintro ⟨q₀, ⟨hq, he⟩, rfl⟩
    have e : q₀ = (D.renumberRelabelling σ).point p := (he.trans (hmap q₀)).symm
    subst e
    rw [(D.renumberRelabelling σ).point_inverse_point]
    exact ⟨(hj' p).1 hq, rfl⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨(D.renumberRelabelling σ).point p, ⟨(hj' p).2 hq, (hmap _).symm⟩,
      ((D.renumberRelabelling σ).point_inverse_point p).symm⟩

end Canon.LinkDiagram.SlidTriangle

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep CategoryTheory
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleTransfer codeEntry codeEntry_id
  codeEntry_zero codeEntry_zsmul stateOnes placeSign placeParity codeMap)
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkDiagram.SlidTriangle (columnSign projectionSign)
open Canon.LinkHomology (lastThreeCrossing linkEntry pulledLink MarkedPoint ReidemeisterThreeData
  mirrorLinks)
open Canon.BarNatan (toKobUpToSign)
open Canon.ClarkMorrisonWalker.Triangle (ofMirrorThree)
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

variable (ha : triangleCircle (heights h) (apex h) = true)

/-- The move between the mirror images of the renumbered codes. -/
abbrev apexMirrorData : ReidemeisterThreeData ((firstRecord D T J ν hJ).linkCode.renumber σ).mirror
    ((secondRecord D T J' ν' hJ').linkCode.renumber
      (apexNumbering D T J ν hJ J' ν' hJ' σ h3)).mirror :=
  (apexTriangle D T J ν hJ J' ν' hJ').mirrorThreeData (thirdCircle D T J ν hJ J' ν' hJ')
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
    (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)

/-- The retract, the targets on the own side and those across, in the hole. -/
theorem apexMirror_states (s : (firstRecord D T J ν hJ).State) :
    ((ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).InSummand
        (apexSet₁ D T J ν hJ σ s) ↔
      Triangle.IsRetractState h (pieceState (withActive (triangle h a b c) T) s 0)) ∧
    (∀ u, (apexSet₁ D T J ν hJ σ u = apexSet₁ D T J ν hJ σ s ∨
        (ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).IsStraight
            (apexSet₁ D T J ν hJ σ s) ∧
          apexSet₁ D T J ν hJ σ u =
            (ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).toggle
              (apexSet₁ D T J ν hJ σ s)) ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
        Triangle.IncludesTo h (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle h a b c) T) u 0)) ∧
    ∀ t, (ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).InSummand
        (apexSet₁ D T J ν hJ σ s) →
      ((apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t = (apexSet₁ D T J ν hJ σ s).image
          (ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).position ∨
        (ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).IsStraight
            (apexSet₁ D T J ν hJ σ s) ∧
          apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t =
            ((ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).toggle
              (apexSet₁ D T J ν hJ σ s)).image
              (ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).position) ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
        Triangle.SlidesTo h (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0)) := by
  have hU := isHoleTriangle_mirrorThree D T J ν hJ J' ν' hJ' σ h3 hσ ha
  refine ⟨hU.inSummand_iff s, fun u => ?_, fun t hs => ?_⟩
  · refine Iff.trans (or_congr_left ⟨fun e => ?_, fun e => by rw [e]⟩) (hU.includesTo_iff σ s u)
    exact (firstRecord D T J ν hJ).stateEquiv.injective
      (Finset.image_injective (apexPre D T J ν hJ σ).crossing.injective e)
  · have e : apexSet₂ D T J ν hJ J' ν' hJ' σ h3 t = ((secondRecord D T J' ν' hJ').stateSet t).image
        (apexNumbering D T J ν hJ J' ν' hJ' σ h3) :=
      (SlidTriangle.image_slidPost_inverse _ σ h3 _).symm
    rw [e]
    exact hU.slidesTo_iff σ s t hs

/-- **The disks from the state with the circle to the straight state** are the link of the
projection of the first code. -/
theorem codeEntry_apexProjection (u s : (firstRecord D T J ν hJ).State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u)
    (hs : pieceState (withActive (triangle h a b c) T) s 0 = Triangle.straightState h)
    (hu : pieceState (withActive (triangle h a b c) T) u 0 = triangleCircle (heights h)) :
    codeEntry hX hX (D.actEntry (diskEntry (triangle h a b c) (triangle h a b c)) T J ν hJ J ν
        hJ u s) =
      linkEntry ℤ (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (firstRecord D T J ν hJ).linkCode) hX hX
        ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s)
        ((apexTriangle D T J ν hJ J' ν' hJ').projectionLink (thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
          (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)
          ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s)) := by
  have hU := isHoleTriangle_mirrorThree D T J ν hJ J' ν' hJ' σ h3 hσ ha
  have hstr : (ofMirrorThree (apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha)).IsStraight
      (apexSet₁ D T J ν hJ σ s) := (hU.isStraight_iff s).2 hs
  have htog := (((apexMirror_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s).2.1 u).2
    ⟨hag, .inr ⟨hs, hu⟩⟩).resolve_left fun e =>
      (Triangle.cornerIndex_facts h).2.2.2 (hs.symm.trans ((congrArg
        (fun z => pieceState (withActive (triangle h a b c) T) z 0)
        ((firstRecord D T J ν hJ).stateEquiv.injective
          (Finset.image_injective (apexPre D T J ν hJ σ).crossing.injective e)).symm).trans hu))
  refine Eq.trans ?_ ((apexTriangle D T J ν hJ J' ν' hJ').linkEntry_projectionLink
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
    (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)
    (isHoleStates_mirrorThree D T J ν hJ J' ν' hJ' σ h3 hσ ha).outer_iff hstr htog.2).symm
  rw [D.actEntry_diskEntry T J ν hJ J ν hJ u s rfl]
  refine D.codeEntry_headEntry_disks T J ν hJ J ν hJ u hX s hX
    (D.agreeOutside_symm T J ν hJ J ν hJ hag) ?_
    ?_
  · rw [hs, hu]
    exact ((Triangle.joinsArcs_apex h (.inr rfl)).2.2 rfl).2.1
  · have e : (fun p q => IsOffInner D T J ν hJ q ∧ p = q) = Function.swap fun p q =>
        IsOffInner D T J ν hJ p ∧
          q = D.actPoint (OrientedTangleDiagram.DartTransfer.refl (triangle h a b c))
            (OrientedTangleDiagram.DartTransfer.refl (triangle h a b c)).dart T J ν hJ J ν hJ p :=
      funext fun p => funext fun q => by
        show (_ ∧ _) = (_ ∧ _)
        rw [D.actPoint_refl]
    rw [e]
    exact (Export.linksKinds_offInner D (OrientedTangleDiagram.DartTransfer.refl (triangle h a b c))
      T J ν hJ J ν hJ s hX u hX (OrientedTangleDiagram.loops_triangle h a b c)).swap

/-- **The disks from the second triangle to the first** are the links of the projection of the
second code. -/
theorem codeEntry_apexColumn (t : (secondRecord D T J' ν' hJ').State)
    (s : (firstRecord D T J ν hJ).State)
    (hag : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t)
    (hs : Triangle.IsRetractState h (pieceState (withActive (triangle h a b c) T) s 0))
    (hst : Triangle.SlidesTo h (pieceState (withActive (triangle h a b c) T) s 0)
      (pieceState (withActive (triangle' h a b c) T) t 0)) :
    codeEntry hY hX (D.actEntry (diskEntry (triangle' h a b c) (triangle h a b c)) T J' ν' hJ' J
        ν hJ t s) =
      linkEntry ℤ (D := (secondRecord D T J' ν' hJ').linkCode)
        (D' := (firstRecord D T J ν hJ).linkCode) hY hX
        ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s)
        ((apexTriangle D T J ν hJ J' ν' hJ').columnLink (thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
          (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)
          ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s)) := by
  obtain ⟨hsum, -, hslide⟩ := apexMirror_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s
  have hB := hsum.2 hs
  have hU := isHoleStates_mirrorThree D T J ν hJ J' ν' hJ' σ h3 hσ ha
  refine Eq.trans ?_ ((apexTriangle D T J ν hJ J' ν' hJ').linkEntry_columnLink
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
    (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha) hB
    (act := D.actPoint (triangleTransfer h a b c) (triangleTransfer h a b c).dart T J ν hJ
      J' ν' hJ') hU.outer_iff (fun x => ?_) ((hslide t hB).2 ⟨hag, hst⟩)).symm
  rotate_left
  · rw [hU.slide_eq, ← SlidTriangle.slidRenumber_inverse]
    exact Canon.LinkDiagram.Relabelling.point_inverse_point _ _
  rw [D.actEntry_diskEntry T J' ν' hJ' J ν hJ t s
    (OrientedTangleDiagram.numNegative_triangle_eq h _ _ rfl rfl).symm]
  refine D.codeEntry_headEntry_disks T J' ν' hJ' J ν hJ t hY s hX
    (D.agreeOutside_symm T J ν hJ J' ν' hJ' hag) ?_
    (Export.linksKinds_offInner D (triangleTransfer h a b c) T J ν hJ J' ν' hJ' s hX t hY
      (OrientedTangleDiagram.loops_triangle h a b c)).swap
  rcases hst with e | ⟨e, e'⟩
  · rw [e]
    exact (Triangle.joinsArcs_apex h hs).2.1
  · rw [e, e']
    exact ((Triangle.joinsArcs_apex h (.inr rfl)).2.2 rfl).2.2.2

variable {so : LinearOrder (firstRecord D T J ν hJ).State}
  {so' : LinearOrder (secondRecord D T J' ν' hJ').State}

set_option maxHeartbeats 1600000 in
/-- **The map of a third move of the second configuration at the apex.** -/
theorem isKobMap_dressedMirrorApex :
    ((apexTriangle D T J ν hJ J' ν' hJ').dressedMirrorThree (thirdCircle D T J ν hJ J' ν' hJ')
        (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
        (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)).IsKobMap hX hY
      ((toKobUpToSign ℤ).map (codeMap hX hY so so'
        (apexBracketMap D T J ν hJ J' ν' hJ' so so'))) := by
  let M := apexMirrorData D T J ν hJ J' ν' hJ' σ h3 hσ ha
  let k : (Fin 3 → Bool) → ℤ := fun x =>
    placeParity (Triangle.slidIndex h) (Triangle.cornerIndex h) (triangleCircle (heights h)) x *
      placeSign (Triangle.slidIndex h) (Triangle.cornerIndex h) (triangleCircle (heights h)) x
  obtain ⟨-, hcards, hcard, hsc⟩ := Triangle.cornerIndex_facts h
  refine OrientedTangleDiagram.isKobMap_dressedMirrorThree_of_columns hX hY _ _
    (apexTriangle D T J ν hJ J' ν' hJ') (thirdCircle D T J ν hJ J' ν' hJ')
    (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
    (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha) fun s hs => ?_
  obtain ⟨hsum, hincl, hslide⟩ := apexMirror_states D T J ν hJ J' ν' hJ' σ h3 hσ ha s
  have hsM : (ofMirrorThree M).InSummand (apexSet₁ D T J ν hJ σ s) :=
    (apexTriangle D T J ν hJ J' ν' hJ').inSummand_mirrorApex _ _ σ h3 hσ _ hs
  have hs₀ := hsum.1 hsM
  have hsigns := Triangle.signs_apex_mirror h ha _ hs₀
  let Cloc : ∀ (x' : (triangle' h a b c).State) (x : (triangle h a b c).State),
      Cob3l.of ((triangle' h a b c).smoothing x') ⟶ Cob3l.of ((triangle h a b c).smoothing x) :=
    fun x' x => if x' = Triangle.slideState h x then
        Triangle.apexSign h x • diskEntry (triangle' h a b c) (triangle h a b c) x' x
      else if x' = triangleCircle (heights h) ∧ x = Triangle.straightState h then
        k x • diskEntry (triangle' h a b c) (triangle h a b c) x' x
      else 0
  refine ⟨fun t => D.actEntry Cloc T J' ν' hJ' J ν hJ t s, fun t => ?_, fun u => ?_⟩
  · beta_reduce
    have hnone : ¬(D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J'
          ν' hJ' s t ∧ Triangle.SlidesTo h (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0)) →
        (apexTriangle D T J ν hJ J' ν' hJ').columnLink (thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
          (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)
          ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s) =
            none := fun hn =>
      (apexTriangle D T J ν hJ J' ν' hJ').columnLink_eq_none_of_not _ _ σ h3 hσ _ hsM
        fun e => hn ((hslide t hsM).1 e)
    rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ
      J' ν' hJ' s t) with hag | hag
    swap
    · rw [D.actEntry_eq_zero_of_not_agree T J' ν' hJ' J ν hJ t s fun hts =>
        hag (D.agreeOutside_symm T J' ν' hJ' J ν hJ hts), codeEntry_zero,
        hnone fun e => hag e.1]
      exact (smul_zero _).symm
    have hsign : ∀ x, pieceState (withActive (triangle' h a b c) T) t 0 = x →
        (stateOnes (pieceState (withActive (triangle h a b c) T) s 0)).card =
          (stateOnes x).card →
        columnSign (D := (firstRecord D T J ν hJ).linkCode)
            (D' := (secondRecord D T J' ν' hJ').linkCode)
            (e := triangleCrossing D T J ν hJ J' ν' hJ')
            (thirdCircle D T J ν hJ J' ν' hJ') σ h3
            ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s) =
          placeParity (Triangle.slidIndex h) (Triangle.cornerIndex h) x
              (pieceState (withActive (triangle h a b c) T) s 0) *
            placeSign (Triangle.slidIndex h) (Triangle.cornerIndex h) x
              (pieceState (withActive (triangle h a b c) T) s 0) := by
      rintro x rfl hc
      have hns := apex_sign_secondRecord D T J ν hJ J' ν' hJ' σ h3 hσ hag hc
      refine (SlidTriangle.columnSign_eq _ σ h3 _ _).trans
        (congrArg₂ (· * ·) (hns.2.trans ?_) (hns.1.trans ?_))
      · exact congrArg ((-1 : ℤ) ^ ·) (add_comm _ _)
      · exact congrArg ((-1 : ℤ) ^ ·) (add_comm _ _)
    rcases Classical.em (pieceState (withActive (triangle' h a b c) T) t 0 =
        Triangle.slideState h (pieceState (withActive (triangle h a b c) T) s 0)) with hi | hi
    · rw [D.actEntry_congr_head T J' ν' hJ' J ν hJ t s
          (g := fun x' x => Triangle.apexSign h (pieceState (withActive (triangle h a b c) T) s 0) •
            diskEntry (triangle' h a b c) (triangle h a b c) x' x) (if_pos hi),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul,
        codeEntry_apexColumn D T J ν hJ J' ν' hJ' σ h3 hσ hX hY ha t s hag hs₀ (.inl hi)]
      exact congrArg (· • _) ((hsign _ hi (hcards _ hs₀).symm).trans hsigns.1).symm
    rcases Classical.em (pieceState (withActive (triangle' h a b c) T) t 0 =
          triangleCircle (heights h) ∧
        pieceState (withActive (triangle h a b c) T) s 0 = Triangle.straightState h) with hp | hp
    · rw [D.actEntry_congr_head T J' ν' hJ' J ν hJ t s
          (g := fun x' x => k (pieceState (withActive (triangle h a b c) T) s 0) •
            diskEntry (triangle' h a b c) (triangle h a b c) x' x)
          ((if_neg hi).trans (if_pos hp)),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul,
        codeEntry_apexColumn D T J ν hJ J' ν' hJ' σ h3 hσ hX hY ha t s hag hs₀ (.inr ⟨hp.2, hp.1⟩)]
      refine congrArg (· • _) (hsign _ hp.1 ?_).symm
      rw [hp.2]
      exact hcard.symm
    · rw [D.actEntry_eq_zero_head T J' ν' hJ' J ν hJ t s ((if_neg hi).trans (if_neg hp)),
        codeEntry_zero, hnone fun e => e.2.elim hi fun e' => hp ⟨e'.2, e'.1⟩]
      exact (smul_zero _).symm
  · rw [D.sum_actEntry_comp_actEntry (apexEntry (h := h) (a := a) (b := b) (c := c)) Cloc
      T J ν hJ J' ν' hJ' J ν hJ u s]
    have hval := fun x => Triangle.sum_apexMap_comp_column h ha hs₀ x
      (k (pieceState (withActive (triangle h a b c) T) s 0))
      (C := fun x' => Cloc x' (pieceState (withActive (triangle h a b c) T) s 0)) fun _ => rfl
    by_cases hu : u = s
    · subst hu
      have hne : ¬ (pieceState (withActive (triangle h a b c) T) u 0 = triangleCircle (heights h) ∧
          pieceState (withActive (triangle h a b c) T) u 0 = Triangle.straightState h) :=
        fun e => hsc (e.2.symm.trans e.1)
      rw [D.actEntry_congr_head T J ν hJ J ν hJ u u
          (g := fun x x' => cubeDelta (fun u => Cob3l.of ((triangle h a b c).smoothing u)) x x')
          ((hval _).trans ((congrArg (_ + ·) (if_neg hne)).trans (add_zero _))),
        D.actEntry_cubeDelta, cubeDelta_self, codeEntry_id,
        (apexTriangle D T J ν hJ J' ν' hJ').projectionLink_self (thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ,
        SlidTriangle.projectionSign_self, one_smul]
      rfl
    have hnone : ¬(D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν
          hJ s u ∧ pieceState (withActive (triangle h a b c) T) s 0 = Triangle.straightState h ∧
        pieceState (withActive (triangle h a b c) T) u 0 = triangleCircle (heights h)) →
        (apexTriangle D T J ν hJ J' ν' hJ').projectionLink (thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
          (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)
          ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s) =
            none := fun hn =>
      (apexTriangle D T J ν hJ J' ν' hJ').projectionLink_eq_none_of_not _ _ σ h3 hσ _ hsM
        fun e => by
          obtain ⟨hag, e | e⟩ := (hincl u).1 e
          · exact hu (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag e.symm).symm
          · exact hn ⟨hag, e⟩
    rcases Classical.em (D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
      J ν hJ s u) with hag | hag
    swap
    · rw [D.actEntry_eq_zero_of_not_agree T J ν hJ J ν hJ u s fun hus =>
        hag (D.agreeOutside_symm T J ν hJ J ν hJ hus), codeEntry_zero, hnone fun e => hag e.1]
      exact (smul_zero _).symm
    have hne : pieceState (withActive (triangle h a b c) T) u 0 ≠
        pieceState (withActive (triangle h a b c) T) s 0 := fun e =>
      hu (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag e.symm).symm
    rcases Classical.em (pieceState (withActive (triangle h a b c) T) u 0 =
          triangleCircle (heights h) ∧
        pieceState (withActive (triangle h a b c) T) s 0 = Triangle.straightState h) with hp | hp
    · rw [D.actEntry_congr_head T J ν hJ J ν hJ u s
          (g := fun x x' => (-(cubeSign inferInstance (Triangle.apexEdge h false)
              (triangleCircle (heights h)) * cubeSign inferInstance (Triangle.apexEdge h false)
              (pieceState (withActive (triangle h a b c) T) s 0))) •
            diskEntry (triangle h a b c) (triangle h a b c) x x')
          ((hval _).trans
            ((congrArg₂ (· + ·) (cubeDelta_of_ne _ hne) (if_pos hp)).trans (zero_add _))),
        OrientedPlanarArcCode.actEntry_zsmul, codeEntry_zsmul,
        codeEntry_apexProjection D T J ν hJ J' ν' hJ' σ h3 hσ hX ha u s hag hp.2 hp.1]
      refine congrArg (· • _) (Eq.symm ((SlidTriangle.projectionSign_eq σ
        ((firstRecord D T J ν hJ).stateSet u) ((firstRecord D T J ν hJ).stateSet s)).trans ?_))
      have hns := apex_sign_firstRecord D T J ν hJ J' ν' hJ' σ h3 hσ
        (D.agreeOutside_symm T J ν hJ J ν hJ hag) (by rw [hp.1, hp.2]; exact hcard)
      refine (congrArg₂ (· * ·) hns.2 hns.1).trans ?_
      rw [hp.1]
      exact (hsigns.2 hp.2)
    · rw [D.actEntry_eq_zero_head T J ν hJ J ν hJ u s
          ((hval _).trans
            ((congrArg₂ (· + ·) (cubeDelta_of_ne _ hne) (if_neg hp)).trans (add_zero _))),
        codeEntry_zero, hnone fun e => hp ⟨e.2.2, e.2.1⟩]
      exact (smul_zero _).symm

end ClarkMorrisonWalker

end

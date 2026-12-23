/-
The named triangle of a third move is a triangle in the hole, states and points.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexEntries
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexCarries

/-!
# The named triangle in the hole

In either configuration the triangle named at the apex, between the renumbered codes, has the
states, outer points and slide of the hole.  So the read maps of its moves are maps of the move in
the hole.

## Main results

* `ClarkMorrisonWalker.isHoleStates_three`, `isHoleStates_mirrorThree`;
* `ClarkMorrisonWalker.IsHoleStates.isThirdMoveMap_three`, `.isThirdMoveMap_mirrorThree`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.LinkDiagram.SlidTriangle

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (σ : Equiv.Perm (Fin D.numCrossings))
  (h3 : 3 ≤ D.numCrossings)

/-- A point brought back is renumbered. -/
theorem eq_point_slidRenumber
    {y : LinkHomology.MarkedPoint (D'.renumber (slidNumbering (e := e) σ h3)).toUnorientedDiagram}
    {z : LinkHomology.MarkedPoint D'.toUnorientedDiagram}
    (hy : (slidPost π σ h3 (e := e)).point y = z) :
    y = (slidRenumber π σ h3 (e := e)).point z := by
  subst hy
  rcases y with ⟨c, i⟩ | k
  · exact congrArg (fun x => Sum.inl (x, i)) (Equiv.apply_symm_apply _ c).symm
  · exact congrArg Sum.inr (Equiv.apply_symm_apply _ k).symm

variable {U : ClarkMorrisonWalker.Triangle (D.renumber σ)
  (D'.renumber (slidNumbering (e := e) σ h3))}

/-- Positions, read through the renumberings. -/
theorem position_crossing {x : Fin D.numCrossings} {y : Fin D'.numCrossings}
    (hx : U.position (σ x) = slidNumbering (e := e) σ h3 y) :
    U.position ((D.renumberRelabelling σ).crossing x) =
      (slidRenumber π σ h3 (e := e)).crossing y :=
  hx

/-- Targets, read through the renumberings. -/
theorem image_crossing_iff {B : Finset (Fin D'.numCrossings)}
    {A A' : Finset (Fin (D.renumber σ).numCrossings)} {S G : Prop}
    (hG : (B.image (slidNumbering (e := e) σ h3) = A.image U.position ∨
      S ∧ B.image (slidNumbering (e := e) σ h3) = A'.image U.position) ↔ G) :
    (B.image (slidRenumber π σ h3 (e := e)).crossing = A.image U.position ∨
      S ∧ B.image (slidRenumber π σ h3 (e := e)).crossing = A'.image U.position) ↔ G :=
  hG

end Canon.LinkDiagram.SlidTriangle

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode BarNatan.MovieStep CategoryTheory
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleTransfer)
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (lastThreeCrossing)
open Canon.ClarkMorrisonWalker (IsOuterPoint disorientedComplex)
open Canon.ClarkMorrisonWalker.Triangle (ofThree ofMirrorThree)
open Triangle (heights apex)

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T)}
  {hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T)}
  {hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J'}

section General

variable {σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings)}
  {h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings}
  {U : Canon.ClarkMorrisonWalker.Triangle ((firstRecord D T J ν hJ).linkCode.renumber σ)
    ((secondRecord D T J' ν' hJ').linkCode.renumber
      (SlidTriangle.slidNumbering (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode)
        (e := triangleCrossing D T J ν hJ J' ν' hJ') σ h3))}

/-- The states of a triangle in the hole are those of the hole. -/
theorem IsHoleTriangle.isHoleStates
    (hU : IsHoleTriangle D T J ν hJ J' ν' hJ' σ
      (SlidTriangle.slidNumbering (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode)
        (e := triangleCrossing D T J ν hJ J' ν' hJ') σ h3) U)
    (π : Fin (firstRecord D T J ν hJ).linkCode.numFreeCircles ≃
      Fin (secondRecord D T J' ν' hJ').linkCode.numFreeCircles)
    (hadj : (U.b : ℕ) = U.a + 1)
    (houter : ∀ p, IsOuterPoint U.sides
      (((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ).point p) ↔
        IsOffInner D T J ν hJ p)
    (hslide : ∀ p, U.slide (((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ).point p) =
      (SlidTriangle.slidRenumber π σ h3 (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode)
        (e := triangleCrossing D T J ν hJ J' ν' hJ')).point
        (D.actPoint (triangleTransfer h a b c) (triangleTransfer h a b c).dart T J ν hJ
          J' ν' hJ' p)) :
    IsHoleStates ((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ)
      (SlidTriangle.slidRenumber π σ h3 (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode)
        (e := triangleCrossing D T J ν hJ J' ν' hJ')) U where
  a_eq := hU.a_eq
  b_eq := hU.b_eq
  c_eq := hU.c_eq
  adjacent := hadj
  position_eq x := SlidTriangle.position_crossing π σ h3 (hU.position_eq x)
  outer_iff := houter
  slide_eq := hslide
  inSummand_iff := hU.isRetractState_iff
  includesTo_iff u v := by
    show (v = u ∨ U.IsStraight (((firstRecord D T J ν hJ).toCode.1.stateFinset u).image σ) ∧
      ((firstRecord D T J ν hJ).toCode.1.stateFinset v).image σ =
        U.toggle (((firstRecord D T J ν hJ).toCode.1.stateFinset u).image σ)) ↔ _
    rw [stateFinset_eq_stateSet, stateFinset_eq_stateSet, hU.includesTo_iff]
    exact and_congr agreesOutside_iff_agreeOutside.symm Iff.rfl
  slidesTo_iff u w hu :=
    (SlidTriangle.image_crossing_iff π σ h3 (hU.slidesTo_iff σ u w hu)).trans
      (and_congr agreesOutside_iff_agreeOutside.symm Iff.rfl)
  isNormalState_iff u := hU.isNormalState_iff u
  isDisorientedLayer_iff := hU.isDisorientedLayer_iff

end General

variable (D T J ν hJ J' ν' hJ')
  (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((apexTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)

/-- The first of the last three is next to the second. -/
theorem val_lastThreeCrossing_one {n : ℕ} (h : 3 ≤ n) :
    (lastThreeCrossing h 1 : ℕ) = lastThreeCrossing h 0 + 1 :=
  rfl

include hσ in
/-- **The first configuration.** -/
theorem isHoleStates_three (ha : triangleCircle (heights h) (apex h) = false) :
    IsHoleStates ((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ)
      (SlidTriangle.slidRenumber (thirdCircle D T J ν hJ J' ν' hJ') σ h3
        (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode) (e := triangleCrossing D T J ν hJ J' ν' hJ'))
      (ofThree ((apexTriangle D T J ν hJ J' ν' hJ').renumberedData
        (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
        σ h3 hσ (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha))) :=
  (isHoleTriangle_three D T J ν hJ J' ν' hJ' σ h3 hσ ha).isHoleStates _
    (val_lastThreeCrossing_one h3)
    (fun p => ((apexTriangle D T J ν hJ J' ν' hJ').isOuterPoint_three _ _ σ h3 hσ _ p).trans
      (isOffSides_apexTriangle_iff D T J ν hJ J' ν' hJ' p))
    (fun p => SlidTriangle.eq_point_slidRenumber _ σ h3
      (((apexTriangle D T J ν hJ J' ν' hJ').slide_three _ _ σ h3 hσ _ p).trans
        (actPoint_eq_slide D T J ν hJ J' ν' hJ' p).symm))

include hσ in
/-- **The second configuration.** -/
theorem isHoleStates_mirrorThree (ha : triangleCircle (heights h) (apex h) = true) :
    IsHoleStates ((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ)
      (SlidTriangle.slidRenumber (thirdCircle D T J ν hJ J' ν' hJ') σ h3
        (D := (firstRecord D T J ν hJ).linkCode)
        (D' := (secondRecord D T J' ν' hJ').linkCode) (e := triangleCrossing D T J ν hJ J' ν' hJ'))
      (ofMirrorThree ((apexTriangle D T J ν hJ J' ν' hJ').mirrorThreeData
        (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
        σ h3 hσ (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha))) :=
  (isHoleTriangle_mirrorThree D T J ν hJ J' ν' hJ' σ h3 hσ ha).isHoleStates _
    (val_lastThreeCrossing_one h3)
    (fun p => ((apexTriangle D T J ν hJ J' ν' hJ').isOuterPoint_mirrorThree _ _ σ h3 hσ _ p).trans
      (isOffSides_apexTriangle_iff D T J ν hJ J' ν' hJ' p))
    (fun p => SlidTriangle.eq_point_slidRenumber _ σ h3
      (((apexTriangle D T J ν hJ J' ν' hJ').slide_mirrorThree _ _ σ h3 hσ _ p).trans
        (actPoint_eq_slide D T J ν hJ J' ν' hJ' p).symm))

section Maps

variable {D T J ν hJ J' ν' hJ'} {R : Type} [CommRing R] {ω : Rˣ}
  {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω (firstRecord D T J ν hJ).linkCode}
  {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω (secondRecord D T J' ν' hJ').linkCode}
  {P Q : Canon.LinkDiagram} {hP : Canon.ClarkMorrisonWalker.IsSquareZero R ω P}
  {hQ : Canon.ClarkMorrisonWalker.IsSquareZero R ω Q}
  {M : (firstRecord D T J ν hJ).linkCode.Relabelling P}
  {N : (secondRecord D T J' ν' hJ').linkCode.Relabelling Q}
  {ρ : disorientedComplex (firstRecord D T J ν hJ).linkCode hX' ⟶ disorientedComplex P hP}
  (hρ : (Canon.LinkHomology.MovieStep.relabel M).IsDisorientedStepMap ρ)
  {f : disorientedComplex P hP ⟶ disorientedComplex Q hQ}
  {ρ' : disorientedComplex Q hQ ⟶
    disorientedComplex (secondRecord D T J' ν' hJ').linkCode hY'}
  (hρ' : (Canon.LinkHomology.MovieStep.relabel N.inverse).IsDisorientedStepMap ρ')

include hρ hρ'

/-- **The read maps of a move of the first configuration in the hole are maps of the move.** -/
theorem IsHoleStates.isThirdMoveMap_three
    {U : Canon.LinkHomology.ReidemeisterThreeData P Q} (hU : IsHoleStates M N (ofThree U))
    (ha : triangleCircle (heights h) (apex h) = false)
    (hsimp : Canon.ClarkMorrisonWalker.Triangle.HasSimplifications R ω U hP)
    (hf : Canon.ClarkMorrisonWalker.Triangle.IsThirdMoveMap R ω (ofThree U) f) :
    IsThirdMoveMap h a b c (Diagram.PD.readChainMap (ρ ≫ f ≫ ρ')) :=
  isThirdMoveMap_readChainMap_three M N hρ hρ' ha U hU.inSummand_iff
    (fun _ _ _ _ hvu hx => hU.isMinimalEntry_retract hvu hx)
    (fun _ _ _ hu hx => hU.isMinimalEntry_slide hf.1 hu hx) hsimp hf

/-- **The read maps of a move of the second configuration in the hole are maps of the move.** -/
theorem IsHoleStates.isThirdMoveMap_mirrorThree
    {U : Canon.LinkHomology.ReidemeisterThreeData P.mirror Q.mirror}
    (hU : IsHoleStates M N (ofMirrorThree U))
    (ha : triangleCircle (heights h) (apex h) = true)
    (hsimp : Canon.ClarkMorrisonWalker.Triangle.HasUnsimplifications R ω U hQ)
    (hf : Canon.ClarkMorrisonWalker.Triangle.IsThirdMoveMap R ω (ofMirrorThree U) f) :
    IsThirdMoveMap h a b c (Diagram.PD.readChainMap (ρ ≫ f ≫ ρ')) :=
  isThirdMoveMap_readChainMap_mirrorThree M N hρ hρ' ha U hU.inSummand_iff
    (fun _ _ _ _ hvu hx => hU.isMinimalEntry_retract_reverse hvu hx)
    (fun _ _ _ hu hx => hU.isMinimalEntry_slide_reverse hf.1 hu hx) hsimp hf

end Maps

end ClarkMorrisonWalker

end

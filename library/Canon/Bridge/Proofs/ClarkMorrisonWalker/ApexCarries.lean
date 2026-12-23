/-
Read maps of the dressed third move are maps of the third move in the hole.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexReading
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonEntries
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdTransport
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveOfRetract

/-!
# The dressed third move, read in the hole

The triangle named at the apex, between renumberings of the codes, matches the states of the
retract with those in the hole.  So the maps of its third move, read between the diagrams, are maps
of the third move in the hole as soon as its allowed entries are allowed entries there.

## Main results

* `ClarkMorrisonWalker.IsHoleTriangle.isRetractState_iff`: the states of the retract;
* `ClarkMorrisonWalker.isThirdMoveMap_readChainMap_three` and `_mirrorThree`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.LinkDiagram.SlidTriangle

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (σ : Equiv.Perm (Fin D.numCrossings))
  (h3 : 3 ≤ D.numCrossings)

/-- The renumbering of the second code, undone. -/
theorem slidRenumber_inverse :
    (slidRenumber π σ h3 (e := e)).inverse = slidPost π σ h3 := by
  simp [Relabelling.inverse, Relabelling.between, Canon.LinkHomology.identityRelabelling,
    slidRenumber, slidPost]
  rfl

end Canon.LinkDiagram.SlidTriangle

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep CategoryTheory
open BarNatan.OrientedTangleDiagram (triangle triangle')
open Canon.LinkDiagram (SlidTriangle)
open Canon.ClarkMorrisonWalker (disorientedComplex dottedMap)
open Canon.ClarkMorrisonWalker.Triangle (IsEntryOf IsReverseEntryOf ofThree ofMirrorThree)
open Triangle (heights apex)

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
  {h : Equiv.Perm (Fin 3)} {a b c : Bool}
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

variable {D T J ν hJ J' ν' hJ' σ} in
/-- The states of the retract are those in the hole. -/
theorem IsHoleTriangle.isRetractState_iff
    {τ : Fin (secondRecord D T J' ν' hJ').linkCode.numCrossings ≃
      Fin (firstRecord D T J ν hJ).linkCode.numCrossings}
    {U : Canon.ClarkMorrisonWalker.Triangle ((firstRecord D T J ν hJ).linkCode.renumber σ)
      ((secondRecord D T J' ν' hJ').linkCode.renumber τ)}
    (hU : IsHoleTriangle D T J ν hJ J' ν' hJ' σ τ U) (u : (firstRecord D T J ν hJ).State) :
    Triangle.IsRetractState h (holeState (triangle h a b c) T u) ↔
      U.InSummand (imageState ((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ) u) := by
  show _ ↔ U.InSummand (Finset.image σ ((firstRecord D T J ν hJ).toCode.1.stateFinset u))
  rw [stateFinset_eq_stateSet, hU.inSummand_iff]
  rfl

variable {D T J ν hJ J' ν' hJ'}
  {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω (firstRecord D T J ν hJ).linkCode}
  {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω (secondRecord D T J' ν' hJ').linkCode}
  {P Q : Canon.LinkDiagram} {hP : Canon.ClarkMorrisonWalker.IsSquareZero R ω P}
  {hQ : Canon.ClarkMorrisonWalker.IsSquareZero R ω Q}
  (M : (firstRecord D T J ν hJ).linkCode.Relabelling P)
  (N : (secondRecord D T J' ν' hJ').linkCode.Relabelling Q)
  {ρ : disorientedComplex (firstRecord D T J ν hJ).linkCode hX' ⟶ disorientedComplex P hP}
  (hρ : (Canon.LinkHomology.MovieStep.relabel M).IsDisorientedStepMap ρ)
  {f : disorientedComplex P hP ⟶ disorientedComplex Q hQ}
  {ρ' : disorientedComplex Q hQ ⟶
    disorientedComplex (secondRecord D T J' ν' hJ').linkCode hY'}
  (hρ' : (Canon.LinkHomology.MovieStep.relabel N.inverse).IsDisorientedStepMap ρ')

include hρ hρ'

/-- **The read maps of a move of the first configuration are maps of the move in the hole**, if
its states and allowed entries are those in the hole. -/
theorem isThirdMoveMap_readChainMap_three (ha : triangleCircle (heights h) (apex h) = false)
    (U : Canon.LinkHomology.ReidemeisterThreeData P Q)
    (hkept : ∀ u, Triangle.IsRetractState h (holeState (triangle h a b c) T u) ↔
      (ofThree U).InSummand (imageState M u))
    (hcorrection : ∀ u v
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState M u) (imageState M v)),
      Triangle.IsRetractState h (holeState (triangle h a b c) T u) → v ≠ u →
      IsEntryOf R ω ((ofThree U).IsRetractEntry R (imageState M u) (imageState M v)) x →
      IsRuledMultiple D T J ν hJ J ν hJ (fun p q k => Triangle.IncludesTo h p q ∧ IsUnit k) u v
        ((relabelledHom R ω M M u v).symm (dottedMap x)))
    (hslide : ∀ u w
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState M u) (imageState N w)),
      Triangle.IsRetractState h (holeState (triangle h a b c) T u) →
      IsEntryOf R ω ((ofThree U).IsSlideEntry R (imageState M u) (imageState N w)) x →
      IsRuledMultiple D T J ν hJ J' ν' hJ' (IsSlideCoefficient h a b c ω) u w
        ((relabelledHom R ω M N u w).symm (dottedMap x)))
    (hsimp : Canon.ClarkMorrisonWalker.Triangle.HasSimplifications R ω U hP)
    (hf : Canon.ClarkMorrisonWalker.Triangle.IsThirdMoveMap R ω (ofThree U) f) :
    IsThirdMoveMap h a b c (Diagram.PD.readChainMap (ρ ≫ f ≫ ρ')) := by
  obtain ⟨hω, f₀, ⟨H⟩, hc⟩ := hf
  obtain ⟨φ₀, ⟨H₀⟩, h₀⟩ := exists_simplifiesThenIncludes_readChainMap M N hρ hρ' U hkept
    hcorrection hslide (fun _ _ _ hq hi => Triangle.eq_of_includesTo h hi hq) hsimp hc
  refine isThirdMoveMap_of_retract hω
    ⟨(Diagram.PD.readHomotopy ((H.compRight ρ').compLeft ρ)).trans H₀⟩ ?_
  rw [if_neg (by simp [ha])]
  exact h₀

/-- **The read maps of a move of the second configuration are maps of the move in the hole**, if
its states and allowed entries are those in the hole. -/
theorem isThirdMoveMap_readChainMap_mirrorThree
    (ha : triangleCircle (heights h) (apex h) = true)
    (U : Canon.LinkHomology.ReidemeisterThreeData P.mirror Q.mirror)
    (hkept : ∀ u, Triangle.IsRetractState h (holeState (triangle h a b c) T u) ↔
      (ofMirrorThree U).InSummand (imageState M u))
    (hcorrection : ∀ v u
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState M v) (imageState M u)),
      Triangle.IsRetractState h (holeState (triangle h a b c) T u) → v ≠ u →
      IsReverseEntryOf R ω
        ((ofMirrorThree U).IsRetractEntry R (imageState M u) (imageState M v)) x →
      IsRuledMultiple D T J ν hJ J ν hJ (fun q p k => Triangle.IncludesTo h p q ∧ IsUnit k) v u
        ((relabelledHom R ω M M v u).symm (dottedMap x)))
    (hslide : ∀ w u
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState N w) (imageState M u)),
      Triangle.IsRetractState h (holeState (triangle h a b c) T u) →
      IsReverseEntryOf R ω
        ((ofMirrorThree U).IsSlideEntry R (imageState M u) (imageState N w)) x →
      IsRuledMultiple D T J' ν' hJ' J ν hJ (fun q p k => IsSlideCoefficient h a b c ω⁻¹ p q k) w u
        ((relabelledHom R ω N M w u).symm (dottedMap x)))
    (hsimp : Canon.ClarkMorrisonWalker.Triangle.HasUnsimplifications R ω U hQ)
    (hf : Canon.ClarkMorrisonWalker.Triangle.IsThirdMoveMap R ω (ofMirrorThree U) f) :
    IsThirdMoveMap h a b c (Diagram.PD.readChainMap (ρ ≫ f ≫ ρ')) := by
  obtain ⟨hω, f₀, ⟨H⟩, hc⟩ := hf
  obtain ⟨φ₀, ⟨H₀⟩, h₀⟩ := exists_projectsThenUnsimplifies_readChainMap M N hρ hρ' U hkept
    hcorrection hslide (fun _ _ _ hq hi => Triangle.eq_of_includesTo h hi hq) hsimp hc
  refine isThirdMoveMap_of_retract hω
    ⟨(Diagram.PD.readHomotopy ((H.compRight ρ').compLeft ρ)).trans H₀⟩ ?_
  rw [if_pos ha]
  exact h₀

end ClarkMorrisonWalker

end

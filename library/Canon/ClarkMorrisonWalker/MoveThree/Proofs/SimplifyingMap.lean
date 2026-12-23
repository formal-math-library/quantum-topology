/-
The map of a third move that simplifies one side and unsimplifies to the other exists.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.Bridge.Proofs.Export.LinkHom.MoveDegree
import Canon.Lemmas.FurtherNotions.ClarkMorrisonWalker.SimplifyingMap

/-!
# The map of a third move by simplification exists

Over the Gaussian integers with `ω = i` each of the eight variations of the third move, in any
surroundings, has a chain map that simplifies one side and unsimplifies to the other, as Clark,
Morrison and Walker construct it.  The chain maps that `ClarkMorrisonWalker.IsThirdMoveMap`
describes by their entries are those homotopic to it.

## Main result

* `FurtherNotions.ClarkMorrisonWalker.exists_isSimplifyingMap`
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace FurtherNotions.ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep CategoryTheory
open BarNatan.OrientedTangleDiagram (triangle triangle')
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (DressedStep PointColouring ReidemeisterMove)
open Canon.ClarkMorrisonWalker (gaussianUnitI disorientedComplex)
open Canon.ClarkMorrisonWalker.Triangle (ofThree ofMirrorThree)
open _root_.ClarkMorrisonWalker
open _root_.ClarkMorrisonWalker.Triangle (heights apex)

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

section Maps

variable {P Q : Canon.LinkDiagram} {M : (firstRecord D T J ν hJ).linkCode.Relabelling P}
  {N : (secondRecord D T J' ν' hJ').linkCode.Relabelling Q}
  (hP : (Canon.VirtualTangleDiagram.ofLinkDiagram P).IsPlanar)
  (hQ : (Canon.VirtualTangleDiagram.ofLinkDiagram Q).IsPlanar)
  {k : PointColouring P} {k' : PointColouring Q} (hk : P.IsLeftColouring k)
  (hk' : Q.IsLeftColouring k')

include hP hQ hk hk'

/-- A move of the first configuration in the hole gives a map that simplifies and unsimplifies. -/
theorem exists_isSimplifyingMap_of_three
    {U : Canon.LinkHomology.ReidemeisterThreeData P Q} (hU : IsHoleStates M N (ofThree U))
    (ha : triangleCircle (heights h) (apex h) = false)
    (hkeep : (ReidemeisterMove.three U).KeepsColours k k') :
    ∃ φ₀ : recordComplex GaussianInt gaussianI (firstRecord D T J ν hJ) ⟶
      recordComplex GaussianInt gaussianI (secondRecord D T J' ν' hJ'),
      IsSimplifyingMap h a b c φ₀ := by
  have hd := fun D => Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI D
  obtain ⟨f, hω, _, _, hc⟩ := ((ReidemeisterMove.three U).exists_disorientedMaps hP hQ hk hk' hkeep
    (hd _) (hd _)).1
  obtain ⟨ρ, hρ, -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel M (hd _) (hd _)
  obtain ⟨ρ', hρ', -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel N.inverse (hd _) (hd _)
  obtain ⟨φ₀, -, h₀⟩ := exists_simplifiesThenIncludes_readChainMap M N hρ hρ' U hU.inSummand_iff
    (fun _ _ _ _ hvu hx => hU.isMinimalEntry_retract hvu hx)
    (fun _ _ _ hu hx => hU.isMinimalEntry_slide hω hu hx)
    (fun _ _ _ hq hi => Triangle.eq_of_includesTo h hi hq)
    (Canon.ClarkMorrisonWalker.hasSimplifications_three U hP hQ hk hk' _) hc
  refine ⟨φ₀, ?_⟩
  rw [IsSimplifyingMap, if_neg (by simp [ha])]
  exact h₀

/-- A move of the second configuration in the hole gives a map that simplifies and unsimplifies. -/
theorem exists_isSimplifyingMap_of_mirrorThree
    {U : Canon.LinkHomology.ReidemeisterThreeData P.mirror Q.mirror}
    (hU : IsHoleStates M N (ofMirrorThree U))
    (ha : triangleCircle (heights h) (apex h) = true)
    (hkeep : (ReidemeisterMove.mirrorThree U).KeepsColours k k') :
    ∃ φ₀ : recordComplex GaussianInt gaussianI (firstRecord D T J ν hJ) ⟶
      recordComplex GaussianInt gaussianI (secondRecord D T J' ν' hJ'),
      IsSimplifyingMap h a b c φ₀ := by
  have hd := fun D => Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI D
  obtain ⟨f, hω, _, _, hc⟩ := ((ReidemeisterMove.mirrorThree U).exists_disorientedMaps hP hQ hk hk'
    hkeep (hd _) (hd _)).1
  obtain ⟨ρ, hρ, -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel M (hd _) (hd _)
  obtain ⟨ρ', hρ', -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel N.inverse (hd _) (hd _)
  obtain ⟨φ₀, -, h₀⟩ := exists_projectsThenUnsimplifies_readChainMap M N hρ hρ' U hU.inSummand_iff
    (fun _ _ _ _ hvu hx => hU.isMinimalEntry_retract_reverse hvu hx)
    (fun _ _ _ hu hx => hU.isMinimalEntry_slide_reverse hω hu hx)
    (fun _ _ _ hq hi => Triangle.eq_of_includesTo h hi hq)
    (Canon.ClarkMorrisonWalker.hasUnsimplifications_mirrorThree U hP hQ hk hk' hkeep _) hc
  refine ⟨φ₀, ?_⟩
  rw [IsSimplifyingMap, if_pos ha]
  exact h₀

end Maps

variable (D T J ν hJ J' ν' hJ') in
/-- **Every third move has a map that simplifies one side and unsimplifies to the other**, and its
maps are those homotopic to this one. -/
theorem exists_isSimplifyingMap :
    ∃ φ₀ : recordComplex GaussianInt gaussianI (firstRecord D T J ν hJ) ⟶
        recordComplex GaussianInt gaussianI (secondRecord D T J' ν' hJ'),
      IsSimplifyingMap h a b c φ₀ ∧
        ∀ φ : recordComplex GaussianInt gaussianI (firstRecord D T J ν hJ) ⟶
            recordComplex GaussianInt gaussianI (secondRecord D T J' ν' hJ'),
          IsThirdMoveMap h a b c φ ↔ Nonempty (Homotopy φ φ₀) := by
  suffices hex : ∃ φ₀ : recordComplex GaussianInt gaussianI (firstRecord D T J ν hJ) ⟶
      recordComplex GaussianInt gaussianI (secondRecord D T J' ν' hJ'),
      IsSimplifyingMap h a b c φ₀ by
    obtain ⟨φ₀, h₀⟩ := hex
    exact ⟨φ₀, h₀, fun φ => isThirdMoveMap_iff_homotopic (by decide +kernel) h₀⟩
  have hX := Export.isPlanar_linkTangle (firstRecord D T J ν hJ)
  have hY := Export.isPlanar_linkTangle (secondRecord D T J' ν' hJ')
  let A := apexTriangle D T J ν hJ J' ν' hJ'
  obtain ⟨σ, hσ⟩ := Fin.exists_perm_lastThree A.three_le A.corner_injective
  have key : ∀ {μ : DressedStep (firstRecord D T J ν hJ).linkCode
        (secondRecord D T J' ν' hJ').linkCode},
      μ.Compat (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour →
      μ.HasOuterPoints →
      (Canon.VirtualTangleDiagram.ofLinkDiagram μ.source).IsPlanar ∧
        (Canon.VirtualTangleDiagram.ofLinkDiagram μ.target).IsPlanar ∧
          ∃ k k', μ.source.IsLeftColouring k ∧ μ.target.IsLeftColouring k' ∧
            μ.step.KeepsColours k k' := by
    intro μ hc ho
    obtain ⟨c₁, c₂, e₁, hstep, e₂⟩ := hc
    have hl₁ := Canon.LinkHomology.isLeftColouring_of_comp_point μ.pre
      (firstRecord D T J ν hJ).isLeftColouring_leftColour e₁
    have hl₂ : μ.target.IsLeftColouring c₂ :=
      (funext e₂ : (fun p => (secondRecord D T J' ν' hJ').leftColour (μ.post.point p)) = c₂) ▸
        (secondRecord D T J' ν' hJ').isLeftColouring_leftColour.comp_point μ.post
    refine ⟨SlidTriangle.isPlanar_of_relabelling μ.pre.inverse hX,
      SlidTriangle.isPlanar_of_relabelling μ.post hY, c₁, c₂, hl₁, hl₂,
      hstep.keepsColours hl₁ hl₂ ?_⟩
    obtain ⟨S, S', pre, step, post⟩ := μ
    cases step with
    | move m => cases m <;> exact ho
    | unmove m => cases m <;> exact ho
    | _ => trivial
  rcases Bool.eq_false_or_eq_true (triangleCircle (heights h) (apex h)) with ha | ha
  · obtain ⟨hP, hQ, k, k', hk, hk', hkeep⟩ := key
      (compat_dressedMirrorApex D T J ν hJ J' ν' hJ' σ A.three_le hσ
        (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)) trivial
    exact exists_isSimplifyingMap_of_mirrorThree hP hQ hk hk'
      (isHoleStates_mirrorThree D T J ν hJ J' ν' hJ' σ A.three_le hσ ha) ha hkeep
  · obtain ⟨hP, hQ, k, k', hk, hk', hkeep⟩ := key
      (compat_dressedApex D T J ν hJ J' ν' hJ' σ A.three_le hσ
        (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha)) trivial
    exact exists_isSimplifyingMap_of_three hP hQ hk hk'
      (isHoleStates_three D T J ν hJ J' ν' hJ' σ A.three_le hσ ha) ha hkeep

end FurtherNotions.ClarkMorrisonWalker

end

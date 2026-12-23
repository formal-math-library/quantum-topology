/-
The reading of the maps of a third move.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexHole
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdSimplify
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveUnique

/-!
# The maps of a third move

A third move inside a diagram is read, at the apex of its triangle, as a third move of one of the
two configurations between the renumbered codes.  The composites of its maps with those of the
renumberings are maps of the step.  The maps of the step are homotopic to each other, so each is
homotopic to one of these.

## Main result

* `ClarkMorrisonWalker.hasMoveStepReading_r3`: a third move is read by a move.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep CategoryTheory
open BarNatan.OrientedTangleDiagram (triangle triangle')
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (DressedStep PointColouring ReidemeisterMove)
open Canon.ClarkMorrisonWalker (gaussianUnitI)
open Canon.ClarkMorrisonWalker.Triangle (ofThree ofMirrorThree)
open Triangle (heights apex)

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

variable {D T J ν hJ J' ν' hJ'} in
/-- If the read maps of a move are maps of the third move, each map of this is homotopic to one. -/
theorem exists_isReadMap_of_isStepMap {P Q : Canon.LinkDiagram}
    {pre : (firstRecord D T J ν hJ).linkCode.Relabelling P} {M : ReidemeisterMove P Q}
    {post : Q.Relabelling (secondRecord D T J' ν' hJ').linkCode}
    (hP : (Canon.VirtualTangleDiagram.ofLinkDiagram P).IsPlanar)
    (hQ : (Canon.VirtualTangleDiagram.ofLinkDiagram Q).IsPlanar)
    {k : PointColouring P} {k' : PointColouring Q} (hk : P.IsLeftColouring k)
    (hk' : Q.IsLeftColouring k') (hkeep : M.KeepsColours k k')
    (hM : ∀ φ, IsReadMap ⟨P, Q, pre, .move M, post⟩ φ →
      IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ) {φ}
    (hφ : IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ) :
    ∃ ψ, IsReadMap ⟨P, Q, pre, .move M, post⟩ ψ ∧
      (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ := by
  have hd := fun D => Canon.ClarkMorrisonWalker.isSquareZero GaussianInt gaussianUnitI D
  obtain ⟨f, hf⟩ := (M.exists_disorientedMaps hP hQ hk hk' hkeep (hd _) (hd _)).1
  obtain ⟨ρ, hρ, -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel pre (hd _) (hd _)
  obtain ⟨ρ', hρ', -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel post (hd _) (hd _)
  have hψ : IsReadMap ⟨P, Q, pre, .move M, post⟩ _ := ⟨ρ, f, ρ', hρ, hf, hρ', rfl⟩
  exact ⟨_, hψ, HomotopyCategory.eq_of_homotopy _ _
    (IsThirdMoveMap.homotopic hφ.2 (hM _ hψ).2).some⟩

variable {D T J ν hJ J' ν' hJ'} in
/-- **The two directions in a hole of the first configuration.** -/
theorem IsHoleStates.stepMaps_three {P Q : Canon.LinkDiagram}
    {pre : (firstRecord D T J ν hJ).linkCode.Relabelling P}
    {N : (secondRecord D T J' ν' hJ').linkCode.Relabelling Q}
    {post : Q.Relabelling (secondRecord D T J' ν' hJ').linkCode}
    {U : Canon.LinkHomology.ReidemeisterThreeData P Q} (hU : IsHoleStates pre N (ofThree U))
    (hN : N.inverse = post) (ha : triangleCircle (heights h) (apex h) = false)
    (hP : (Canon.VirtualTangleDiagram.ofLinkDiagram P).IsPlanar)
    (hQ : (Canon.VirtualTangleDiagram.ofLinkDiagram Q).IsPlanar)
    {k : PointColouring P} {k' : PointColouring Q} (hk : P.IsLeftColouring k)
    (hk' : Q.IsLeftColouring k') (hkeep : (ReidemeisterMove.three U).KeepsColours k k') :
    (∀ φ, IsReadMap ⟨P, Q, pre, .move (.three U), post⟩ φ →
        IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ) ∧
      ∀ φ, IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ →
        ∃ ψ, IsReadMap ⟨P, Q, pre, .move (.three U), post⟩ ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ := by
  subst hN
  have hstep : ∀ φ, IsReadMap ⟨P, Q, pre, .move (.three U), N.inverse⟩ φ →
      IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ := by
    rintro _ ⟨ρ, f, ρ', hρ, hf, hρ', rfl⟩
    exact ⟨hf.1, hU.isThirdMoveMap_three hρ hρ' ha
      (Canon.ClarkMorrisonWalker.hasSimplifications_three U hP hQ hk hk' _) hf⟩
  exact ⟨hstep, fun _ => exists_isReadMap_of_isStepMap hP hQ hk hk' hkeep hstep⟩

variable {D T J ν hJ J' ν' hJ'} in
/-- **The two directions in a hole of the second configuration.** -/
theorem IsHoleStates.stepMaps_mirrorThree {P Q : Canon.LinkDiagram}
    {pre : (firstRecord D T J ν hJ).linkCode.Relabelling P}
    {N : (secondRecord D T J' ν' hJ').linkCode.Relabelling Q}
    {post : Q.Relabelling (secondRecord D T J' ν' hJ').linkCode}
    {U : Canon.LinkHomology.ReidemeisterThreeData P.mirror Q.mirror}
    (hU : IsHoleStates pre N (ofMirrorThree U))
    (hN : N.inverse = post) (ha : triangleCircle (heights h) (apex h) = true)
    (hP : (Canon.VirtualTangleDiagram.ofLinkDiagram P).IsPlanar)
    (hQ : (Canon.VirtualTangleDiagram.ofLinkDiagram Q).IsPlanar)
    {k : PointColouring P} {k' : PointColouring Q} (hk : P.IsLeftColouring k)
    (hk' : Q.IsLeftColouring k') (hkeep : (ReidemeisterMove.mirrorThree U).KeepsColours k k') :
    (∀ φ, IsReadMap ⟨P, Q, pre, .move (.mirrorThree U), post⟩ φ →
        IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ) ∧
      ∀ φ, IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ →
        ∃ ψ, IsReadMap ⟨P, Q, pre, .move (.mirrorThree U), post⟩ ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ := by
  subst hN
  have hstep : ∀ φ, IsReadMap ⟨P, Q, pre, .move (.mirrorThree U), N.inverse⟩ φ →
      IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ := by
    rintro _ ⟨ρ, f, ρ', hρ, hf, hρ', rfl⟩
    exact ⟨hf.1, hU.isThirdMoveMap_mirrorThree hρ hρ' ha
      (Canon.ClarkMorrisonWalker.hasUnsimplifications_mirrorThree U hP hQ hk hk' hkeep _) hf⟩
  exact ⟨hstep, fun _ => exists_isReadMap_of_isStepMap hP hQ hk hk' hkeep hstep⟩

/-- **Every third move has the maps of its reading by a move.** -/
theorem hasMoveStepReading_r3 :
    HasMoveStepReading (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') := by
  intro hX hY
  let A := apexTriangle D T J ν hJ J' ν' hJ'
  obtain ⟨σ, hσ⟩ := Fin.exists_perm_lastThree A.three_le A.corner_injective
  let π := thirdCircle D T J ν hJ J' ν' hJ'
  let P : DressedStep (firstRecord D T J ν hJ).linkCode
      (secondRecord D T J' ν' hJ').linkCode → Prop := fun μ =>
    μ.Underlies (thirdStep D T J ν hJ J' ν' hJ').toKnot ∧ μ.HasOuterPoints ∧
      μ.Compat (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour ∧
      (∀ φ, IsReadMap μ φ →
        IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ) ∧
      ∀ φ, IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ →
        ∃ ψ, IsReadMap μ ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ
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
  · have hU := isHoleStates_mirrorThree D T J ν hJ J' ν' hJ' σ A.three_le hσ ha
    have hc := compat_dressedMirrorApex D T J ν hJ J' ν' hJ' σ A.three_le hσ
      (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)
    obtain ⟨hP, hQ, k, k', hk, hk', hkeep⟩ := key hc trivial
    obtain ⟨S, S', m, pre, post, hμ⟩ := SlidTriangle.exists_move_dressedMirrorThree A π
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ A.three_le hσ
      (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha) (P := P)
      ⟨underlies_dressedMirrorApex D T J ν hJ J' ν' hJ' σ A.three_le hσ _, trivial, hc,
        (hU.stepMaps_mirrorThree (SlidTriangle.slidRenumber_inverse _ _ _) ha hP hQ hk hk' hkeep).1,
        (hU.stepMaps_mirrorThree (SlidTriangle.slidRenumber_inverse _ _ _) ha hP hQ hk hk' hkeep).2⟩
    exact ⟨S, S', pre, m, post, hμ⟩
  · have hU := isHoleStates_three D T J ν hJ J' ν' hJ' σ A.three_le hσ ha
    have hc := compat_dressedApex D T J ν hJ J' ν' hJ' σ A.three_le hσ
      (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha)
    obtain ⟨hP, hQ, k, k', hk, hk', hkeep⟩ := key hc trivial
    obtain ⟨S, S', m, pre, post, hμ⟩ := SlidTriangle.exists_move_dressedThree A π
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ A.three_le hσ
      (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha) (P := P)
      ⟨underlies_dressedApex D T J ν hJ J' ν' hJ' σ A.three_le hσ _, trivial, hc,
        (hU.stepMaps_three (SlidTriangle.slidRenumber_inverse _ _ _) ha hP hQ hk hk' hkeep).1,
        (hU.stepMaps_three (SlidTriangle.slidRenumber_inverse _ _ _) ha hP hQ hk hk' hkeep).2⟩
    exact ⟨S, S', pre, m, post, hμ⟩

end ClarkMorrisonWalker

end

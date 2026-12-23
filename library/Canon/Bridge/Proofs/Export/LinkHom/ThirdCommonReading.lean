/-
Third moves whose formal and disoriented maps are read at the apex by one dressed step.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdStepReading
import Canon.Bridge.Proofs.Export.LinkHom.ApexMirrorKobMap
import Canon.Bridge.Proofs.Export.LinkHom.ApexThreeKobMap
import Canon.Bridge.Proofs.Export.LinkHom.CommonReadings

/-!
# Common readings of third moves

A third move is read at the apex of its triangle as a third move between renumbered codes.  This
reading has the formal map of the step, as the chain map cut at the apex is up to sign homotopic
to that of the step, and reads all its disoriented maps; read backwards it serves the inverse.

## Main results

* `Export.hasCommonReading_r3`, `Export.hasCommonReading_r3Inv`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

open CategoryTheory BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle' codeMap)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (DressedStep PointColouring ReidemeisterMove lastThreeCrossing)
open ClarkMorrisonWalker ClarkMorrisonWalker.Triangle

namespace Export

/-- A step whose maps are inverse to those of a step read by one move has a common reading: that
move, read backwards. -/
theorem hasCommonReading_reversed {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    {σ' : MovieStep Y X}
    (hu : ∀ {S S' : Canon.LinkDiagram} {pre : X.linkCode.Relabelling S}
      {μ : ReidemeisterMove S S'} {post : S'.Relabelling Y.linkCode},
      DressedStep.Underlies ⟨S, S', pre, .move μ, post⟩ σ.toKnot →
        (DressedStep.reversed μ pre post).Underlies σ'.toKnot)
    (hinv : ∀ φ : recordComplex GaussianInt gaussianI Y ⟶ recordComplex GaussianInt gaussianI X,
      IsStepMap σ' φ → ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI Y)
        (recordComplex GaussianInt gaussianI X), e.hom = φ ∧ IsStepMap σ e.inv)
    (hcomp : ∀ (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar)
      (so : LinearOrder X.State) (so' : LinearOrder Y.State),
      (toKobUpToSign ℤ).map (codeMap hY hX so' so (σ'.map so' so)) ≫
        (toKobUpToSign ℤ).map (codeMap hX hY so so' (σ.map so so')) = 𝟙 _)
    (h : ∀ (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar)
      (so : LinearOrder X.State) (so' : LinearOrder Y.State),
      ∃ (S S' : Canon.LinkDiagram) (pre : X.linkCode.Relabelling S)
        (μ : ReidemeisterMove S S') (post : S'.Relabelling Y.linkCode),
        let M : DressedStep X.linkCode Y.linkCode := ⟨S, S', pre, .move μ, post⟩
        M.Underlies σ.toKnot ∧ M.HasOuterPoints ∧ M.Compat X.leftColour Y.leftColour ∧
          M.IsKobMap hX hY ((toKobUpToSign ℤ).map (codeMap hX hY so so' (σ.map so so'))) ∧
          ∀ φ, IsStepMap σ φ → ∃ ψ, IsReadMap M ψ ∧
            (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ) :
    HasCommonReading σ' := fun hY hX so' so => by
  obtain ⟨S, S', pre, μ, post, hμ, ho, hc, hg, hread⟩ := h hX hY so so'
  refine ⟨DressedStep.reversed μ pre post, hu hμ, ?_, DressedStep.compat_reversed μ pre post hc,
    DressedStep.isKobMap_reversed hg (hcomp hX hY so so'), fun φ hφ => ?_⟩
  · cases μ <;> exact ho
  · obtain ⟨e, rfl, he⟩ := hinv φ hφ
    exact exists_isReadMap_reversed hX hY ho hc e (hread e.inv he)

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

set_option maxHeartbeats 1600000 in
/-- The chain map cut at the apex has, up to sign, the map of the step on the codes. -/
theorem toKobUpToSign_codeMap_apexBracketMap
    (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
    (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
    (so : LinearOrder (firstRecord D T J ν hJ).State)
    (so' : LinearOrder (secondRecord D T J' ν' hJ').State) :
    (toKobUpToSign ℤ).map (codeMap hX hY so so' (apexBracketMap D T J ν hJ J' ν' hJ' so so')) =
      (toKobUpToSign ℤ).map (codeMap hX hY so so'
        ((thirdStep D T J ν hJ J' ν' hJ').map so so')) := by
  obtain ⟨n, hn, k, hk⟩ := exists_homotopyEntries_apexMap h a b c
  have e := D.toKobUpToSign_actEntry_eq (f := apexEntry (h := h) (a := a) (b := b) (c := c))
    (g := (LocalStep.r3 h a b c).entry) T J ν hJ J' ν' hJ' n hn hk
    (isChainMap_apexMap h a b c) (LocalStep.r3 h a b c).isChainMap_entry so so'
  unfold OrientedTangleDiagram.codeMap
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact congrArg (fun f => _ ≫ f ≫ _) e

/-- One move between renumbered codes has the formal map of a third move and reads all its
disoriented maps. -/
theorem exists_commonMoveReading_r3
    (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
    (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
    (so : LinearOrder (firstRecord D T J ν hJ).State)
    (so' : LinearOrder (secondRecord D T J' ν' hJ').State) :
    ∃ (S S' : Canon.LinkDiagram) (pre : (firstRecord D T J ν hJ).linkCode.Relabelling S)
      (μ : ReidemeisterMove S S') (post : S'.Relabelling (secondRecord D T J' ν' hJ').linkCode),
      let M : DressedStep _ _ := ⟨S, S', pre, .move μ, post⟩
      M.Underlies (thirdStep D T J ν hJ J' ν' hJ').toKnot ∧ M.HasOuterPoints ∧
        M.Compat (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour ∧
        M.IsKobMap hX hY ((toKobUpToSign ℤ).map (codeMap hX hY so so'
          ((thirdStep D T J ν hJ J' ν' hJ').map so so'))) ∧
        ∀ φ, IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ →
          ∃ ψ, IsReadMap M ψ ∧
            (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ := by
  let A := apexTriangle D T J ν hJ J' ν' hJ'
  obtain ⟨σ, hσ⟩ := Fin.exists_perm_lastThree A.three_le A.corner_injective
  let P : DressedStep (firstRecord D T J ν hJ).linkCode
      (secondRecord D T J' ν' hJ').linkCode → Prop := fun M =>
    M.Underlies (thirdStep D T J ν hJ J' ν' hJ').toKnot ∧ M.HasOuterPoints ∧
      M.Compat (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour ∧
      M.IsKobMap hX hY ((toKobUpToSign ℤ).map (codeMap hX hY so so'
        ((thirdStep D T J ν hJ J' ν' hJ').map so so'))) ∧
      ∀ φ, IsStepMap (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') φ →
        ∃ ψ, IsReadMap M ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ
  have key : ∀ {M : DressedStep (firstRecord D T J ν hJ).linkCode
        (secondRecord D T J' ν' hJ').linkCode},
      M.Compat (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour →
      M.HasOuterPoints →
      (Canon.VirtualTangleDiagram.ofLinkDiagram M.source).IsPlanar ∧
        (Canon.VirtualTangleDiagram.ofLinkDiagram M.target).IsPlanar ∧
          ∃ k k', M.source.IsLeftColouring k ∧ M.target.IsLeftColouring k' ∧
            M.step.KeepsColours k k' := by
    intro M hc ho
    obtain ⟨c₁, c₂, e₁, hstep, e₂⟩ := hc
    have hl₁ := Canon.LinkHomology.isLeftColouring_of_comp_point M.pre
      (firstRecord D T J ν hJ).isLeftColouring_leftColour e₁
    have hl₂ : M.target.IsLeftColouring c₂ :=
      (funext e₂ : (fun p => (secondRecord D T J' ν' hJ').leftColour (M.post.point p)) = c₂) ▸
        (secondRecord D T J' ν' hJ').isLeftColouring_leftColour.comp_point M.post
    refine ⟨SlidTriangle.isPlanar_of_relabelling M.pre.inverse hX,
      SlidTriangle.isPlanar_of_relabelling M.post hY, c₁, c₂, hl₁, hl₂,
      hstep.keepsColours hl₁ hl₂ ?_⟩
    obtain ⟨S, S', pre, step, post⟩ := M
    cases step with
    | move m => cases m <;> exact ho
    | unmove m => cases m <;> exact ho
    | _ => trivial
  rcases Bool.eq_false_or_eq_true (triangleCircle (heights h) (apex h)) with ha | ha
  · have hU := isHoleStates_mirrorThree D T J ν hJ J' ν' hJ' σ A.three_le hσ ha
    have hc := compat_dressedMirrorApex D T J ν hJ J' ν' hJ' σ A.three_le hσ
      (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha)
    obtain ⟨hP, hQ, k, k', hk, hk', hkeep⟩ := key hc trivial
    obtain ⟨S, S', μ, pre, post, hμ⟩ := SlidTriangle.exists_move_dressedMirrorThree A
      (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ
      A.three_le hσ (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha) (P := P)
      ⟨underlies_dressedMirrorApex D T J ν hJ J' ν' hJ' σ A.three_le hσ _, trivial, hc,
        toKobUpToSign_codeMap_apexBracketMap D T J ν hJ J' ν' hJ' hX hY so so' ▸
          isKobMap_dressedMirrorApex D T J ν hJ J' ν' hJ' σ A.three_le hσ hX hY ha,
        (hU.stepMaps_mirrorThree (SlidTriangle.slidRenumber_inverse _ _ _) ha hP hQ hk hk'
          hkeep).2⟩
    exact ⟨S, S', pre, μ, post, hμ⟩
  · have hU := isHoleStates_three D T J ν hJ J' ν' hJ' σ A.three_le hσ ha
    have hc := compat_dressedApex D T J ν hJ J' ν' hJ' σ A.three_le hσ
      (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha)
    obtain ⟨hP, hQ, k, k', hk, hk', hkeep⟩ := key hc trivial
    obtain ⟨S, S', μ, pre, post, hμ⟩ := SlidTriangle.exists_move_dressedThree A
      (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ
      A.three_le hσ (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha) (P := P)
      ⟨underlies_dressedApex D T J ν hJ J' ν' hJ' σ A.three_le hσ _, trivial, hc,
        toKobUpToSign_codeMap_apexBracketMap D T J ν hJ J' ν' hJ' hX hY so so' ▸
          isKobMap_dressedApex D T J ν hJ J' ν' hJ' σ A.three_le hσ hX hY ha,
        (hU.stepMaps_three (SlidTriangle.slidRenumber_inverse _ _ _) ha hP hQ hk hk' hkeep).2⟩
    exact ⟨S, S', pre, μ, post, hμ⟩

/-- A third move has a common reading. -/
theorem hasCommonReading_r3 :
    HasCommonReading (MovieStep.act D (.r3 h a b c) T J ν hJ J' ν' hJ') := fun hX hY so so' =>
  let ⟨S, S', pre, μ, post, hμ⟩ :=
    exists_commonMoveReading_r3 D T J ν hJ J' ν' hJ' hX hY so so'
  ⟨⟨S, S', pre, .move μ, post⟩, hμ⟩

/-- The inverse of a third move has a common reading: that of the move, read backwards. -/
theorem hasCommonReading_r3Inv :
    HasCommonReading (MovieStep.act D (.r3Inv h a b c) T J' ν' hJ' J ν hJ) :=
  hasCommonReading_reversed (σ := thirdStep D T J ν hJ J' ν' hJ')
    (fun hu => MovieStep.underlies_thirdStepInv D T J ν hJ J' ν' hJ' hu hu.1
      (DressedStep.reversed_stepRel _ _ _))
    (fun _ ⟨hω, e, he, hφ⟩ => ⟨e, he, hω, hφ⟩)
    (MovieStep.toKobUpToSign_thirdStepInv_comp D T J ν hJ J' ν' hJ')
    (exists_commonMoveReading_r3 D T J ν hJ J' ν' hJ')

end Export

end

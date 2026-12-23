/-
Twists behind the canonical unitaries of their collapses.
-/
import Canon.Lemmas.ConformalNet.MuIndexFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Relaxed
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwistRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Bands

/-!
# Twists and their collapses

A twist reads the upper half through its collapse. Behind the canonical unitary of the collapse
between the two vacuum sectors it commutes with the upper half, and, where the collapse translates
the identity segment, with the upper half continued to the end of the identity defect.

## Main results

* `FieldTheoryResults.ConformalNets.exists_vacuumUnitary`: unitaries of vacuum sectors over homomorphisms.
* `FieldTheoryResults.ConformalNets.exists_collapseUnitary`,
  `FieldTheoryResults.ConformalNets.exists_collapseUnitaryRight`: the unitaries of left and right twists.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard)

variable {O : Operations} {A B : FiniteNet} {E : Defect A B} {c : ℝ → ℝ} {hc : IsGapCollapse c}

/-- **A bijective homomorphism of the upper halves of two defects has a unitary between their
vacuum sectors** that intertwines both halves over it. -/
theorem exists_vacuumUnitary {F : Defect A B}
    (α : NormalStarAlgHom (F.net.alg standard).alg (E.net.alg standard).alg)
    (hα : Function.Bijective α.toStarAlgHom) :
    ∃ Z : (O.vacuum F).sector.space ≃ₗᵢ[ℂ] (O.vacuum E).sector.space,
      (∀ z r, Z ((O.vacuum F).sector.upper _ isUpper_standard z r) =
        (O.vacuum E).sector.upper _ isUpper_standard (α z) (Z r)) ∧
      ∀ y r, Z (((O.vacuum F).sector.toBimodule.right y).unop r) =
        ((O.vacuum E).sector.toBimodule.right (α y)).unop (Z r) := by
  obtain ⟨U, hU⟩ := exists_isCanonicalUnitary (O.standard F) (O.standard E) α hα
  obtain ⟨hl₀, hr₀⟩ := O.isBimoduleUnitary_vacuumIso F
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso E
  let Z : (O.vacuum F).sector.space ≃ₗᵢ[ℂ] (O.vacuum E).sector.space :=
    (O.vacuumIso F).symm.trans (U.trans (O.vacuumIso E))
  have hZ : ∀ w, Z (O.vacuumIso F w) = O.vacuumIso E (U w) := fun w =>
    congrArg (fun r => O.vacuumIso E (U r)) ((O.vacuumIso F).symm_apply_apply w)
  refine ⟨Z, fun z r => ?_, fun y r => ?_⟩ <;> obtain ⟨w, rfl⟩ := (O.vacuumIso F).surjective r
  · exact (congrArg Z (hl₀ z w).symm).trans ((hZ _).trans
      ((congrArg (O.vacuumIso E) (hU.1 z w)).trans
        ((hl (α z) (U w)).trans
          (congrArg ((O.vacuum E).sector.toBimodule.left (α z)) (hZ w)).symm)))
  · exact (congrArg Z (hr₀ y w).symm).trans ((hZ _).trans ((congrArg (O.vacuumIso E)
      (hU.right y w)).trans ((hr (α y) (U w)).trans
        (congrArg ((O.vacuum E).sector.toBimodule.right (α y)).unop (hZ w)).symm)))

/-- **A left twist behind the unitary of its collapse commutes with the upper half continued to
the white end.** -/
theorem exists_collapseUnitary (hshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3)
    {t : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    (ht : IsLeftTwist O hc t) :
    ∃ Z : (O.vacuum (O.comp (Defect.identity A) E)).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum E).sector.space,
      CommutesSecond (O.vacuum (O.comp (Defect.identity A) E)).sector (O.vacuum E).sector
          (Z : _ →L[ℂ] (O.vacuum E).sector.space) ∧
        IsWhiteEndMap (O.leftUnit E).sector (O.vacuum (O.comp (Defect.identity A) E)).sector
          ((Z.symm : (O.vacuum E).sector.space →L[ℂ] _) ∘L
            (t.symm : (O.leftUnit E).sector.space →L[ℂ] (O.vacuum E).sector.space)) := by
  have htw := ht.comp_left hshift
  obtain ⟨α, hα, htu, -⟩ := ht
  let F := O.comp (Defect.identity A) E
  obtain ⟨Z, hZu, hZr⟩ := exists_vacuumUnitary (O := O) (F := F) α hα.1
  have hwhite := comp_white_of_collapse A.isConformal hα hshift hα hshift
    (T := (Z : (O.vacuum F).sector.space →L[ℂ] (O.vacuum E).sector.space))
    (fun z => ContinuousLinearMap.ext (hZu z)) fun y => ContinuousLinearMap.ext (hZr y)
  refine ⟨Z, fun n => hwhite (A.net.map toGluingWhite n), fun z =>
    comp_toWhiteEnd F.isDefect (fun x => ?_) (fun z => ?_) z⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨r, rfl⟩ := t.surjective v
    obtain ⟨w, rfl⟩ := Z.surjective r
    show Z.symm (t.symm ((O.leftUnit E).sector.upper _ isUpper_standard x (t (Z w)))) =
      (O.vacuum F).sector.upper _ isUpper_standard x (Z.symm (t.symm (t (Z w))))
    rw [← htu, t.symm_apply_apply, t.symm_apply_apply, ← hZu, Z.symm_apply_apply,
      Z.symm_apply_apply]
  · obtain ⟨n, rfl⟩ := A.net.map_surjective_of_inverse toGluingWhite
      (Interval.Emb.shift 1 (by norm_num [gluingInterval, gluingWhite])
        (by norm_num [gluingInterval, gluingWhite]))
      (Interval.Emb.ext (funext fun t => Subtype.ext
        (show (t : ℝ) + 1 + -1 = (t : ℝ) by ring))) z
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨r, rfl⟩ := t.surjective v
    obtain ⟨w, rfl⟩ := Z.surjective r
    show Z.symm (t.symm ((O.leftUnit E).sector.secondBimodule.left n (t (Z w)))) =
      (O.vacuum F).sector.white _ isWhite_gluingWhite (A.net.map toGluingWhite n)
        (Z.symm (t.symm (t (Z w))))
    refine (congrArg (fun r => Z.symm (t.symm r)) (htw n (Z w)).symm).trans ?_
    refine (congrArg Z.symm (t.symm_apply_apply _)).trans ?_
    refine ((congrArg Z.symm (DFunLike.congr_fun (hwhite (A.net.map toGluingWhite n)) w).symm).trans
      (Z.symm_apply_apply _)).trans ?_
    exact congrArg ((O.vacuum F).sector.white _ isWhite_gluingWhite (A.net.map toGluingWhite n))
      ((congrArg Z.symm (t.symm_apply_apply (Z w))).trans (Z.symm_apply_apply w)).symm

/-- **A right twist behind the unitary of its collapse commutes with the upper half continued to
the black end.** -/
theorem exists_collapseUnitaryRight (hshift : ∀ y ≤ (-1 : ℝ), c y = y + 2 / 3)
    {t : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    (ht : IsRightTwist O hc t) :
    ∃ Z : (O.vacuum (O.comp E (Defect.identity B))).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum E).sector.space,
      CommutesFirst (O.vacuum (O.comp E (Defect.identity B))).sector (O.vacuum E).sector
          (Z : _ →L[ℂ] (O.vacuum E).sector.space) ∧
        IsBlackEndMap (O.rightUnit E).sector (O.vacuum (O.comp E (Defect.identity B))).sector
          ((Z.symm : (O.vacuum E).sector.space →L[ℂ] _) ∘L
            (t.symm : (O.rightUnit E).sector.space →L[ℂ] (O.vacuum E).sector.space)) := by
  have htb := ht.comp_right hshift
  obtain ⟨α, hα, htu, -⟩ := ht
  let F := O.comp E (Defect.identity B)
  obtain ⟨Z, hZu, hZr⟩ := exists_vacuumUnitary (O := O) (F := F) α hα.1
  have hblack := comp_black_of_mirroredCollapse B.isConformal hα hshift hα hshift
    (T := (Z : (O.vacuum F).sector.space →L[ℂ] (O.vacuum E).sector.space))
    (fun z => ContinuousLinearMap.ext (hZu z)) fun y => ContinuousLinearMap.ext (hZr y)
  refine ⟨Z, fun n => hblack (B.net.map toGluingBlack n), fun z =>
    comp_toBlackEnd F.isDefect (fun x => ?_) (fun z => ?_) z⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨r, rfl⟩ := t.surjective v
    obtain ⟨w, rfl⟩ := Z.surjective r
    show Z.symm (t.symm ((O.rightUnit E).sector.upper _ isUpper_standard x (t (Z w)))) =
      (O.vacuum F).sector.upper _ isUpper_standard x (Z.symm (t.symm (t (Z w))))
    rw [← htu, t.symm_apply_apply, t.symm_apply_apply, ← hZu, Z.symm_apply_apply,
      Z.symm_apply_apply]
  · obtain ⟨n, rfl⟩ := B.net.map_surjective_of_inverse toGluingBlack
      (Interval.Emb.reflect 1 (by norm_num [gluingInterval, gluingBlack])
        (by norm_num [gluingInterval, gluingBlack]))
      (Interval.Emb.ext (funext fun t => Subtype.ext
        (show (1 : ℝ) - (1 - (t : ℝ)) = (t : ℝ) by ring))) z
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨r, rfl⟩ := t.surjective v
    obtain ⟨w, rfl⟩ := Z.surjective r
    show Z.symm (t.symm (((O.rightUnit E).sector.firstBimodule.right n).unop (t (Z w)))) =
      (O.vacuum F).sector.black _ isBlack_gluingBlack (B.net.map toGluingBlack n)
        (Z.symm (t.symm (t (Z w))))
    refine (congrArg (fun r => Z.symm (t.symm r)) (htb n (Z w)).symm).trans ?_
    refine (congrArg Z.symm (t.symm_apply_apply _)).trans ?_
    refine ((congrArg Z.symm (DFunLike.congr_fun (hblack (B.net.map toGluingBlack n)) w).symm).trans
      (Z.symm_apply_apply _)).trans ?_
    exact congrArg ((O.vacuum F).sector.black _ isBlack_gluingBlack (B.net.map toGluingBlack n))
      ((congrArg Z.symm (t.symm_apply_apply (Z w))).trans (Z.symm_apply_apply w)).symm

end FieldTheoryResults.ConformalNets

end

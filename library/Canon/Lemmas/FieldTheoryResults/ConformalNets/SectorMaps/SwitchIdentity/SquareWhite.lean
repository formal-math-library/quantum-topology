/-
The flip after a moved left quasi-identity, tested below.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.PairEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.LongLowerWhite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# The flip after a moved left quasi-identity

On a sector whiskered by a defect and an identity defect, a moved quasi-identity is compared with
the flip after a map of the first factor. Maps into the vacuum sector of the lower defect that
respect a lower half longer on the white side carry both to their namesakes on vacuum sectors and
resolve the sector.

## Main results

* `FieldTheoryResults.ConformalNets.flipQuasiLeft_eq`: the equation on the sector.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard WhiteEmb isUpper_standard isLower_standard_reverse isLower_rightPart)

variable {op : Operations} {A B C : FiniteNet} {D : Defect A B} {E E' : Defect B C}
  {K : DefectSector E E'} {G : GapShift} {c : ℝ → ℝ}
  {U₀ : (op.middle B).space ≃ₗᵢ[ℂ] (op.vacuum (Defect.identity B)).sector.space}
  {pI : op.VacuumPresentation D (Defect.identity B)}
  {pJ : op.VacuumPresentation (Defect.identity B) E'}
  {p₁ : op.VacuumPresentation (op.comp D (Defect.identity B)) E'}
  {p₂ : op.VacuumPresentation D (op.comp (Defect.identity B) E')}
  {pD : op.VacuumPresentation D E'}
  {P : Defect A C} {L : DefectSector (op.comp (op.comp D (Defect.identity B)) E') P}

/-- **An equation of moved left quasi-identities and flips on vacuum sectors gives the one on
every sector**, at the bounded vectors. -/
theorem flipQuasiLeft_eq (hp : Operations.IsAssociativeTriple pI pJ p₁ p₂)
    (hU₀ : IsGapUnit c c (op.middle B) U₀) {J : Interval} (j : WhiteEmb J standard)
    (hj : ∀ t, (j.toFun t : ℝ) = t) {m : (B.net.alg J).Elements}
    {Ψ : (op.whiskerLeft (Defect.identity B) K).sector.space ≃ₗᵢ[ℂ] K.sector.space}
    (hΨ : IsTranslatedQuasiLeft U₀ (E.net.white j m) (E'.net.white j m) K Ψ)
    {Ψ₀ : (op.whiskerLeft (Defect.identity B) (op.vacuum E')).sector.space ≃ₗᵢ[ℂ]
      (op.vacuum E').sector.space}
    (hΨ₀ : IsTranslatedQuasiLeft U₀ (E'.net.white j m) (E'.net.white j m) (op.vacuum E') Ψ₀)
    {R₀ : (op.vacuum (op.comp (Defect.identity B) E')).sector.space →L[ℂ]
      (op.whiskerLeft (Defect.identity B) (op.vacuum E')).sector.space}
    (hR₀ : IsPairMap pJ (op.leftFusion (Defect.identity B) (op.vacuum E'))
      (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) R₀)
    {F : (op.vacuum (op.comp D E')).sector.space →L[ℂ] (op.vacuum (op.comp D E')).sector.space}
    (hF : IsFlipOperator G (op.firstPartRep D E') (op.secondPartRep D E') F)
    {FK : (op.whiskerLeft D K).sector.space →L[ℂ] (op.whiskerLeft D K).sector.space}
    (hFK : IsFlipOperator G
      (((op.whiskerLeft D K).sector.upper _ isUpper_standard).comp
        ((op.fusion D E).left standard).toStarAlgHom)
      (((op.whiskerLeft D K).sector.upper _ isUpper_standard).comp
        ((op.fusion D E).right standard).toStarAlgHom) FK)
    {PΨ : (op.whiskerLeft D (op.whiskerLeft (Defect.identity B) K)).sector.space →L[ℂ]
      (op.whiskerLeft D K).sector.space}
    (hPΨ : IsPairMap (op.leftFusion D (op.whiskerLeft (Defect.identity B) K))
      (op.leftFusion D K) (ContinuousLinearMap.id ℂ _) (Ψ : _ →L[ℂ] K.sector.space) PΨ)
    {Pv : (op.vacuum (op.comp D (op.comp (Defect.identity B) E'))).sector.space →L[ℂ]
      (op.vacuum (op.comp D E')).sector.space}
    (hPv : IsPairMap p₂ pD (ContinuousLinearMap.id ℂ _)
      ((Ψ₀ : _ →L[ℂ] (op.vacuum E').sector.space) ∘L R₀) Pv)
    {Z : (op.vacuum (op.comp D (Defect.identity B))).sector.space →L[ℂ]
      (op.vacuum D).sector.space}
    (hZ : CommutesFirst (op.vacuum (op.comp D (Defect.identity B))).sector (op.vacuum D).sector Z)
    {RK : (op.whiskerLeft (op.comp D (Defect.identity B)) K).sector.space →L[ℂ]
      (op.whiskerLeft D K).sector.space}
    (hRK : IsPairMap (op.leftFusion (op.comp D (Defect.identity B)) K) (op.leftFusion D K) Z
      (ContinuousLinearMap.id ℂ _) RK)
    {Rv : (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.space →L[ℂ]
      (op.vacuum (op.comp D E')).sector.space}
    (hRv : IsPairMap p₁ pD Z (ContinuousLinearMap.id ℂ _) Rv)
    {X Y : L.sector.space →L[ℂ]
      (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.space}
    (hX : ∀ z, X ∘L L.sector.upper _ isUpper_standard z =
      (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.upper _ isUpper_standard z ∘L
        X)
    (hY : ∀ z, Y ∘L L.sector.upper _ isUpper_standard z =
      (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.upper _ isUpper_standard z ∘L
        Y)
    (hXY : ∀ v, Pv (SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D (Defect.identity B) E').hom) (X v)) = F (Rv (Y v)))
    (ξ : (op.standard (op.comp (op.comp D (Defect.identity B)) E')).boundedVectors
      (op.whiskerLeft (op.comp D (Defect.identity B)) K).sector.toBimodule)
    (η : L.sector.space) :
    PΨ (SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).hom
        (ξ.1 ((op.vacuumIso (op.comp (op.comp D (Defect.identity B)) E')).symm (X η)))) =
      FK (RK (ξ.1 ((op.vacuumIso (op.comp (op.comp D (Defect.identity B)) E')).symm (Y η)))) := by
  obtain ⟨-, -, hA⟩ := (Operations.exists_whiskerCompositeLeft pI K).choose_spec
  obtain ⟨-, -, g₃, g₄⟩ := IsFlipOperator.gap_bounds G
  have hJ : J.hi < 0 := (hj _).symm.le.trans_lt (j.neg ⟨J.hi, J.hi_mem⟩)
  let ε : ℝ := min (1 / 6) (min (1 / 3 - G.gap.hi) (-J.hi))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hε₆ : ε ≤ 1 / 6 := min_le_left _ _
  have hεG : ε ≤ 1 / 3 - G.gap.hi := (min_le_right _ _).trans (min_le_left _ _)
  have hεJ : ∀ t, (j.toFun t : ℝ) ≤ -ε := fun t =>
    (hj t).le.trans (t.2.2.trans (le_neg.1 ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨ι, T, hT, hTl, hTw⟩ := exists_resolution_longLowerWhite K.sector
    (op.isVacuum_vacuum E') B.isConformal E'.isDefect hε (by linarith)
  have hTs : ∀ i, CommutesSecond K.sector (op.vacuum E').sector (T i) := fun i n =>
    hTw i gluingWhite isWhite_gluingWhite (show (-1 / 3 : ℝ) ≤ -ε by linarith)
      (B.net.map toGluingWhite n)
  obtain ⟨PT, hPT, hPTres⟩ := exists_isPairMap_resolution (op.leftFusion D K) pD
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl) hTs
  refine (hPTres isResolution_one hT).ext fun i => ?_
  obtain ⟨P', hP'⟩ := exists_isPairMap (op.leftFusion (op.comp D (Defect.identity B)) K) p₁
    (a := ContinuousLinearMap.id ℂ _) (fun _ => rfl) (hTs i.2)
  obtain ⟨g, hg⟩ := exists_isPairMap (op.leftFusion (Defect.identity B) K) pJ
    (a := ContinuousLinearMap.id ℂ _) (fun _ => rfl) (hTs i.2)
  have hgs := hg.comp_gluingWhite B.isConformal (commutesFirst_id _) fun _ => rfl
  obtain ⟨g', hg'⟩ := exists_isPairMap (op.leftFusion (Defect.identity B) K)
    (op.leftFusion (Defect.identity B) (op.vacuum E'))
    (a := ContinuousLinearMap.id ℂ _) (fun _ => rfl) (hTs i.2)
  obtain ⟨PG, hPG⟩ := exists_isPairMap (op.leftFusion D (op.whiskerLeft (Defect.identity B) K))
    p₂ (a := ContinuousLinearMap.id ℂ _) (fun _ => rfl) hgs
  -- the quasi-identities
  have eΨ : T i.2 ∘L (Ψ : _ →L[ℂ] K.sector.space) =
      ((Ψ₀ : _ →L[ℂ] (op.vacuum E').sector.space) ∘L R₀) ∘L g := by
    have e : R₀ ∘L g = g' := by
      have h := hR₀.comp (commutesFirst_id _) hg
      rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp] at h
      exact h.unique (commutesFirst_id _) hg'
    refine ContinuousLinearMap.ext fun v => ?_
    refine (hΨ.natural hU₀.1 hΨ₀ (comp_upper_white (hTw i.2) hε isUpper_standard
      (show (-1 : ℝ) < -ε by linarith) j hεJ m) (hTl i.2 _) hg' v).trans ?_
    exact congrArg Ψ₀ (DFunLike.congr_fun e v).symm
  have e₁ : PT i ∘L PΨ = Pv ∘L PG := by
    have h := (hPT i).comp (commutesFirst_id _) hPΨ
    have h' := hPv.comp (commutesFirst_id _) hPG
    rw [eΨ, ContinuousLinearMap.id_comp] at h
    rw [ContinuousLinearMap.id_comp] at h'
    exact h.unique (commutesFirst_id _) h'
  have e₂ : PT i ∘L FK = F ∘L PT i :=
    (hPT i).comp_flip_second B.isConformal (commutesFirst_id _) (hTw i.2) (fun _ _ _ => rfl) hε
      (by linarith) hεG hFK hF
  have e₃ : SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D (Defect.identity B) E').hom) ∘L P' =
      PG ∘L SectorHom.toCLM (Operations.whiskerCompositeLeft pI K).hom :=
    hA.natural_pairMap hp (commutesFirst_id _) (commutesFirst_id _) (commutesFirst_id _)
      (isPairMap_id pI) hg hP' hPG
  have e₄ : PT i ∘L RK = Rv ∘L P' := by
    have h := (hPT i).comp hZ hRK
    have h' := hRv.comp (commutesFirst_id _) hP'
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h'
    exact h.unique hZ h'
  -- the coordinate of the tested vector
  have hP'l : ∀ z, P' ∘L (op.whiskerLeft (op.comp D (Defect.identity B)) K).sector.lower _
      isLower_standard_reverse z =
      (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.lower
        _ isLower_standard_reverse z ∘L P' :=
    hP'.comp_lower (commutesFirst_id _) (fun _ => rfl) fun y => by
      rw [← K.sector.lower_incl isLower_rightPart isLower_standard_reverse
          (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)),
        ← (op.vacuum E').sector.lower_incl isLower_rightPart isLower_standard_reverse
          (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))]
      exact hTl i.2 _
  obtain ⟨n, hn⟩ := Operations.exists_vacuum_coord
    ((op.standard (op.comp (op.comp D (Defect.identity B)) E')).boundedVectorsComp
      (X := (op.whiskerLeft (op.comp D (Defect.identity B)) K).sector.toBimodule)
      (X' := (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.toBimodule)
      P' (fun y => hP'l _) ξ)
  have hn' : ∀ r, P' (ξ.1 ((op.vacuumIso (op.comp (op.comp D (Defect.identity B)) E')).symm r)) =
      (op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.upper _ isUpper_standard n
        r := fun r =>
    (hn _).trans (((op.isBimoduleUnitary_vacuumIso _).1 n _).trans (congrArg
      ((op.vacuum (op.comp (op.comp D (Defect.identity B)) E')).sector.toBimodule.left n)
      ((op.vacuumIso (op.comp (op.comp D (Defect.identity B)) E')).apply_symm_apply r)))
  refine (DFunLike.congr_fun e₁ _).trans ?_
  refine (congrArg Pv ((DFunLike.congr_fun e₃ _).symm.trans (congrArg (SectorHom.toCLM
    (op.vacuumFunctor.map (op.compAssociator D (Defect.identity B) E').hom))
    ((hn' _).trans (DFunLike.congr_fun (hX n) η).symm)))).trans ((hXY _).trans ?_)
  exact ((DFunLike.congr_fun e₂ _).trans (congrArg F ((DFunLike.congr_fun e₄ _).trans
    (congrArg Rv ((hn' _).trans (DFunLike.congr_fun (hY n) η).symm))))).symm

end FieldTheoryResults.ConformalNets

end

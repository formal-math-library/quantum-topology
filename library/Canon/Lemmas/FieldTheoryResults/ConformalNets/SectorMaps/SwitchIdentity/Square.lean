/-
The flip behind a moved quasi-identity, tested below.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.PairEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.LongLower
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Resolution
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# The flip behind a moved quasi-identity

On a sector whiskered by an identity defect and one more defect, the flip behind a moved
quasi-identity is compared with a map of the second factor. Maps into the vacuum sector of the
lower defect that respect a longer lower half carry both to their namesakes on vacuum sectors and
resolve the sector, so an equation on vacuum sectors gives the one on the sector.

## Main results

* `FieldTheoryResults.ConformalNets.flipQuasi_eq`: the equation on the sector.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard BlackEmb isUpper_standard isLower_standard_reverse isLower_leftPart)

variable {op : Operations} {A B C : FiniteNet} {D D' : Defect A B} {E : Defect B C}
  {H : DefectSector D D'} {G : GapShift} {c d : ℝ → ℝ} {hc : IsGapCollapse c}
  {hd : IsGapCollapse d}
  {U₀ : (op.middle B).space ≃ₗᵢ[ℂ] (op.vacuum (Defect.identity B)).sector.space}
  {pI : op.VacuumPresentation D' (Defect.identity B)}
  {pJ : op.VacuumPresentation (Defect.identity B) E}
  {p₁ : op.VacuumPresentation (op.comp D' (Defect.identity B)) E}
  {p₂ : op.VacuumPresentation D' (op.comp (Defect.identity B) E)}
  {pD : op.VacuumPresentation D' E}
  {α γ : NormalStarAlgHom ((op.comp D (Defect.identity B)).net.alg standard).alg
    (D.net.alg standard).alg}
  {β δ : NormalStarAlgHom ((op.comp D' (Defect.identity B)).net.alg standard).alg
    (D'.net.alg standard).alg}
  {P : Defect A C} {K : DefectSector (op.comp D' (op.comp (Defect.identity B) E)) P}

/-- **An equation of flipped moved quasi-identities on vacuum sectors gives the one on every
sector**, at the bounded vectors. -/
theorem flipQuasi_eq (hp : Operations.IsAssociativeTriple pI pJ p₁ p₂)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hU₀ : IsGapUnitRight c c (op.middle B) U₀)
    (hα : IsMirroredCollapseHom (op.fusion D (Defect.identity B)) hc α)
    (hβ : IsMirroredCollapseHom (op.fusion D' (Defect.identity B)) hc β)
    (hγ : IsMirroredCollapseHom (op.fusion D (Defect.identity B)) hd γ)
    (hδ : IsMirroredCollapseHom (op.fusion D' (Defect.identity B)) hd δ)
    (hshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3) {J : Interval} (j : BlackEmb J standard)
    (hj : ∀ t, (j.toFun t : ℝ) = t) {m : (B.net.alg J).Elements}
    (hxα : ∀ z, D.net.black j m * α z = γ z * D.net.black j m)
    (hx' : D'.net.black j m ∈ unitary (D'.net.alg standard).Elements)
    (hxβ : ∀ z, D'.net.black j m * β z = δ z * D'.net.black j m)
    {Ψ : (op.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hΨ : IsTranslatedQuasi U₀ (D.net.black j m) (D'.net.black j m) H Ψ)
    {Ψ₀ : (op.whiskerRight (op.vacuum D') (Defect.identity B)).sector.space ≃ₗᵢ[ℂ]
      (op.vacuum D').sector.space}
    (hΨ₀ : IsTranslatedQuasi U₀ (D'.net.black j m) (D'.net.black j m) (op.vacuum D') Ψ₀)
    {R₀ : (op.vacuum (op.comp D' (Defect.identity B))).sector.space →L[ℂ]
      (op.whiskerRight (op.vacuum D') (Defect.identity B)).sector.space}
    (hR₀ : IsPairMap pI (op.rightFusion (op.vacuum D') (Defect.identity B))
      (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) R₀)
    {F : (op.vacuum (op.comp D' E)).sector.space →L[ℂ] (op.vacuum (op.comp D' E)).sector.space}
    (hF : IsFlipOperator G (op.firstPartRep D' E) (op.secondPartRep D' E) F)
    {FH : (op.whiskerRight H E).sector.space →L[ℂ] (op.whiskerRight H E).sector.space}
    (hFH : IsFlipOperator G
      (((op.whiskerRight H E).sector.upper _ isUpper_standard).comp
        ((op.fusion D E).left standard).toStarAlgHom)
      (((op.whiskerRight H E).sector.upper _ isUpper_standard).comp
        ((op.fusion D E).right standard).toStarAlgHom) FH)
    {PΨ : (op.whiskerRight (op.whiskerRight H (Defect.identity B)) E).sector.space →L[ℂ]
      (op.whiskerRight H E).sector.space}
    (hPΨ : IsPairMap (op.rightFusion (op.whiskerRight H (Defect.identity B)) E)
      (op.rightFusion H E) (Ψ : _ →L[ℂ] H.sector.space) (ContinuousLinearMap.id ℂ _) PΨ)
    {Pv : (op.vacuum (op.comp (op.comp D' (Defect.identity B)) E)).sector.space →L[ℂ]
      (op.vacuum (op.comp D' E)).sector.space}
    (hPv : IsPairMap p₁ pD ((Ψ₀ : _ →L[ℂ] (op.vacuum D').sector.space) ∘L R₀)
      (ContinuousLinearMap.id ℂ _) Pv)
    {Z : (op.vacuum (op.comp (Defect.identity B) E)).sector.space →L[ℂ]
      (op.vacuum E).sector.space}
    {RH : (op.whiskerRight H (op.comp (Defect.identity B) E)).sector.space →L[ℂ]
      (op.whiskerRight H E).sector.space}
    (hRH : IsPairMap (op.rightFusion H (op.comp (Defect.identity B) E)) (op.rightFusion H E)
      (ContinuousLinearMap.id ℂ _) Z RH)
    {Rv : (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.space →L[ℂ]
      (op.vacuum (op.comp D' E)).sector.space}
    (hRv : IsPairMap p₂ pD (ContinuousLinearMap.id ℂ _) Z Rv)
    {X Y : K.sector.space →L[ℂ]
      (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.space}
    (hX : ∀ z, X ∘L K.sector.upper _ isUpper_standard z =
      (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.upper _ isUpper_standard z ∘L
        X)
    (hY : ∀ z, Y ∘L K.sector.upper _ isUpper_standard z =
      (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.upper _ isUpper_standard z ∘L
        Y)
    (hXY : ∀ v, F (Pv (SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D' (Defect.identity B) E).inv) (X v))) = Rv (Y v))
    (ξ : (op.standard (op.comp D' (op.comp (Defect.identity B) E))).boundedVectors
      (op.whiskerRight H (op.comp (Defect.identity B) E)).sector.toBimodule) (η : K.sector.space) :
    FH (PΨ (SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv
        (ξ.1 ((op.vacuumIso (op.comp D' (op.comp (Defect.identity B) E))).symm (X η))))) =
      RH (ξ.1 ((op.vacuumIso (op.comp D' (op.comp (Defect.identity B) E))).symm (Y η))) := by
  obtain ⟨-, -, hA⟩ := (Operations.exists_whiskerCompositeRight H pJ).choose_spec
  obtain ⟨g₁, g₂, -, -⟩ := IsFlipOperator.gap_bounds G
  have hJ : 0 < J.lo := (j.pos ⟨J.lo, J.lo_mem⟩).trans_le (hj _).le
  let ε : ℝ := min (1 / 6) (min (G.gap.lo + 1 / 3) J.lo)
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) hJ)
  have hε₆ : ε ≤ 1 / 6 := min_le_left _ _
  have hεG : ε ≤ G.gap.lo + 1 / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hεJ : ∀ t, ε ≤ (j.toFun t : ℝ) := fun t =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (t.2.1.trans (hj t).ge)
  obtain ⟨ι, T, hT, hTl, hTb⟩ := exists_resolution_longLower H.sector (op.isVacuum_vacuum D')
    B.isConformal D'.isDefect hε (by linarith)
  have hTf : ∀ i, CommutesFirst H.sector (op.vacuum D').sector (T i) := fun i y =>
    hTb i gluingBlack isBlack_gluingBlack (show ε ≤ (1 / 3 : ℝ) by linarith)
      (B.net.map toGluingBlack y)
  obtain ⟨PT, hPT, hPTres⟩ := exists_isPairMap_resolution (op.rightFusion H E) pD
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) hTf fun _ _ => rfl
  refine (hPTres hT isResolution_one).ext fun i => ?_
  obtain ⟨P', hP'⟩ := exists_isPairMap (op.rightFusion H (op.comp (Defect.identity B) E)) p₂
    (hTf i.1) (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨g, hg⟩ := exists_isPairMap (op.rightFusion H (Defect.identity B)) pI
    (hTf i.1) (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hgf := hg.comp_gluingBlack B.isConformal (hTf i.1) fun _ => rfl
  obtain ⟨g', hg'⟩ := exists_isPairMap (op.rightFusion H (Defect.identity B))
    (op.rightFusion (op.vacuum D') (Defect.identity B))
    (hTf i.1) (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨PG, hPG⟩ := exists_isPairMap (op.rightFusion (op.whiskerRight H (Defect.identity B)) E)
    p₁ hgf (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  -- the quasi-identities
  have hΨf := hΨ.commutesFirst hid hU₀ hα hβ hγ hδ hshift hxα hx' hxβ
  have eΨ : T i.1 ∘L (Ψ : _ →L[ℂ] H.sector.space) =
      ((Ψ₀ : _ →L[ℂ] (op.vacuum D').sector.space) ∘L R₀) ∘L g := by
    have e : R₀ ∘L g = g' := by
      have h := hR₀.comp (hTf i.1) hg
      rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp] at h
      exact h.unique (hTf i.1) hg'
    refine ContinuousLinearMap.ext fun v => ?_
    refine (hΨ.natural hΨ₀ (hTf i.1) (comp_upper_black (hTb i.1) hε isUpper_standard
      (show ε < (1 : ℝ) by linarith) j hεJ m) (hTl i.1 _) hg' v).trans ?_
    exact congrArg Ψ₀ (DFunLike.congr_fun e v).symm
  have e₁ : PT i ∘L PΨ = Pv ∘L PG := by
    have h := (hPT i).comp hΨf hPΨ
    have h' := hPv.comp hgf hPG
    rw [eΨ, ContinuousLinearMap.id_comp] at h
    rw [ContinuousLinearMap.id_comp] at h'
    exact h.unique (eΨ ▸ CommutesFirst.comp (hTf i.1) hΨf) h'
  have e₂ : PT i ∘L FH = F ∘L PT i :=
    (hPT i).comp_flip B.isConformal (hTf i.1) (hTb i.1) (fun _ _ _ => rfl) hε
      (by linarith) hεG hFH hF
  have e₃ : SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D' (Defect.identity B) E).hom) ∘L PG =
      P' ∘L SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).hom :=
    hA.natural_pairMap hp (hTf i.1) (commutesFirst_id _) hgf hg (isPairMap_id pJ) hPG hP'
  have e₄ : PT i ∘L RH = Rv ∘L P' := by
    have h := (hPT i).comp (commutesFirst_id _) hRH
    have h' := hRv.comp (hTf i.1) hP'
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h'
    exact h.unique (hTf i.1) h'
  have e₅ : ∀ w, PG (SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv w) =
      SectorHom.toCLM (op.vacuumFunctor.map
        (op.compAssociator D' (Defect.identity B) E).inv) (P' w) := fun w => by
    have hh := DFunLike.congr_fun e₃ (SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv w)
    have hi : SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).hom
        (SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv w) = w :=
      DFunLike.congr_fun
        (congrArg SectorHom.toCLM (Operations.whiskerCompositeRight H pJ).inv_hom_id) w
    refine ((DFunLike.congr_fun (congrArg SectorHom.toCLM
      (op.vacuumFunctor.mapIso (op.compAssociator D' (Defect.identity B) E)).hom_inv_id)
      _).symm).trans ?_
    exact congrArg (SectorHom.toCLM (op.vacuumFunctor.map
      (op.compAssociator D' (Defect.identity B) E).inv)) (hh.trans (congrArg P' hi))
  -- the coordinate of the tested vector
  have hP'l : ∀ z, P' ∘L (op.whiskerRight H (op.comp (Defect.identity B) E)).sector.lower _
      isLower_standard_reverse z =
      (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.lower
        _ isLower_standard_reverse z ∘L P' :=
    hP'.comp_lower (hTf i.1) (fun x => by
      rw [← H.sector.lower_incl isLower_leftPart isLower_standard_reverse (le_refl (-1 : ℝ))
          (show (1 / 3 : ℝ) ≤ 1 by norm_num),
        ← (op.vacuum D').sector.lower_incl isLower_leftPart isLower_standard_reverse
          (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
      exact hTl i.1 _) fun _ => rfl
  obtain ⟨n, hn⟩ := Operations.exists_vacuum_coord
    ((op.standard (op.comp D' (op.comp (Defect.identity B) E))).boundedVectorsComp
      (X := (op.whiskerRight H (op.comp (Defect.identity B) E)).sector.toBimodule)
      (X' := (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.toBimodule)
      P' (fun y => hP'l _) ξ)
  have hn' : ∀ r, P' (ξ.1 ((op.vacuumIso (op.comp D' (op.comp (Defect.identity B) E))).symm r)) =
      (op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.upper _ isUpper_standard n
        r := fun r =>
    (hn _).trans (((op.isBimoduleUnitary_vacuumIso _).1 n _).trans (congrArg
      ((op.vacuum (op.comp D' (op.comp (Defect.identity B) E))).sector.toBimodule.left n)
      ((op.vacuumIso (op.comp D' (op.comp (Defect.identity B) E))).apply_symm_apply r)))
  refine (DFunLike.congr_fun e₂ _).trans ?_
  refine (congrArg F ((DFunLike.congr_fun e₁ _).trans (congrArg Pv
    ((e₅ _).trans (congrArg _ ((hn' _).trans (DFunLike.congr_fun (hX n) η).symm)))))).trans ?_
  refine (hXY _).trans ?_
  exact ((DFunLike.congr_fun e₄ _).trans (congrArg Rv ((hn' _).trans
    (DFunLike.congr_fun (hY n) η).symm))).symm

end FieldTheoryResults.ConformalNets

end

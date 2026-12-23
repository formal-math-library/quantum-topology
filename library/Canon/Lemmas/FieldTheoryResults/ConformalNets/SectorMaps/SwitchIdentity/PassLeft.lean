/-
The left pass read by slices through a translation collapse.
-/
import Canon.Lemmas.ConformalNet.MuIndexFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.LeftPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Pass

/-!
# The slices of the left pass

The quasi-identity of a left gap unit reads both halves through a collapse that fixes the gluing
interval. Where elements of the two defects convert that collapse into one that translates the
identity segment, the quasi-identity moved by them reads both halves through the latter, and so
respects the white gluing interval. Through it the slices of a left pass are slices.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsTranslatedQuasiLeft`: the quasi-identity moved by the two elements.

## Main results

* `FieldTheoryResults.ConformalNets.exists_translatedQuasiLeft`,
  `FieldTheoryResults.ConformalNets.IsTranslatedQuasiLeft.commutesSecond`: the moved quasi-identity.
* `FieldTheoryResults.ConformalNets.exists_leftPassSlice`: the slices of the pass.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {O : Operations} {A B : FiniteNet} {D D' : Defect A B} {c d : ℝ → ℝ}
  {hc : IsGapCollapse c} {hd : IsGapCollapse d}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {x : (D.net.alg standard).Elements} {x' : (D'.net.alg standard).Elements}
  {α γ : NormalStarAlgHom ((O.comp (Defect.identity A) D).net.alg standard).alg
    (D.net.alg standard).alg}
  {β δ : NormalStarAlgHom ((O.comp (Defect.identity A) D').net.alg standard).alg
    (D'.net.alg standard).alg}

/-- `Ψ` is the quasi-identity of the gap unit at `H`, moved by `x` above and by `x'` below. -/
def IsTranslatedQuasiLeft
    (U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space)
    (x : (D.net.alg standard).Elements) (x' : (D'.net.alg standard).Elements)
    (H : DefectSector D D')
    (Ψ : (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  ∃ Q, IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := H.sector.secondBimodule) U₀
      (O.leftFusion (Defect.identity A) H).product
      (O.leftFusion (Defect.identity A) H).iso Q ∧
    ∀ η, Ψ (Q η) = H.sector.upper _ isUpper_standard x
      ((H.sector.toBimodule.right (star x')).unop η)

/-- **The moved quasi-identity exists.** -/
theorem exists_translatedQuasiLeft
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    (hx : x ∈ unitary (D.net.alg standard).Elements)
    (hx' : x' ∈ unitary (D'.net.alg standard).Elements) (H : DefectSector D D') :
    ∃ Ψ, IsTranslatedQuasiLeft U₀ x x' H Ψ := by
  obtain ⟨Q, hQ⟩ := exists_isFirstUnit (Y := H.sector.secondBimodule) hU₀
    (O.leftFusion (Defect.identity A) H).product (O.leftFusion (Defect.identity A) H).iso
  obtain ⟨Ψ, hΨ⟩ := exists_movedUnitary H Q hx hx'
  exact ⟨Ψ, Q, hQ, hΨ⟩

/-- **The moved quasi-identity reads both halves through the translating collapse.** -/
theorem IsTranslatedQuasiLeft.intertwines {H : DefectSector D D'}
    {Ψ : (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hU₀ : IsGapUnit c c (O.middle A) U₀)
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    (hβ : IsCollapseHom (O.fusion (Defect.identity A) D') hc β)
    (hxα : ∀ z, x * α z = γ z * x) (hx' : x' ∈ unitary (D'.net.alg standard).Elements)
    (hxβ : ∀ z, x' * β z = δ z * x') (h : IsTranslatedQuasiLeft U₀ x x' H Ψ) :
    (∀ z v, Ψ ((O.whiskerLeft (Defect.identity A) H).sector.upper _ isUpper_standard z v) =
        H.sector.upper _ isUpper_standard (γ z) (Ψ v)) ∧
      ∀ y v, Ψ (((O.whiskerLeft (Defect.identity A) H).sector.toBimodule.right y).unop v) =
        (H.sector.toBimodule.right (δ y)).unop (Ψ v) := by
  obtain ⟨Q, hQ, hΨ⟩ := h
  obtain ⟨q₁, q₂⟩ := quasiIdentity_intertwines hc hc hid hid hU₀
    (H := H.sector) (C := O.leftFusion (Defect.identity A) H) hQ hα hβ
  exact moved_intertwines q₁ q₂ hΨ hxα hx' hxβ

/-- **The moved quasi-identity respects the white gluing interval.** -/
theorem IsTranslatedQuasiLeft.commutesSecond {H : DefectSector D D'}
    {Ψ : (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hU₀ : IsGapUnit c c (O.middle A) U₀)
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    (hβ : IsCollapseHom (O.fusion (Defect.identity A) D') hc β)
    (hγ : IsCollapseHom (O.fusion (Defect.identity A) D) hd γ)
    (hδ : IsCollapseHom (O.fusion (Defect.identity A) D') hd δ)
    (hshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (hxα : ∀ z, x * α z = γ z * x) (hx' : x' ∈ unitary (D'.net.alg standard).Elements)
    (hxβ : ∀ z, x' * β z = δ z * x') (h : IsTranslatedQuasiLeft U₀ x x' H Ψ) :
    CommutesSecond (O.whiskerLeft (Defect.identity A) H).sector H.sector
      (Ψ : (O.whiskerLeft (Defect.identity A) H).sector.space →L[ℂ] H.sector.space) := by
  obtain ⟨h₁, h₂⟩ := h.intertwines hid hU₀ hα hβ hxα hx' hxβ
  exact fun n => comp_white_of_collapse A.isConformal hγ hshift hδ hshift
    (fun z => ContinuousLinearMap.ext (h₁ z)) (fun y => ContinuousLinearMap.ext (h₂ y))
    (A.net.map toGluingWhite n)

/-- **The slices of a left pass.** There is one map of the lower identity sector that commutes
with the continued upper half and whose slices are those of the pass, behind the moved
quasi-identity. -/
theorem exists_leftPassSlice {H : DefectSector D D'}
    {p : O.VacuumPresentation (Defect.identity A) D'}
    {u t : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    {u' t' : (O.standard D').space ≃ₗᵢ[ℂ] (O.leftUnit D').sector.space}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hU₀ : IsGapUnit c c (O.middle A) U₀)
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w))
    (hx : ∀ w, u w = t ((O.standard D).rep x w))
    (hx' : ∀ w, u' w = t' ((O.standard D').rep x' w))
    (hβ : IsCollapseHom (O.fusion (Defect.identity A) D') hc β)
    (hu' : ∀ z w, u' ((O.standard D').rep (β z) w) =
      (O.leftUnit D').sector.toBimodule.left z (u' w))
    (hu'r : ∀ y w, u' (((O.standard D').right y).unop w) =
      ((O.leftUnit D').sector.toBimodule.right y).unop (u' w))
    (hδ : IsCollapseHom (O.fusion (Defect.identity A) D') hd δ)
    (hshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (ht' : ∀ z w, t' ((O.standard D').rep (δ z) w) =
      (O.leftUnit D').sector.toBimodule.left z (t' w))
    (ht'r : IsLeftTwist O hd ((O.vacuumIso D').symm.trans t'))
    {P} (hP : IsLeftPassIso O H U₀ p u u' P)
    {Ψ : (O.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hΨ : IsTranslatedQuasiLeft U₀ x x' H Ψ) :
    ∃ (Ψ₀ : (O.whiskerLeft (Defect.identity A) (O.vacuum D')).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum D').sector.space)
      (R₀ : (O.vacuum (O.comp (Defect.identity A) D')).sector.space ≃ₗᵢ[ℂ]
        (O.whiskerLeft (Defect.identity A) (O.vacuum D')).sector.space)
      (b : (O.leftUnit D').sector.space →L[ℂ]
        (O.vacuum (O.comp (Defect.identity A) D')).sector.space),
      IsTranslatedQuasiLeft U₀ x' x' (O.vacuum D') Ψ₀ ∧
      IsPairMap p (O.leftFusion (Defect.identity A) (O.vacuum D'))
        (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
        (R₀ : _ →L[ℂ] (O.whiskerLeft (Defect.identity A) (O.vacuum D')).sector.space) ∧
      IsWhiteEndMap (O.leftUnit D').sector (O.vacuum (O.comp (Defect.identity A) D')).sector b ∧
      (∀ v, b (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ v)))) = v) ∧
      ∀ {a : H.sector.space →L[ℂ] (O.vacuum D).sector.space},
        IsWhiteEndMap H.sector (O.vacuum D).sector a →
        ∀ {Va : (O.vertical (O.leftUnit D) H).sector.space →L[ℂ] (O.leftUnit D).sector.space},
        IsSlice (O.verticalFusion (O.leftUnit D) H) (O.vacuumIso D) a Va →
        ∀ {W}, IsSlice (O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
            (O.leftUnit D')) (O.vacuumIso (O.comp (Defect.identity A) D')) b W →
        ∀ v, Va (SectorHom.toCLM P.hom v) = t ((O.vacuumIso D).symm (a (Ψ (W v)))) := by
  obtain ⟨-, -, v, P', hv, ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, hPΥ⟩, hPv⟩ := hP
  obtain ⟨Qv, hQv, hvu⟩ := hv
  obtain ⟨v₁, hv₁, hv₁l, -⟩ := exists_isExpandedTwist hid hid hU₀ p hβ hβ hu'r hu'
  obtain rfl : v = v₁ := IsExpandedTwist.unique ⟨Qv, hQv, hvu⟩ hv₁ hU₀.1
  obtain ⟨hx'u, hx'β⟩ := conversion_of_twists hu' ht' hx'
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_translatedQuasiLeft hU₀.1 hx'u hx'u (O.vacuum D')
  have hΨ₀f := hΨ₀.commutesSecond hid hU₀ hβ hβ hδ hδ hshift hx'β hx'u hx'β
  obtain ⟨R₀, hR₀⟩ := exists_fusionTransfer p (O.leftFusion (Defect.identity A) (O.vacuum D'))
    (a := LinearIsometryEquiv.refl ℂ _) (b := LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    fun _ _ => rfl
  let u₀ := O.vacuumIso (O.comp (Defect.identity A) D')
  let V := (O.vacuum D').sector
  -- the quasi-identity at the vacuum sector
  obtain ⟨Q₀, hQ₀, hΨQ₀⟩ := hΨ₀
  have hRQ : ∀ η, R₀ (Qv η) = Q₀ η := fun η =>
    (congrArg R₀ (hQv.apply hU₀.1 η)).trans ((hR₀ (unitVector U₀ hU₀.1) (unitVector U₀ hU₀.1) η
      fun _ => rfl).trans (hQ₀.apply hU₀.1 η).symm)
  let b' : (O.leftUnit D').sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp (Defect.identity A) D')).sector.space :=
    (t'.symm.trans (O.vacuumIso D')).trans (Ψ₀.symm.trans R₀.symm)
  have hb' : ∀ v, b' (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ v)))) = v := fun v => by
    show R₀.symm (Ψ₀.symm (O.vacuumIso D' (t'.symm (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ v))))))) = v
    rw [t'.symm_apply_apply, (O.vacuumIso D').apply_symm_apply, Ψ₀.symm_apply_apply,
      R₀.symm_apply_apply]
  -- its value on the expanded twist
  obtain ⟨hl', hr'⟩ := O.isBimoduleUnitary_vacuumIso D'
  obtain ⟨hl₀, hr₀⟩ := O.isBimoduleUnitary_vacuumIso (O.comp (Defect.identity A) D')
  obtain ⟨q₁, q₂⟩ := quasiIdentity_intertwines hc hc hid hid hU₀
    (H := V) (C := p) hQv hβ hβ
  obtain ⟨n, hn⟩ := hβ.1.2 x'
  have hbv : ∀ z, b' (v z) =
      u₀ (((O.standard (O.comp (Defect.identity A) D')).right n).unop z) := fun z => by
    obtain ⟨η, hη⟩ : ∃ η, u₀ z = Qv (O.vacuumIso D' η) :=
      ⟨(O.vacuumIso D').symm (Qv.symm (u₀ z)), ((congrArg Qv
        ((O.vacuumIso D').apply_symm_apply (Qv.symm (u₀ z)))).trans (Qv.apply_symm_apply _)).symm⟩
    show R₀.symm (Ψ₀.symm (O.vacuumIso D' (t'.symm (v z)))) = _
    rw [hvu z η hη, hx', t'.symm_apply_apply]
    refine (congrArg (fun w => R₀.symm (Ψ₀.symm w)) (hl' x' η)).trans ?_
    refine Eq.trans ?_ ((hr₀ n z).trans (congrArg _ hη)).symm
    refine Eq.trans ?_ ((congrArg (fun a => Qv ((V.toBimodule.right a).unop (O.vacuumIso D' η)))
      hn.symm).trans (q₂ n _))
    refine R₀.symm_apply_eq.2 ((Ψ₀.symm_apply_eq.2 ?_).trans (hRQ _).symm)
    refine ((hΨQ₀ _).trans (congrArg (V.upper _ isUpper_standard x') ?_)).symm
    exact right_star_right V.toBimodule hx'u _
  have hb'u : ∀ z r, b' ((O.leftUnit D').sector.upper _ isUpper_standard z r) =
      (O.vacuum (O.comp (Defect.identity A) D')).sector.upper _ isUpper_standard z (b' r) := by
    intro z r
    obtain ⟨w, rfl⟩ := v.surjective r
    refine (congrArg b' (hv₁l z w).symm).trans ((hbv _).trans (Eq.trans ?_
      (congrArg _ (hbv w)).symm))
    refine (congrArg u₀ (DFunLike.congr_fun
      ((O.standard (O.comp (Defect.identity A) D')).toBimodule.left_right_comm z n) w).symm).trans
      ?_
    exact hl₀ z _
  refine ⟨Ψ₀, R₀, b', ⟨Q₀, hQ₀, hΨQ₀⟩, ?_, ?_, hb', fun {a} ha {Va} hVa {W} hW w => ?_⟩
  · intro ξ ξ' η e
    refine ((O.leftFusion (Defect.identity A) (O.vacuum D')).iso.symm_apply_eq).2 ?_
    exact hR₀ ξ' ξ η fun v => (DFunLike.congr_fun e v).symm
  · refine comp_toWhiteEnd (O.comp (Defect.identity A) D').isDefect
      (fun z => ContinuousLinearMap.ext (hb'u z)) fun z => ?_
    obtain ⟨k, rfl⟩ := A.net.map_surjective_of_inverse toGluingWhite
      (Interval.Emb.shift 1 (by norm_num [gluingInterval, gluingWhite])
        (by norm_num [gluingInterval, gluingWhite]))
      (Interval.Emb.ext (funext fun t => Subtype.ext
        (show (t : ℝ) + 1 + -1 = (t : ℝ) by ring))) z
    refine ContinuousLinearMap.ext fun r => ?_
    obtain ⟨s, rfl⟩ : ∃ s, t' ((O.vacuumIso D').symm (Ψ₀ (R₀ s))) = r :=
      ⟨b' r, b'.injective (hb' _)⟩
    show b' ((O.leftUnit D').sector.secondBimodule.left k
        (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ s))))) =
      (O.vacuum (O.comp (Defect.identity A) D')).sector.secondBimodule.left k
        (b' (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ s)))))
    rw [hb']
    have e₁ := ht'r.comp_left hshift k (Ψ₀ (R₀ s))
    have e₂ : (O.vacuum D').sector.secondBimodule.left k (Ψ₀ (R₀ s)) =
        Ψ₀ ((O.whiskerLeft (Defect.identity A) (O.vacuum D')).sector.secondBimodule.left k
          (R₀ s)) := (DFunLike.congr_fun (hΨ₀f k) (R₀ s)).symm
    refine ((congrArg b' (e₁.symm.trans
      (congrArg (fun z => t' ((O.vacuumIso D').symm z)) e₂))).trans ?_)
    have e₃ :
        R₀ ((O.vacuum (O.comp (Defect.identity A) D')).sector.secondBimodule.left k s) =
        (O.whiskerLeft (Defect.identity A) (O.vacuum D')).sector.secondBimodule.left k (R₀ s) := by
      have hP₀ : IsPairMap p (O.leftFusion (Defect.identity A) (O.vacuum D'))
          (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
          (R₀ : _ →L[ℂ] (O.whiskerLeft (Defect.identity A) (O.vacuum D')).sector.space) :=
        fun ξ ξ' η e => ((O.leftFusion (Defect.identity A) (O.vacuum D')).iso.symm_apply_eq).2
          (hR₀ ξ' ξ η fun v => (DFunLike.congr_fun e v).symm)
      exact DFunLike.congr_fun (hP₀.commutesSecond A.isConformal
        (O.comp (Defect.identity A) D').isDefect (commutesFirst_id _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) k) s
    exact (congrArg (fun w => b' (t' ((O.vacuumIso D').symm (Ψ₀ w)))) e₃.symm).trans (hb' _)
  · obtain ⟨q, rfl⟩ := Υ₂.surjective w
    obtain ⟨η, rfl⟩ := Q.surjective q
    obtain ⟨Qh, hQh, hΨQ⟩ := hΨ
    obtain rfl := hQh.unique hQ hU₀.1
    rw [hPv, hPΥ]
    refine (congrArg Va (hΥ₁.apply hu η)).trans ((hVa _ η).trans ?_)
    show u ((O.vacuumIso D).symm (a η)) = _
    rw [hx]
    refine congrArg t ((O.vacuumIso D).injective ?_)
    refine ((O.isBimoduleUnitary_vacuumIso D).1 x _).trans ((congrArg
      ((O.vacuum D).sector.toBimodule.left x) ((O.vacuumIso D).apply_symm_apply (a η))).trans
      (Eq.trans ?_ ((O.vacuumIso D).apply_symm_apply _).symm))
    obtain ⟨qH₁, qH₂⟩ := quasiIdentity_intertwines hc hc hid hid hU₀
      (H := H.sector) (C := O.leftFusion (Defect.identity A) H) hQh
      (exists_isCollapseHom A.isConformal D.isDefect (exists_isVacuum D)
        (O.fusion (Defect.identity A) D) hc).choose_spec hβ
    have hWq : W (Υ₂ (Qh η)) =
        ((O.whiskerLeft (Defect.identity A) H).sector.toBimodule.right n).unop (Qh η) := by
      refine DFunLike.congr_fun (StandardForm.ext_boundedRange
        (T := O.standard (O.comp (Defect.identity A) D'))
        (X := (O.whiskerLeft (Defect.identity A) H).sector.toBimodule)
        (A := W ∘L Υ₂.toLinearIsometry.toContinuousLinearMap)
        (B := ((O.whiskerLeft (Defect.identity A) H).sector.toBimodule.right n).unop)
        fun ξ z => ?_) (Qh η)
      show W (Υ₂ (ξ.1 z)) = _
      rw [hΥ₂ ξ z, hW]
      show ξ.1 (u₀.symm (b' (v z))) = _
      rw [hbv, u₀.symm_apply_apply]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 n) z
    rw [hWq]
    refine Eq.trans ?_ (congrArg (fun w => a (Ψ w))
      ((congrArg (fun e => Qh ((H.sector.toBimodule.right e).unop η)) hn.symm).trans (qH₂ n η)))
    exact (DFunLike.congr_fun (IsWhiteEndMap.comp_upper ha x) η).symm.trans (congrArg a
      ((hΨQ _).trans (congrArg (H.sector.upper _ isUpper_standard x)
        (right_star_right H.sector.toBimodule hx'u η))).symm)

end FieldTheoryResults.ConformalNets

end

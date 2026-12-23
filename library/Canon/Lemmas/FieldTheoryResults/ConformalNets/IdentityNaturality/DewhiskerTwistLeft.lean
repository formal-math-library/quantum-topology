/-
Left dewhiskers at twisted vacuum sectors.
-/
import Canon.Lemmas.ConformalNet.MuIndexFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.DewhiskerTwist

/-!
# Left dewhiskers at twisted vacuum sectors

A left whisker of a vertical composite with a twisted vacuum sector is, through the unit of the
twist, the whisker of the other sector, with the twist carried to the vacuum sector of the
composite defect by the fusion with the vacuum sector of the whisker.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_ext`: the slices determine a dewhisker.
* `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_twistTop`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_twistBottom`: the two laws.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E E₂ E₃ : Defect B C}
  {K : DefectSector E E₂} {K' : DefectSector E₂ E₃} {c₀ : O.VacuumPresentation D E₂}

/-- **The slices determine a left dewhisker.** Two vectors correspond under the dewhisker as soon
as every map of the lower sector into the vacuum sector gives them the same slices. -/
theorem dewhiskerLeft_ext (y : (O.whiskerLeft D (O.vertical K K')).sector.space)
    (z : (O.vertical (O.whiskerLeft D K) (O.whiskerLeft D K')).sector.space)
    (h : ∀ {b Wb M P Q}, IsWhiteEndMap K'.sector (O.vacuum E₂).sector b →
      IsSlice (O.verticalFusion K K') (O.vacuumIso E₂) b Wb →
      IsPairMap (O.leftFusion D K') c₀ (ContinuousLinearMap.id ℂ _) b M →
      IsPairMap (O.leftFusion D (O.vertical K K')) (O.leftFusion D K)
        (ContinuousLinearMap.id ℂ _) Wb P →
      IsSlice (O.verticalFusion (O.whiskerLeft D K) (O.whiskerLeft D K'))
        (O.vacuumIso (O.comp D E₂)) M Q → P y = Q z) :
    SectorHom.toCLM (dewhiskerLeft K K' c₀).hom y = z := by
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_whiteEnd K'.sector (O.isVacuum_vacuum E₂)
    B.isConformal E₂.isDefect isUpper_toWhiteEnd_standard
  have hcb : ∀ i, CommutesSecond K'.sector (O.vacuum E₂).sector (T i) := fun i n =>
    comp_white_of_upper isUpper_toWhiteEnd_standard (hTu i) isWhite_gluingWhite
      (by norm_num [toWhiteEnd, BiInterval.standard, gluingWhite])
      (B.net.map toGluingWhite n)
  obtain ⟨Wb, hWb, -⟩ := exists_isSlice_resolution (c := O.verticalFusion K K')
    (O.isBimoduleUnitary_vacuumIso E₂) (T := T) fun i => IsWhiteEndMap.comp_upper (hTu i)
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (O.leftFusion D K') c₀
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ (O.vacuum D).sector.space) (T' := T)
    (fun _ => commutesFirst_id _) hcb
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerLeft D K) (O.whiskerLeft D K'))
    (O.isBimoduleUnitary_vacuumIso (O.comp D E₂)) (T := M) fun p x =>
      (hM p).comp_upper (commutesFirst_id _) (fun _ => rfl)
        (IsWhiteEndMap.comp_rightPart (hTu p.2)) x
  obtain ⟨P, hP, -⟩ := exists_isPairMap_resolution (O.leftFusion D (O.vertical K K'))
    (O.leftFusion D K)
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ (O.vacuum D).sector.space) (T' := Wb)
    (fun _ => commutesFirst_id _)
    fun i n => (hWb i).comp_whiteEnd B.isConformal (O.isBimoduleUnitary_vacuumIso E₂)
      isUpper_toWhiteEnd_standard (hTu i) (B.net.map toGluingWhite n)
  have hid : IsResolution fun _ : Unit => ContinuousLinearMap.id ℂ (O.vacuum D).sector.space :=
    IsResolution.of_hasSum fun v => by simp
  refine (hQres (hMres hid hT)).ext fun p => ?_
  exact (DFunLike.congr_fun
    (dewhiskerLeft_slice (hTu p.2) (hWb p.2) (hM p) (hP p) (hQ p)) y).trans
    (h (hTu p.2) (hWb p.2) (hM p) (hP p) (hQ p))

/-- **A twisted vacuum sector above.** The unit of the twist, whiskered, is the unit of the twist
carried to the composite defect. -/
theorem dewhiskerLeft_twistTop {a : (O.vacuum E₂).sector.space ≃ₗᵢ[ℂ] K.sector.space}
    (har : ∀ n w, a (O.vacuumIso E₂ (((O.standard E₂).right n).unop w)) =
      (K.sector.toBimodule.right n).unop (a (O.vacuumIso E₂ w))) {T}
    (hT : IsFusionTransfer (O.leftFusion D K) c₀
      (LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space) a T)
    {Υ} (hΥ : IsFirstUnit (X := K.sector.toBimodule) (Y := K'.sector.toBimodule)
      ((O.vacuumIso E₂).trans a) (O.verticalFusion K K').product (O.verticalFusion K K').iso Υ)
    {ι : (O.standard (O.comp D E₂)).boundedVectors (O.whiskerLeft D K).sector.toBimodule}
    (hι : ∀ w, ι.1 w = T.symm (O.vacuumIso (O.comp D E₂) w))
    (ζ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule) (η : K'.sector.space) :
    SectorHom.toCLM (dewhiskerLeft K K' c₀).hom ((O.leftFusion D (O.vertical K K')).iso
        ((O.leftFusion D (O.vertical K K')).product.tmul ζ (Υ η))) =
      (O.verticalFusion (O.whiskerLeft D K) (O.whiskerLeft D K')).iso
        ((O.verticalFusion (O.whiskerLeft D K) (O.whiskerLeft D K')).product.tmul ι
          ((O.leftFusion D K').iso ((O.leftFusion D K').product.tmul ζ η))) := by
  refine dewhiskerLeft_ext _ _ fun {t Wb M P Q} _ hWb hM hP hQ => ?_
  refine ((hP.apply ζ ζ (Υ η) rfl).trans ?_).trans (hQ ι _).symm
  rw [hι, hM.apply ζ ζ η rfl, (O.vacuumIso (O.comp D E₂)).apply_symm_apply]
  refine Eq.trans (congrArg (fun v => (O.leftFusion D K).iso
    ((O.leftFusion D K).product.tmul ζ v)) ?_) ((T.eq_symm_apply).2 (hT ζ ζ (t η) fun _ => rfl))
  rw [hΥ.apply har η]
  refine (hWb _ _).trans ?_
  exact congrArg a ((O.vacuumIso E₂).apply_symm_apply _)

/-- **A twisted vacuum sector below.** The unit of the twist, whiskered, is the unit of the twist
carried to the composite defect. -/
theorem dewhiskerLeft_twistBottom {b : (O.vacuum E₂).sector.space ≃ₗᵢ[ℂ] K'.sector.space}
    (hb : ∀ n v, b ((O.vacuum E₂).sector.secondBimodule.left n v) =
      K'.sector.secondBimodule.left n (b v))
    (hbu : ∀ x v, b ((O.vacuum E₂).sector.upper _ isUpper_standard x v) =
      K'.sector.upper _ isUpper_standard x (b v)) {T}
    (hT : IsFusionTransfer (O.leftFusion D K') c₀
      (LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space) b T)
    {Υ} (hΥ : IsSecondUnit (X := K.sector.toBimodule) (Y := K'.sector.toBimodule)
      ((O.vacuumIso E₂).trans b) (O.verticalFusion K K').product (O.verticalFusion K K').iso Υ)
    {Υ'} (hΥ' : IsSecondUnit (X := (O.whiskerLeft D K).sector.toBimodule)
      (Y := (O.whiskerLeft D K').sector.toBimodule)
      ((O.vacuumIso (O.comp D E₂)).trans T.symm)
      (O.verticalFusion (O.whiskerLeft D K) (O.whiskerLeft D K')).product
      (O.verticalFusion (O.whiskerLeft D K) (O.whiskerLeft D K')).iso Υ')
    (ζ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule) (η : K.sector.space) :
    SectorHom.toCLM (dewhiskerLeft K K' c₀).hom ((O.leftFusion D (O.vertical K K')).iso
        ((O.leftFusion D (O.vertical K K')).product.tmul ζ (Υ η))) =
      Υ' ((O.leftFusion D K).iso ((O.leftFusion D K).product.tmul ζ η)) := by
  refine dewhiskerLeft_ext _ _ fun {t Wb M P Q} htb hWb hM hP hQ => ?_
  let W := O.vacuum E₂
  let bc : W.sector.space →L[ℂ] K'.sector.space :=
    b.toContinuousLinearEquiv.toContinuousLinearMap
  have hbc : ∀ z, bc ∘L W.sector.upper _ isUpper_toWhiteEnd_standard z =
      K'.sector.upper _ isUpper_toWhiteEnd_standard z ∘L bc :=
    FieldTheoryResults.ConformalNets.comp_toWhiteEnd E₂.isDefect
      (fun x => ContinuousLinearMap.ext (hbu x)) fun z => by
        obtain ⟨n, rfl⟩ := B.net.map_surjective_of_inverse toGluingWhite
          (Interval.Emb.shift 1 (by norm_num [gluingInterval, gluingWhite])
            (by norm_num [gluingInterval, gluingWhite]))
          (Interval.Emb.ext (funext fun t => Subtype.ext
            (show ((t : ℝ) + 1) + -1 = (t : ℝ) by ring))) z
        exact ContinuousLinearMap.ext (hb n)
  obtain ⟨n₀, hn₀⟩ := exists_lower_of_commute_whiteEnd (O.isVacuum_vacuum E₂) B.isConformal
    E₂.isDefect isUpper_toWhiteEnd_standard (t ∘L bc) fun z =>
      ((ContinuousLinearMap.comp_assoc _ _ _).trans ((congrArg (t ∘L ·) (hbc z)).trans
        ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans ((congrArg (· ∘L bc) (htb z)).trans
          (ContinuousLinearMap.comp_assoc _ _ _)))))
  let f : Emb BiInterval.standard.reverse.rightPart BiInterval.standard.reverse :=
    Emb.incl (by norm_num [BiInterval.standard, BiInterval.reverse, BiInterval.rightPart])
      (le_refl _)
  have hincl : ∀ {E' : Defect B C} (L : DefectSector E' E₂) v,
      L.sector.lower _ isLower_rightPart n₀ v =
        L.sector.lower _ isLower_standard_reverse (E₂.net.map f n₀) v :=
    fun L v => DFunLike.congr_fun (L.sector.lower_incl _ _ _ _ n₀).symm v
  let y₀ := (O.fusion D E₂).right BiInterval.standard.reverse n₀
  -- on the vacuum sector of the composite the transferred map is that action
  have hMT : ∀ z, M (T.symm z) = (O.vacuum (O.comp D E₂)).sector.lower _ isLower_standard_reverse
      ((O.fusion D E₂).right BiInterval.standard.reverse n₀) z := fun z => by
    refine DFunLike.congr_fun (c₀.ext_tmul (P := M ∘L
      T.symm.toContinuousLinearEquiv.toContinuousLinearMap) fun θ x => ?_) z
    refine (congrArg M ((T.symm_apply_eq).2 (hT θ θ x fun _ => rfl).symm)).trans
      ((hM.apply θ θ (b x) rfl).trans (Eq.trans ?_ ((LinearIsometryEquiv.symm_apply_eq _).1
        ((c₀.isHorizontalFusionUnitary.halves.2.2.2 n₀) θ x)).symm))
    exact congrArg (fun v => c₀.iso (c₀.product.tmul θ v)) (DFunLike.congr_fun hn₀ x)
  -- so the slices are the right actions of the same element
  have hV : ∀ v, Wb (Υ v) = K.sector.lower _ isLower_rightPart n₀ v := fun v => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.standard E₂)
      (X := K.sector.toBimodule)
      (A := Wb ∘L Υ.toContinuousLinearEquiv.toContinuousLinearMap) fun Γ w => ?_) v
    refine (congrArg Wb (hΥ Γ w)).trans ((hWb Γ _).trans ?_)
    refine (congrArg (fun a => Γ.1 ((O.vacuumIso E₂).symm a))
      ((DFunLike.congr_fun hn₀ _).trans ((hincl W _).trans
        (lower_vacuumIso E₂ (E₂.net.map f n₀) w)))).trans ?_
    rw [(O.vacuumIso E₂).symm_apply_apply]
    exact (DFunLike.congr_fun (mem_boundedVectors.1 Γ.2 _) w).trans
      ((hincl K _).trans (lower_eq_right K _ _)).symm
  have hW : ∀ v, Q (Υ' v) = (O.whiskerLeft D K).sector.lower _ isLower_standard_reverse
      ((O.fusion D E₂).right BiInterval.standard.reverse n₀) v := fun v => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.standard (O.comp D E₂))
      (X := (O.whiskerLeft D K).sector.toBimodule)
      (A := Q ∘L Υ'.toContinuousLinearEquiv.toContinuousLinearMap) fun Γ w => ?_) v
    refine (congrArg Q (hΥ' Γ w)).trans ((hQ Γ _).trans ?_)
    refine (congrArg (fun a => Γ.1 ((O.vacuumIso (O.comp D E₂)).symm a))
      ((hMT _).trans (lower_vacuumIso _ y₀ w))).trans ?_
    rw [(O.vacuumIso (O.comp D E₂)).symm_apply_apply]
    exact (DFunLike.congr_fun (mem_boundedVectors.1 Γ.2 _) w).trans
      (lower_eq_right _ y₀ _).symm
  refine (hP.apply ζ ζ (Υ η) rfl).trans (Eq.trans ?_ (hW _).symm)
  exact (congrArg (fun v => (O.leftFusion D K).iso ((O.leftFusion D K).product.tmul ζ v))
    (hV η)).trans ((LinearIsometryEquiv.symm_apply_eq _).1
      ((O.leftFusion D K).isHorizontalFusionUnitary.halves.2.2.2 n₀ ζ η)).symm

end Operations

end FieldTheoryResults.ConformalNets

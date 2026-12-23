/-
Dewhiskers at twisted vacuum sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.GluingSurjective
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Relaxed
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.InterchangeSlices

/-!
# Dewhiskers at twisted vacuum sectors

A vertical composite with a twisted vacuum sector above or below is, through the unit of the
twist, the other sector. Whiskered, this is the same for the whiskers, with the twist carried to
the vacuum sector of the composite defect by the fusion with the vacuum sector of the whisker.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_ext`: the slices determine a dewhisker.
* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_twistTop`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_twistBottom`: the two laws.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {O : Operations} {A B C : FiniteNet} {D D₂ D₃ : Defect A B} {H : DefectSector D D₂}
  {H' : DefectSector D₂ D₃} {E : Defect B C} {c₀ : O.VacuumPresentation D₂ E}

/-- **The slices determine a dewhisker.** Two vectors correspond under the dewhisker as soon as
every map of the lower sector into the vacuum sector gives them the same slices. -/
theorem dewhiskerRight_ext (y : (O.whiskerRight (O.vertical H H') E).sector.space)
    (z : (O.vertical (O.whiskerRight H E) (O.whiskerRight H' E)).sector.space)
    (h : ∀ {a Va M P Q}, IsBlackEndMap H'.sector (O.vacuum D₂).sector a →
      IsSlice (O.verticalFusion H H') (O.vacuumIso D₂) a Va →
      IsPairMap (O.rightFusion H' E) c₀ a (ContinuousLinearMap.id ℂ _) M →
      IsPairMap (O.rightFusion (O.vertical H H') E) (O.rightFusion H E) Va
        (ContinuousLinearMap.id ℂ _) P →
      IsSlice (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight H' E))
        (O.vacuumIso (O.comp D₂ E)) M Q → P y = Q z) :
    SectorHom.toCLM (dewhiskerRight H H' c₀).hom y = z := by
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd H'.sector (O.isVacuum_vacuum D₂)
    B.isConformal D₂.isDefect isUpper_toBlackEnd_standard
  have hca : ∀ i, CommutesFirst H'.sector (O.vacuum D₂).sector (T i) := fun i y =>
    comp_black_of_upper isUpper_toBlackEnd_standard (hTu i) isBlack_gluingBlack le_rfl
      (B.net.map toGluingBlack y)
  obtain ⟨Va, hVa, -⟩ := exists_isSlice_resolution (c := O.verticalFusion H H')
    (O.isBimoduleUnitary_vacuumIso D₂) (T := T) fun i => IsBlackEndMap.comp_upper (hTu i)
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (O.rightFusion H' E) c₀ (T := T)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ (O.vacuum E).sector.space) hca
    fun _ _ => rfl
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerRight H E) (O.whiskerRight H' E))
    (O.isBimoduleUnitary_vacuumIso (O.comp D₂ E)) (T := M) fun p x =>
      (hM p).comp_upper (hca p.1) (IsBlackEndMap.comp_leftPart (hTu p.1)) (fun _ => rfl) x
  obtain ⟨P, hP, -⟩ := exists_isPairMap_resolution (O.rightFusion (O.vertical H H') E)
    (O.rightFusion H E) (T := Va)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ (O.vacuum E).sector.space)
    (fun i y => (hVa i).comp_blackEnd B.isConformal (O.isBimoduleUnitary_vacuumIso D₂)
      isUpper_toBlackEnd_standard (hTu i) (B.net.map toGluingBlack y)) fun _ _ => rfl
  have hid : IsResolution fun _ : Unit => ContinuousLinearMap.id ℂ (O.vacuum E).sector.space :=
    IsResolution.of_hasSum fun v => by simp
  refine (hQres (hMres hT hid)).ext fun p => ?_
  exact (DFunLike.congr_fun (dewhiskerRight_slice (hTu p.1) (hVa p.1) (hM p) (hP p) (hQ p)) y).trans
    (h (hTu p.1) (hVa p.1) (hM p) (hP p) (hQ p))

/-- **A twisted vacuum sector above.** The unit of the twist, whiskered, is the unit of the twist
carried to the composite defect. -/
theorem dewhiskerRight_twistTop {a : (O.vacuum D₂).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (ha : ∀ n v, a (((O.vacuum D₂).sector.firstBimodule.right n).unop v) =
      (H.sector.firstBimodule.right n).unop (a v))
    (har : ∀ n w, a (O.vacuumIso D₂ (((O.standard D₂).right n).unop w)) =
      (H.sector.toBimodule.right n).unop (a (O.vacuumIso D₂ w))) {T}
    (hT : IsFusionTransfer (O.rightFusion H E) c₀ a
      (LinearIsometryEquiv.refl ℂ (O.vacuum E).sector.space) T)
    {Υ} (hΥ : IsFirstUnit (X := H.sector.toBimodule) (Y := H'.sector.toBimodule)
      ((O.vacuumIso D₂).trans a) (O.verticalFusion H H').product (O.verticalFusion H H').iso Υ)
    {ι : (O.standard (O.comp D₂ E)).boundedVectors (O.whiskerRight H E).sector.toBimodule}
    (hι : ∀ w, ι.1 w = T.symm (O.vacuumIso (O.comp D₂ E) w))
    (ξ : (O.middle B).boundedVectors H'.sector.firstBimodule)
    (ζ : (O.middle B).boundedVectors (O.vertical H H').sector.firstBimodule)
    (hζ : ∀ v, ζ.1 v = Υ (ξ.1 v)) (x : (O.vacuum E).sector.space) :
    SectorHom.toCLM (dewhiskerRight H H' c₀).hom ((O.rightFusion (O.vertical H H') E).iso
        ((O.rightFusion (O.vertical H H') E).product.tmul ζ x)) =
      (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight H' E)).iso
        ((O.verticalFusion (O.whiskerRight H E) (O.whiskerRight H' E)).product.tmul ι
          ((O.rightFusion H' E).iso ((O.rightFusion H' E).product.tmul ξ x))) := by
  refine dewhiskerRight_ext _ _ fun {t Va M P Q} htb hVa hM hP hQ => ?_
  have ht : CommutesFirst H'.sector (O.vacuum D₂).sector t := fun y =>
    comp_black_of_upper isUpper_toBlackEnd_standard htb isBlack_gluingBlack le_rfl
      (B.net.map toGluingBlack y)
  let ξt := (O.middle B).boundedVectorsComp (X := H'.sector.firstBimodule)
    (X' := (O.vacuum D₂).sector.firstBimodule) t ht ξ
  obtain ⟨ξa, hξa⟩ := exists_boundedVector_transfer ha ξt
  refine ((hP.apply ζ ξa x (ContinuousLinearMap.ext fun v => ?_)).trans ?_).trans
    (hQ ι _).symm
  · refine (hξa v).trans ?_
    show _ = Va (ζ.1 v)
    rw [hζ v, hΥ.apply har (ξ.1 v)]
    refine Eq.trans ?_ (hVa _ _).symm
    exact congrArg a ((O.vacuumIso D₂).apply_symm_apply _).symm
  · rw [hι, hM.apply ξ ξt x rfl, (O.vacuumIso (O.comp D₂ E)).apply_symm_apply]
    exact (T.eq_symm_apply).2 (hT ξt ξa x hξa)

/-- The action of the lower half is a right action of the flipped element. -/
theorem lower_eq_right {D' D : Defect A B} (K : DefectSector D' D)
    (y : (D.net.alg BiInterval.standard.reverse).Elements) (v : K.sector.space) :
    K.sector.lower _ isLower_standard_reverse y v =
      (K.sector.toBimodule.right (D.net.map (BicolouredNet.flipBack BiInterval.standard) y)).unop
        v := by
  show _ = K.sector.lower _ isLower_standard_reverse (D.net.map BiInterval.standard.flip
    (D.net.map (BicolouredNet.flipBack BiInterval.standard) y)) v
  rw [map_flip_flipBack]

/-- The lower action on a vacuum sector, read through the standard form, is the right action of the
flipped element. -/
theorem lower_vacuumIso (D : Defect A B) (y : (D.net.alg BiInterval.standard.reverse).Elements)
    (w : (O.standard D).space) :
    (O.vacuum D).sector.lower _ isLower_standard_reverse y (O.vacuumIso D w) =
      O.vacuumIso D (((O.standard D).right
        (D.net.map (BicolouredNet.flipBack BiInterval.standard) y)).unop w) :=
  (lower_eq_right (O.vacuum D) y _).trans ((O.isBimoduleUnitary_vacuumIso D).2 _ w).symm

/-- **A twisted vacuum sector below.** The unit of the twist, whiskered, is the unit of the twist
carried to the composite defect. -/
theorem dewhiskerRight_twistBottom {b : (O.vacuum D₂).sector.space ≃ₗᵢ[ℂ] H'.sector.space}
    (hb : ∀ n v, b (((O.vacuum D₂).sector.firstBimodule.right n).unop v) =
      (H'.sector.firstBimodule.right n).unop (b v))
    (hbu : ∀ x v, b ((O.vacuum D₂).sector.upper _ isUpper_standard x v) =
      H'.sector.upper _ isUpper_standard x (b v)) {T}
    (hT : IsFusionTransfer (O.rightFusion H' E) c₀ b
      (LinearIsometryEquiv.refl ℂ (O.vacuum E).sector.space) T)
    {Υ} (hΥ : IsSecondUnit (X := H.sector.toBimodule) (Y := H'.sector.toBimodule)
      ((O.vacuumIso D₂).trans b) (O.verticalFusion H H').product (O.verticalFusion H H').iso Υ)
    {Υ'} (hΥ' : IsSecondUnit (X := (O.whiskerRight H E).sector.toBimodule)
      (Y := (O.whiskerRight H' E).sector.toBimodule)
      ((O.vacuumIso (O.comp D₂ E)).trans T.symm)
      (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight H' E)).product
      (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight H' E)).iso Υ')
    (ξ : (O.middle B).boundedVectors H.sector.firstBimodule)
    (ζ : (O.middle B).boundedVectors (O.vertical H H').sector.firstBimodule)
    (hζ : ∀ v, ζ.1 v = Υ (ξ.1 v)) (x : (O.vacuum E).sector.space) :
    SectorHom.toCLM (dewhiskerRight H H' c₀).hom ((O.rightFusion (O.vertical H H') E).iso
        ((O.rightFusion (O.vertical H H') E).product.tmul ζ x)) =
      Υ' ((O.rightFusion H E).iso ((O.rightFusion H E).product.tmul ξ x)) := by
  refine dewhiskerRight_ext _ _ fun {t Va M P Q} htb hVa hM hP hQ => ?_
  let W := O.vacuum D₂
  let bc : W.sector.space →L[ℂ] H'.sector.space :=
    b.toContinuousLinearEquiv.toContinuousLinearMap
  have hbc : ∀ z, bc ∘L W.sector.upper _ isUpper_toBlackEnd_standard z =
      H'.sector.upper _ isUpper_toBlackEnd_standard z ∘L bc :=
    FieldTheoryResults.ConformalNets.comp_toBlackEnd D₂.isDefect
      (fun x => ContinuousLinearMap.ext (hbu x)) fun z => by
        obtain ⟨n, rfl⟩ := ConformalNet.Net.map_toGluingBlack_surjective B.net z
        exact ContinuousLinearMap.ext (hb n)
  obtain ⟨n₀, hn₀⟩ := exists_lower_of_commute_blackEnd (O.isVacuum_vacuum D₂) B.isConformal
    D₂.isDefect isUpper_toBlackEnd_standard (t ∘L bc) fun z =>
      ((ContinuousLinearMap.comp_assoc _ _ _).trans ((congrArg (t ∘L ·) (hbc z)).trans
        ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans ((congrArg (· ∘L bc) (htb z)).trans
          (ContinuousLinearMap.comp_assoc _ _ _)))))
  have htt : CommutesFirst H'.sector W.sector t := fun y =>
    comp_black_of_upper isUpper_toBlackEnd_standard htb isBlack_gluingBlack le_rfl
      (B.net.map toGluingBlack y)
  let f : Emb BiInterval.standard.reverse.leftPart BiInterval.standard.reverse :=
    Emb.incl (le_refl _)
      (by norm_num [BiInterval.standard, BiInterval.reverse, BiInterval.leftPart])
  have hincl : ∀ {D' : Defect A B} (K : DefectSector D' D₂) v,
      K.sector.lower _ isLower_leftPart n₀ v =
        K.sector.lower _ isLower_standard_reverse (D₂.net.map f n₀) v :=
    fun K v => DFunLike.congr_fun (K.sector.lower_incl _ _ _ _ n₀).symm v
  let y₀ := (O.fusion D₂ E).left BiInterval.standard.reverse n₀
  -- on the vacuum sector of the composite the transferred map is that action
  have hMT : ∀ z, M (T.symm z) = (O.vacuum (O.comp D₂ E)).sector.lower _ isLower_standard_reverse
      ((O.fusion D₂ E).left BiInterval.standard.reverse n₀) z := fun z => by
    refine DFunLike.congr_fun (c₀.ext_tmul (P := M ∘L
      T.symm.toContinuousLinearEquiv.toContinuousLinearMap) fun η x => ?_) z
    obtain ⟨ζ', hζ'⟩ := exists_boundedVector_transfer hb η
    let η' := (O.middle B).boundedVectorsComp (X := H'.sector.firstBimodule)
      (X' := W.sector.firstBimodule) t htt ζ'
    refine ((congrArg M ((T.symm_apply_eq).2 (hT η ζ' x hζ').symm)).trans
      (hM.apply ζ' η' x rfl)).trans ((LinearIsometryEquiv.symm_apply_eq _).1
        ((c₀.isHorizontalFusionUnitary.halves.2.2.1 n₀) η η' x (ContinuousLinearMap.ext fun v =>
          (congrArg t (hζ' v)).trans (DFunLike.congr_fun hn₀ (η.1 v))))).symm
  -- so the slices are the right actions of the same element
  have hV : ∀ v, Va (Υ v) = H.sector.lower _ isLower_leftPart n₀ v := fun v => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.standard D₂)
      (X := H.sector.toBimodule)
      (A := Va ∘L Υ.toContinuousLinearEquiv.toContinuousLinearMap) fun Γ w => ?_) v
    refine (congrArg Va (hΥ Γ w)).trans ((hVa Γ _).trans ?_)
    refine (congrArg (fun a => Γ.1 ((O.vacuumIso D₂).symm a))
      ((DFunLike.congr_fun hn₀ _).trans ((hincl W _).trans
        (lower_vacuumIso D₂ (D₂.net.map f n₀) w)))).trans ?_
    rw [(O.vacuumIso D₂).symm_apply_apply]
    exact (DFunLike.congr_fun (mem_boundedVectors.1 Γ.2 _) w).trans
      ((hincl H _).trans (lower_eq_right H _ _)).symm
  have hW : ∀ v, Q (Υ' v) = (O.whiskerRight H E).sector.lower _ isLower_standard_reverse
      ((O.fusion D₂ E).left BiInterval.standard.reverse n₀) v := fun v => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.standard (O.comp D₂ E))
      (X := (O.whiskerRight H E).sector.toBimodule)
      (A := Q ∘L Υ'.toContinuousLinearEquiv.toContinuousLinearMap) fun Γ w => ?_) v
    refine (congrArg Q (hΥ' Γ w)).trans ((hQ Γ _).trans ?_)
    refine (congrArg (fun a => Γ.1 ((O.vacuumIso (O.comp D₂ E)).symm a))
      ((hMT _).trans (lower_vacuumIso _ y₀ w))).trans ?_
    rw [(O.vacuumIso (O.comp D₂ E)).symm_apply_apply]
    exact (DFunLike.congr_fun (mem_boundedVectors.1 Γ.2 _) w).trans
      (lower_eq_right _ y₀ _).symm
  let ξn := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
    (X' := H.sector.firstBimodule) (H.sector.lower _ isLower_leftPart n₀)
    (lower_leftPart_comp_right H.sector n₀) ξ
  refine (hP.apply ζ ξn x (ContinuousLinearMap.ext fun v => ?_)).trans (Eq.trans ?_ (hW _).symm)
  · exact ((congrArg Va (hζ v)).trans (hV _)).symm
  · exact ((LinearIsometryEquiv.symm_apply_eq _).1
      ((O.rightFusion H E).isHorizontalFusionUnitary.halves.2.2.1 n₀ ξ ξn x rfl)).symm

end Operations

end FieldTheoryResults.ConformalNets

/-
The left identity pass at a vertical composite.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerCoherence
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# The left identity pass at a vertical composite

The quasi-identity of a vertical composite, followed by the isomorphism of the whiskered composite
with the composite of the whiskers, is the vertical fusion of the two quasi-identities. So the
left pass at a vertical composite is the composite of the two passes.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_quasi`: the quasi-identity of a composite.
* `FieldTheoryResults.ConformalNets.IsLeftPassIso.vertical`: the pass at a composite.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A B : FiniteNet} {D E F : Defect A B}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}

/-- The identity alone is a resolution. -/
theorem isResolution_unit (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] : IsResolution fun _ : Unit => ContinuousLinearMap.id ℂ X :=
  IsResolution.of_hasSum fun v => by
    simp

/-- **The quasi-identity of a vertical composite**, followed by the isomorphism with the composite
of the whiskers, is the fusion of the two quasi-identities. -/
theorem Operations.dewhiskerLeft_quasi {H : DefectSector D E} {K : DefectSector E F}
    (p : O.VacuumPresentation (Defect.identity A) E)
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    {QH QK QHK Qp} (hQH : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := H.sector.secondBimodule) U₀ (O.leftFusion (Defect.identity A) H).product
      (O.leftFusion (Defect.identity A) H).iso QH)
    (hQK : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := K.sector.secondBimodule) U₀ (O.leftFusion (Defect.identity A) K).product
      (O.leftFusion (Defect.identity A) K).iso QK)
    (hQHK : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vertical H K).sector.secondBimodule) U₀
      (O.leftFusion (Defect.identity A) (O.vertical H K)).product
      (O.leftFusion (Defect.identity A) (O.vertical H K)).iso QHK)
    (hQp : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum E).sector.secondBimodule) U₀ p.product p.iso Qp)
    {z : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard (O.comp (Defect.identity A) E)).space}
    (hz : ∀ w, O.vacuumIso (O.comp (Defect.identity A) E) (z w) = Qp (O.vacuumIso E w))
    (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
    (Ξ : (O.standard (O.comp (Defect.identity A) E)).boundedVectors
      (O.whiskerLeft (Defect.identity A) H).sector.toBimodule)
    (hΞ : ∀ w, Ξ.1 (z w) = QH (ξ.1 w)) (η : K.sector.space) :
    SectorHom.toCLM (Operations.dewhiskerLeft H K p).hom
        (QHK ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η))) =
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
        (O.whiskerLeft (Defect.identity A) K)).iso
        ((O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
          (O.whiskerLeft (Defect.identity A) K)).product.tmul Ξ (QK η)) := by
  obtain ⟨-, -, U, hU, hv⟩ := (Operations.exists_isInterchangeIso
    (O.leftFusion (Defect.identity A) H) (O.leftFusion (Defect.identity A) K)
    (Operations.exists_dewhiskerLeftFusion (Defect.identity A) H K).choose p).choose_spec
  obtain ⟨-, hY⟩ := (Operations.exists_dewhiskerLeftFusion (Defect.identity A) H K).choose_spec
  have ht := (O.exists_isTopUnit (O.vacuum (Defect.identity A))).choose_spec
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_whiteEnd K.sector (O.isVacuum_vacuum E)
    A.isConformal E.isDefect isUpper_toWhiteEnd_standard
  obtain ⟨q, hq, hres⟩ := exists_test_resolution
    (cV := O.verticalFusion (O.vacuum (Defect.identity A)) (O.vacuum (Defect.identity A)))
    (cW := O.verticalFusion H K) (cL := O.leftFusion (Defect.identity A) H)
    (cL' := O.leftFusion (Defect.identity A) K)
    (cX := O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
      (O.whiskerLeft (Defect.identity A) K))
    (cY := (Operations.exists_dewhiskerLeftFusion (Defect.identity A) H K).choose) (c₀ := p)
    A.isConformal (O.isBimoduleUnitary_vacuumIso _) (O.isBimoduleUnitary_vacuumIso E)
    (O.isBimoduleUnitary_vacuumIso _)
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := T)
    (fun _ => isBlackEndMap_id _) hTu
  refine (hres (isResolution_unit _) hT).2.ext fun j => ?_
  refine ((congrArg (q j).Q (hv _)).trans (hU (q j) _)).trans ?_
  obtain ⟨ha, hb⟩ := hq j
  -- the slice by the identity is the unitor
  have hVa : (q j).Va = SectorHom.toCLM
      (O.exists_isTopUnit (O.vacuum (Defect.identity A))).choose.hom := by
    refine (q j).isSlice_first.unique fun ξ' η' => ?_
    rw [ha]
    obtain ⟨w, rfl⟩ := (O.vacuumIso (Defect.identity A)).surjective η'
    exact (ht.isBottomUnit_vacuum.2.2.map_tmul ξ' w).trans
      (congrArg ξ'.1 ((O.vacuumIso (Defect.identity A)).symm_apply_apply w).symm)
  let e₀ := unitVector (X := (O.vacuum (Defect.identity A)).sector.firstBimodule) U₀ hU₀
  obtain ⟨W, hY⟩ := hY
  rw [show SectorHom.src (SectorHom.id (⟨A, B, D, F, O.vertical H K⟩ : SectorObj)) =
    NetIso.id A.net from rfl] at hY
  obtain rfl := hY.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  obtain ⟨ξ', hξ'⟩ := hY.exists_boundedVector e₀
  -- the test, on both sides
  have hP : (q j).P (QHK ((O.verticalFusion H K).iso
      ((O.verticalFusion H K).product.tmul ξ η))) =
      QH (ξ.1 ((O.vacuumIso E).symm (T j.2 η))) := by
    refine (congrArg (q j).P ((hQHK.apply hU₀ _).trans
      ((LinearIsometryEquiv.symm_apply_eq _).1 (hY.map_tmul e₀ ξ' _ hξ')))).trans
      (((q j).isPairMap_slices.apply ξ' e₀ _ (ContinuousLinearMap.ext fun v =>
        ?_)).trans ((hQH.apply hU₀ _).symm.trans (congrArg QH ?_)))
    · show e₀.1 v = (q j).Va (ξ'.1 v)
      rw [hVa]
      exact ((congrArg (SectorHom.toCLM
        (O.exists_isTopUnit (O.vacuum (Defect.identity A))).choose.hom) (hξ' v)).trans
        (DFunLike.congr_fun
        (congrArg SectorHom.toCLM
          (O.exists_isTopUnit (O.vacuum (Defect.identity A))).choose.inv_hom_id) _)).symm
    · exact ((q j).isSlice_second ξ η).trans (by rw [hb])
  refine hP.trans (Eq.trans ?_ ((q j).isSlice Ξ (QK η)).symm)
  have hM : (q j).M (QK η) = Qp (T j.2 η) :=
    (congrArg (q j).M (hQK.apply hU₀ η)).trans
      (((q j).isPairMap.apply e₀ e₀ η (by rw [ha]; rfl)).trans
        ((congrArg (fun g => p.iso (p.product.tmul e₀ g))
          (congrArg
          (fun f : K.sector.space →L[ℂ] (O.vacuum E).sector.space => f η) hb)).trans
          (hQp.apply hU₀ _).symm))
  rw [hM, ← (O.vacuumIso E).apply_symm_apply (T j.2 η), ← hz,
    (O.vacuumIso (O.comp (Defect.identity A) E)).symm_apply_apply, hΞ,
    (O.vacuumIso E).apply_symm_apply]

/-- **The pass at a vertical composite.** The left pass at a vertical composite is the composite
of the passes at the two sectors, through the isomorphism of the whiskers and the associators. -/
theorem IsLeftPassIso.vertical {c d : ℝ → ℝ} {hc : IsGapCollapse c} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc ut) {H : DefectSector D E} {K : DefectSector E F}
    {pE : O.VacuumPresentation (Defect.identity A) E}
    {pF : O.VacuumPresentation (Defect.identity A) F} {eH eK e}
    (hH : IsLeftPassIso O H U₀ pE (ut D) (ut E) eH)
    (hK : IsLeftPassIso O K U₀ pF (ut E) (ut F) eK)
    (h : IsLeftPassIso O (O.vertical H K) U₀ pF (ut D) (ut F) e) {a₁ a₂ a₃}
    (ha₁ : O.IsAssociatorIso (O.whiskerLeft (Defect.identity A) H)
      (O.whiskerLeft (Defect.identity A) K) (O.leftUnit F) a₁)
    (ha₂ : O.IsAssociatorIso (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E) K a₂)
    (ha₃ : O.IsAssociatorIso (O.leftUnit D) H K a₃)
    {k₁ : (⟨A, B, O.comp (Defect.identity A) D, F, O.vertical
        (O.whiskerLeft (Defect.identity A) (O.vertical H K)) (O.leftUnit F)⟩ : SectorObj) ⟶
      ⟨A, B, O.comp (Defect.identity A) D, F, O.vertical (O.vertical
        (O.whiskerLeft (Defect.identity A) H) (O.whiskerLeft (Defect.identity A) K))
          (O.leftUnit F)⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ =
      𝟙 (⟨A, B, O.comp (Defect.identity A) D⟩ : DefectObj))
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₁ : O.IsVerticalValue (Operations.dewhiskerLeft H K pE).hom
      (SectorHom.id ⟨A, B, O.comp (Defect.identity A) F, F, O.leftUnit F⟩) (SectorHom.toCLM k₁))
    {k₂ : (⟨A, B, O.comp (Defect.identity A) D, F, O.vertical
        (O.whiskerLeft (Defect.identity A) H)
        (O.vertical (O.whiskerLeft (Defect.identity A) K) (O.leftUnit F))⟩ : SectorObj) ⟶
      ⟨A, B, O.comp (Defect.identity A) D, F, O.vertical
        (O.whiskerLeft (Defect.identity A) H) (O.vertical (O.leftUnit E) K)⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ =
      𝟙 (⟨A, B, O.comp (Defect.identity A) D⟩ : DefectObj))
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₂ : O.IsVerticalValue (SectorHom.id ⟨A, B, O.comp (Defect.identity A) D,
      O.comp (Defect.identity A) E, O.whiskerLeft (Defect.identity A) H⟩) eK.hom
      (SectorHom.toCLM k₂))
    {k₃ : (⟨A, B, O.comp (Defect.identity A) D, F, O.vertical (O.vertical
        (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)) K⟩ : SectorObj) ⟶
      ⟨A, B, O.comp (Defect.identity A) D, F, O.vertical (O.vertical (O.leftUnit D) H) K⟩}
    (hk₃u : SectorObj.upperFunctor.map k₃ =
      𝟙 (⟨A, B, O.comp (Defect.identity A) D⟩ : DefectObj))
    (hk₃l : SectorObj.lowerFunctor.map k₃ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₃ : O.IsVerticalValue eH.hom (SectorHom.id ⟨A, B, E, F, K⟩) (SectorHom.toCLM k₃)) :
    k₁ ≫ a₁.hom ≫ k₂ ≫ a₂.inv ≫ k₃ ≫ a₃.hom = e.hom := by
  obtain ⟨hH₁, hH₂, vE, PH, hvE, hPH, heH⟩ := hH
  obtain ⟨hK₁, hK₂, vF, PK, hvF, hPK, heK⟩ := hK
  obtain ⟨he₁, he₂, v, P, hv, hP, he⟩ := h
  obtain rfl := hv.unique hvF hU₀.1
  obtain ⟨αD, hαD, -, hD₁⟩ := hu D
  obtain ⟨αE, hαE, hE, hE₁⟩ := hu E
  obtain ⟨β, hβ⟩ := exists_isCollapseHom A.isConformal E.isDefect (exists_isVacuum E)
    (O.fusion (Defect.identity A) E) hd
  obtain ⟨vE', hvE', -, hvr⟩ := exists_isExpandedTwist hid hid' hU₀ pE hαE hβ hE₁ hE
  obtain rfl := hvE.unique hvE' hU₀.1
  have hd' := Operations.dewhiskerLeft_boundary (D := Defect.identity A) H K pE
  refine Operations.sectorHom_eq ?_ ?_ fun x => ?_
  · simp only [Functor.map_comp, hk₁u, hk₂u, hk₃u, ha₁.1, ha₃.1, he₁,
      (map_inv_boundary a₂ ha₂.1 ha₂.2.1).1]
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
      ((Category.id_comp _).trans (Category.id_comp _)))))
  · simp only [Functor.map_comp, hk₁l, hk₂l, hk₃l, ha₁.2.1, ha₃.2.1, he₂,
      (map_inv_boundary a₂ ha₂.1 ha₂.2.1).2]
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
      ((Category.id_comp _).trans (Category.id_comp _)))))
  obtain ⟨QH, Υ₁H, Υ₂H, hQH, hΥ₁H, hΥ₂H, hPH⟩ := hPH
  obtain ⟨QK, Υ₁K, Υ₂K, hQK, hΥ₁K, hΥ₂K, hPK⟩ := hPK
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, hP⟩ := hP
  obtain ⟨Qp, hQp, hvEp⟩ := hvE
  let z : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard (O.comp (Defect.identity A) E)).space :=
    (ut E).trans vE.symm
  have hz : ∀ w, O.vacuumIso (O.comp (Defect.identity A) E) (z w) =
      Qp (O.vacuumIso E w) := fun w => by
    let z₀ := (O.vacuumIso (O.comp (Defect.identity A) E)).symm (Qp (O.vacuumIso E w))
    have hz₀ : vE z₀ = ut E w := hvEp _ w (LinearIsometryEquiv.apply_symm_apply _ _)
    exact (congrArg (O.vacuumIso (O.comp (Defect.identity A) E))
      ((congrArg vE.symm hz₀).symm.trans (vE.symm_apply_apply z₀))).trans
      (LinearIsometryEquiv.apply_symm_apply _ _)
  obtain ⟨q, rfl⟩ := Υ₂.surjective x
  obtain ⟨y, rfl⟩ := Q.surjective q
  let L : (O.vertical (O.whiskerLeft (Defect.identity A) (O.vertical H K))
        (O.leftUnit F)).sector.space →L[ℂ]
      (O.vertical (O.leftUnit D) (O.vertical H K)).sector.space :=
    SectorHom.toCLM (k₁ ≫ a₁.hom ≫ k₂ ≫ a₂.inv ≫ k₃ ≫ a₃.hom)
  let R₁ : (O.vertical H K).sector.space →L[ℂ]
      (O.vertical (O.leftUnit D) (O.vertical H K)).sector.space :=
    Υ₁.toContinuousLinearEquiv.toContinuousLinearMap
  let R₂ : (O.vertical H K).sector.space →L[ℂ] (O.vertical
      (O.whiskerLeft (Defect.identity A) (O.vertical H K)) (O.leftUnit F)).sector.space :=
    (Q.trans Υ₂).toContinuousLinearEquiv.toContinuousLinearMap
  suffices hL : L ∘L R₂ = R₁ from
    (DFunLike.congr_fun hL y).trans ((hP y).symm.trans (he _).symm)
  refine (O.verticalFusion H K).ext_tmul fun ξ η => ?_
  -- the quasi-identity carries `ξ` to a bounded vector
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : (O.standard (O.comp (Defect.identity A) E)).boundedVectors
      (O.whiskerLeft (Defect.identity A) H).sector.toBimodule,
      ∀ w, Ξ.1 (z w) = QH (ξ.1 w) := by
    refine ⟨⟨QH.toContinuousLinearEquiv.toContinuousLinearMap ∘L ξ.1 ∘L
      z.symm.toContinuousLinearEquiv.toContinuousLinearMap, mem_boundedVectors.2 fun n =>
      ContinuousLinearMap.ext fun w => ?_⟩, fun w => congrArg (fun a => QH (ξ.1 a))
        (z.symm_apply_apply w)⟩
    have hzn : z.symm (((O.standard (O.comp (Defect.identity A) E)).right n).unop w) =
        ((O.standard E).right (β n)).unop (z.symm w) := (ut E).injective
      (((ut E).apply_symm_apply _).trans ((hvr n w).trans
        ((congrArg (fun a => ((O.leftUnit E).sector.toBimodule.right (β n)).unop a)
          ((ut E).apply_symm_apply (vE w)).symm).trans (hE₁ _ _).symm)))
    show QH (ξ.1 (z.symm _)) = _
    refine (congrArg (fun a => QH (ξ.1 a)) hzn).trans ?_
    exact (congrArg QH (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 (β n)) (z.symm w))).trans
      ((quasiIdentity_intertwines hc hd hid hid' hU₀ (H := H.sector)
        (C := O.leftFusion (Defect.identity A) H) hQH hαD hβ).2 n _)
  let w₀ : (O.whiskerLeft (Defect.identity A) K).sector.space →L[ℂ]
      (O.vertical H K).sector.space :=
    (O.verticalFusion H K).iso.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (O.verticalFusion H K).product.creation ξ ∘L
        QK.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hw₀ : w₀ (QK η) = (O.verticalFusion H K).iso
      ((O.verticalFusion H K).product.tmul ξ η) :=
    congrArg (fun a => (O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ a))
      (QK.symm_apply_apply η)
  suffices hw : (L ∘L R₂) ∘L w₀ = R₁ ∘L w₀ from
    ((congrArg (L ∘L R₂) hw₀).symm.trans (DFunLike.congr_fun hw (QK η))).trans
      (congrArg R₁ hw₀)
  refine StandardForm.ext_boundedRange (T := O.standard (O.comp (Defect.identity A) F))
    (X := (O.whiskerLeft (Defect.identity A) K).sector.toBimodule) fun Θ w => ?_
  obtain ⟨η, hη⟩ : ∃ η, QK η = Θ.1 w := QK.surjective _
  show L (Υ₂ (Q ((O.verticalFusion H K).iso
      ((O.verticalFusion H K).product.tmul ξ (QK.symm (Θ.1 w)))))) =
    Υ₁ ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ (QK.symm (Θ.1 w))))
  rw [show QK.symm (Θ.1 w) = η from (congrArg QK.symm hη).symm.trans (QK.symm_apply_apply η)]
  let Γ' := O.verticalVector _ _ Ξ Θ
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : (O.standard (O.comp (Defect.identity A) F)).boundedVectors
      (O.whiskerLeft (Defect.identity A) (O.vertical H K)).sector.toBimodule,
      ∀ a, Γ.1 a = SectorHom.toCLM (Operations.dewhiskerLeft H K pE).inv (Γ'.1 a) :=
    ⟨(O.standard (O.comp (Defect.identity A) F)).boundedVectorsComp _
      (fun n => (SectorHom.comm_right (Operations.dewhiskerLeft H K pE).inv n).trans
        (congrArg (fun g : DefectHom _ _ =>
          ((O.whiskerLeft (Defect.identity A) (O.vertical H K)).sector.toBimodule.right
            (g.iso.hom standard n)).unop ∘L _) (map_inv_boundary _ hd'.1 hd'.2).2)) Γ',
      fun _ => rfl⟩
  have hΓ' : ∀ a, Γ'.1 a = SectorHom.toCLM (Operations.dewhiskerLeft H K pE).hom (Γ.1 a) :=
    fun a => ((congrArg (SectorHom.toCLM (Operations.dewhiskerLeft H K pE).hom) (hΓ a)).trans
      (DFunLike.congr_fun
        (congrArg SectorHom.toCLM (Operations.dewhiskerLeft H K pE).inv_hom_id) _)).symm
  have hq : Q ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η)) =
      Γ.1 w := by
    refine ((hΓ w).trans ?_).symm
    rw [Operations.verticalVector_apply, ← hη,
      ← Operations.dewhiskerLeft_quasi pE hU₀.1 hQH hQK hQ hQp hz ξ Ξ hΞ η]
    exact DFunLike.congr_fun
      (congrArg SectorHom.toCLM (Operations.dewhiskerLeft H K pE).hom_inv_id) _
  rw [hq, hΥ₂ Γ w]
  show SectorHom.toCLM a₃.hom (SectorHom.toCLM k₃ (SectorHom.toCLM a₂.inv (SectorHom.toCLM k₂
    (SectorHom.toCLM a₁.hom (SectorHom.toCLM k₁ _))))) = _
  let uE := unitVector (X := (O.leftUnit E).sector.toBimodule) (ut E) hE₁
  let uD := unitVector (X := (O.leftUnit D).sector.toBimodule) (ut D) hD₁
  let θ := O.verticalVector _ _ Ξ uE
  let θ' := O.verticalVector _ _ uD ξ
  have h₁ := (congrArg (SectorHom.toCLM a₁.hom) (Operations.IsVerticalValue.apply rfl hk₁ Γ Γ'
    (v w) hΓ')).trans (ha₁.apply Ξ Θ Γ' _ fun a => O.verticalVector_apply Ξ Θ a)
  have h₂ : SectorHom.toCLM eK.hom ((O.verticalFusion (O.whiskerLeft (Defect.identity A) K)
        (O.leftUnit F)).iso ((O.verticalFusion (O.whiskerLeft (Defect.identity A) K)
          (O.leftUnit F)).product.tmul Θ (v w))) =
      (O.verticalFusion (O.leftUnit E) K).iso
        ((O.verticalFusion (O.leftUnit E) K).product.tmul uE η) := by
    exact (congrArg (SectorHom.toCLM eK.hom)
      ((congrArg Υ₂K hη).trans (hΥ₂K Θ w)).symm).trans
      ((heK _).trans ((hPK η).trans (hΥ₁K.apply hE₁ η)))
  have h₃ := (congrArg (SectorHom.toCLM k₂) h₁).trans
    ((Operations.IsVerticalValue.apply hK₁ hk₂ Ξ Ξ _ fun _ => rfl).trans
      (congrArg (fun a => (O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
        (O.vertical (O.leftUnit E) K)).iso ((O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
          (O.vertical (O.leftUnit E) K)).product.tmul Ξ a)) h₂))
  have h₄ := (congrArg (SectorHom.toCLM a₂.inv) (h₃.trans
    (ha₂.apply Ξ uE θ η fun a => O.verticalVector_apply Ξ uE a).symm)).trans
      (DFunLike.congr_fun (congrArg SectorHom.toCLM a₂.hom_inv_id) _)
  have hθ : ∀ a, θ'.1 a = SectorHom.toCLM eH.hom (θ.1 a) := fun a => by
    rw [Operations.verticalVector_apply, Operations.verticalVector_apply,
      show uE.1 a = vE (z a) from (vE.apply_symm_apply _).symm]
    exact ((congrArg (SectorHom.toCLM eH.hom)
      ((congrArg Υ₂H (hΞ a).symm).trans (hΥ₂H Ξ (z a))).symm).trans
      ((heH _).trans ((hPH _).trans (hΥ₁H.apply hD₁ _)))).symm
  refine ((congrArg (fun a => SectorHom.toCLM a₃.hom (SectorHom.toCLM k₃ a)) h₄).trans
    ((congrArg (SectorHom.toCLM a₃.hom)
      (Operations.IsVerticalValue.apply rfl hk₃ θ θ' η hθ)).trans
      (ha₃.apply uD ξ θ' η fun a => O.verticalVector_apply uD ξ a))).trans (hΥ₁.apply hD₁ _).symm

end FieldTheoryResults.ConformalNets

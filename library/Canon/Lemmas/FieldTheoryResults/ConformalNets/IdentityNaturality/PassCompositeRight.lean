/-
The right identity pass at a vertical composite.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassComposite

/-!
# The right identity pass at a vertical composite

The right quasi-identity of a vertical composite, followed by the isomorphism of the whiskered
composite with the composite of the whiskers, is the vertical fusion of the two quasi-identities.
So the right pass at a vertical composite is the composite of the two passes.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_quasi`: the quasi-identity of a composite.
* `FieldTheoryResults.ConformalNets.IsRightPassIso.vertical`: the pass at a composite.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A B : FiniteNet} {D E F : Defect A B}
  {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}

/-- A pair of maps whose second respects the gap units carries one second unit to the other. -/
theorem IsPairMap.comp_secondUnit {A B C : Net} {D₁ E₁ E₁' : BicolouredNet A B}
    {D₂ E₂ E₂' : BicolouredNet B C} {F₁ F₂ F₂' : BicolouredNet A C}
    {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
    {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'} {S : StandardForm (B.alg gluingInterval).alg}
    {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂} {H' : Sector D₁ E₁'}
    {K' : Sector D₂ E₂'} {L' : Sector F₁ F₂'} {c : HorizontalFusion S φ ψ H K L}
    {c' : HorizontalFusion S φ ψ' H' K' L'} {a : H'.space →L[ℂ] H.space}
    {b : K'.space →L[ℂ] K.space} {M : L'.space →L[ℂ] L.space} (h : IsPairMap c' c a b M)
    (ha : CommutesFirst H' H a) {V : S.space ≃ₗᵢ[ℂ] K.space} {V' : S.space ≃ₗᵢ[ℂ] K'.space}
    (hb : ∀ w, b (V' w) = V w) {Q : H.space ≃ₗᵢ[ℂ] L.space} {Q' : H'.space ≃ₗᵢ[ℂ] L'.space}
    (hQ : IsSecondUnit (X := H.firstBimodule) (Y := K.secondBimodule) V c.product c.iso Q)
    (hQ' : IsSecondUnit (X := H'.firstBimodule) (Y := K'.secondBimodule) V' c'.product c'.iso Q')
    (v : H'.space) : M (Q' v) = Q (a v) := by
  let q : H.space →L[ℂ] L.space := Q.toContinuousLinearEquiv.toContinuousLinearMap
  let q' : H'.space →L[ℂ] L'.space := Q'.toContinuousLinearEquiv.toContinuousLinearMap
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := S) (X := H'.firstBimodule)
    (A := M ∘L q') (B := q ∘L a) fun ξ w => ?_) v
  let ξ' := S.boundedVectorsComp (X := H'.firstBimodule) (X' := H.firstBimodule) a ha ξ
  exact (congrArg M (hQ' ξ w)).trans ((h.apply ξ ξ' (V' w) rfl).trans
    ((congrArg (fun z => c.iso (c.product.tmul ξ' z)) (hb w)).trans (hQ ξ' w).symm))

/-- **The right quasi-identity of a vertical composite**, followed by the isomorphism with the
composite of the whiskers, is the fusion of the two quasi-identities. -/
theorem Operations.dewhiskerRight_quasi {H : DefectSector D E} {K : DefectSector E F}
    (p : O.VacuumPresentation E (Defect.identity B))
    {QH QK QHK Qp} (hQH : IsSecondUnit (X := H.sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₀
      (O.rightFusion H (Defect.identity B)).product
      (O.rightFusion H (Defect.identity B)).iso QH)
    (hQK : IsSecondUnit (X := K.sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₀
      (O.rightFusion K (Defect.identity B)).product
      (O.rightFusion K (Defect.identity B)).iso QK)
    (hQHK : IsSecondUnit (X := (O.vertical H K).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₀
      (O.rightFusion (O.vertical H K) (Defect.identity B)).product
      (O.rightFusion (O.vertical H K) (Defect.identity B)).iso QHK)
    (hQp : IsSecondUnit (X := (O.vacuum E).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₀ p.product p.iso Qp)
    {z : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard (O.comp E (Defect.identity B))).space}
    (hz : ∀ w, O.vacuumIso (O.comp E (Defect.identity B)) (z w) = Qp (O.vacuumIso E w))
    (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
    (Ξ : (O.standard (O.comp E (Defect.identity B))).boundedVectors
      (O.whiskerRight H (Defect.identity B)).sector.toBimodule)
    (hΞ : ∀ w, Ξ.1 (z w) = QH (ξ.1 w)) (η : K.sector.space) :
    SectorHom.toCLM (Operations.dewhiskerRight H K p).hom
        (QHK ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η))) =
      (O.verticalFusion (O.whiskerRight H (Defect.identity B))
        (O.whiskerRight K (Defect.identity B))).iso
        ((O.verticalFusion (O.whiskerRight H (Defect.identity B))
          (O.whiskerRight K (Defect.identity B))).product.tmul Ξ (QK η)) := by
  obtain ⟨-, -, U, hU, hv⟩ := (Operations.exists_isInterchangeIso
    (O.rightFusion H (Defect.identity B)) (O.rightFusion K (Defect.identity B))
    (Operations.exists_dewhiskerRightFusion H K (Defect.identity B)).choose p).choose_spec
  obtain ⟨-, hY⟩ := (Operations.exists_dewhiskerRightFusion H K (Defect.identity B)).choose_spec
  have ht := (O.exists_isTopUnit (O.vacuum (Defect.identity B))).choose_spec
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd K.sector (O.isVacuum_vacuum E)
    B.isConformal E.isDefect isUpper_toBlackEnd_standard
  obtain ⟨q, hq, hres⟩ := exists_test_resolution
    (cV := O.verticalFusion H K)
    (cW := O.verticalFusion (O.vacuum (Defect.identity B)) (O.vacuum (Defect.identity B)))
    (cL := O.rightFusion H (Defect.identity B)) (cL' := O.rightFusion K (Defect.identity B))
    (cX := O.verticalFusion (O.whiskerRight H (Defect.identity B))
      (O.whiskerRight K (Defect.identity B)))
    (cY := (Operations.exists_dewhiskerRightFusion H K (Defect.identity B)).choose) (c₀ := p)
    B.isConformal (O.isBimoduleUnitary_vacuumIso E) (O.isBimoduleUnitary_vacuumIso _)
    (O.isBimoduleUnitary_vacuumIso _)
    (T := T) (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _)
    hTu fun _ => isWhiteEndMap_id _
  refine (hres hT (isResolution_unit _)).2.ext fun j => ?_
  refine ((congrArg (q j).Q (hv _)).trans (hU (q j) _)).trans ?_
  obtain ⟨ha, hb⟩ := hq j
  -- the slice by the identity is the unitor
  have hWb : (q j).Wb = SectorHom.toCLM
      (O.exists_isTopUnit (O.vacuum (Defect.identity B))).choose.hom := by
    refine (q j).isSlice_second.unique fun ξ' η' => ?_
    rw [hb]
    obtain ⟨w, rfl⟩ := (O.vacuumIso (Defect.identity B)).surjective η'
    exact (ht.isBottomUnit_vacuum.2.2.map_tmul ξ' w).trans
      (congrArg ξ'.1 ((O.vacuumIso (Defect.identity B)).symm_apply_apply w).symm)
  obtain ⟨W, hY⟩ := hY
  rw [show SectorHom.src (O.exists_isTopUnit (O.vacuum (Defect.identity B))).choose.inv =
    NetIso.id B.net from (congrArg DefectHom.src (map_inv_boundary _ ht.1 ht.2.1).1 :)] at hY
  obtain rfl := hY.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  -- the test, on both sides
  have hP : ∀ y, (q j).P (QHK y) = QH ((q j).Va y) := fun y => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.middle B)
      (X := (O.vertical H K).sector.firstBimodule)
      (A := (q j).P ∘L QHK.toContinuousLinearEquiv.toContinuousLinearMap)
      (B := QH.toContinuousLinearEquiv.toContinuousLinearMap ∘L (q j).Va) fun ζ w => ?_) y
    let ζ' := (O.middle B).boundedVectorsComp (X := (O.vertical H K).sector.firstBimodule)
      (X' := H.sector.firstBimodule) (q j).Va ((q j).commutesFirst_slice B.isConformal
        (O.isBimoduleUnitary_vacuumIso E)) ζ
    refine (congrArg (q j).P ((hQHK ζ w).trans
      ((LinearIsometryEquiv.symm_apply_eq _).1 (hY.map_tmul ζ ζ _ fun _ => rfl)))).trans
        (((q j).isPairMap_slices.apply ζ ζ' _ rfl).trans
          ((congrArg (fun a => (O.rightFusion H (Defect.identity B)).iso
            ((O.rightFusion H (Defect.identity B)).product.tmul ζ' a)) ?_).trans (hQH ζ' w).symm))
    rw [hWb]
    exact DFunLike.congr_fun (congrArg SectorHom.toCLM
      (O.exists_isTopUnit (O.vacuum (Defect.identity B))).choose.inv_hom_id) _
  have hM : (q j).M (QK η) = Qp (T j.1 η) :=
    ((q j).isPairMap.comp_secondUnit (q j).commutesFirst (fun w => by rw [hb]; rfl) hQp hQK η).trans
      (congrArg Qp (congrArg
        (fun f : K.sector.space →L[ℂ] (O.vacuum E).sector.space => f η) ha))
  refine ((hP _).trans ((congrArg QH (((q j).isSlice_first ξ η).trans
    (congrArg (fun f : K.sector.space →L[ℂ] (O.vacuum E).sector.space =>
      ξ.1 ((O.vacuumIso E).symm (f η))) ha))).trans ?_)).trans ((q j).isSlice Ξ (QK η)).symm
  rw [hM, ← (O.vacuumIso E).apply_symm_apply (T j.1 η), ← hz,
    (O.vacuumIso (O.comp E (Defect.identity B))).symm_apply_apply, hΞ,
    (O.vacuumIso E).apply_symm_apply]

/-- **The pass at a vertical composite.** The right pass at a vertical composite is the composite
of the passes at the two sectors, through the isomorphism of the whiskers and the associators. -/
theorem IsRightPassIso.vertical {c d : ℝ → ℝ} {hc : IsGapCollapse c} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnitRight c d (O.middle B) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc ut) {H : DefectSector D E} {K : DefectSector E F}
    {pE : O.VacuumPresentation E (Defect.identity B)}
    {pF : O.VacuumPresentation F (Defect.identity B)} {eH eK e}
    (hH : IsRightPassIso O H U₀ pE (ut D) (ut E) eH)
    (hK : IsRightPassIso O K U₀ pF (ut E) (ut F) eK)
    (h : IsRightPassIso O (O.vertical H K) U₀ pF (ut D) (ut F) e) {a₁ a₂ a₃}
    (ha₁ : O.IsAssociatorIso (O.whiskerRight H (Defect.identity B))
      (O.whiskerRight K (Defect.identity B)) (O.rightUnit F) a₁)
    (ha₂ : O.IsAssociatorIso (O.whiskerRight H (Defect.identity B)) (O.rightUnit E) K a₂)
    (ha₃ : O.IsAssociatorIso (O.rightUnit D) H K a₃)
    {k₁ : (⟨A, B, O.comp D (Defect.identity B), F, O.vertical
        (O.whiskerRight (O.vertical H K) (Defect.identity B)) (O.rightUnit F)⟩ : SectorObj) ⟶
      ⟨A, B, O.comp D (Defect.identity B), F, O.vertical (O.vertical
        (O.whiskerRight H (Defect.identity B)) (O.whiskerRight K (Defect.identity B)))
          (O.rightUnit F)⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ =
      𝟙 (⟨A, B, O.comp D (Defect.identity B)⟩ : DefectObj))
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₁ : O.IsVerticalValue (Operations.dewhiskerRight H K pE).hom
      (SectorHom.id ⟨A, B, O.comp F (Defect.identity B), F, O.rightUnit F⟩) (SectorHom.toCLM k₁))
    {k₂ : (⟨A, B, O.comp D (Defect.identity B), F, O.vertical
        (O.whiskerRight H (Defect.identity B))
        (O.vertical (O.whiskerRight K (Defect.identity B)) (O.rightUnit F))⟩ : SectorObj) ⟶
      ⟨A, B, O.comp D (Defect.identity B), F, O.vertical
        (O.whiskerRight H (Defect.identity B)) (O.vertical (O.rightUnit E) K)⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ =
      𝟙 (⟨A, B, O.comp D (Defect.identity B)⟩ : DefectObj))
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₂ : O.IsVerticalValue (SectorHom.id ⟨A, B, O.comp D (Defect.identity B),
      O.comp E (Defect.identity B), O.whiskerRight H (Defect.identity B)⟩) eK.hom
      (SectorHom.toCLM k₂))
    {k₃ : (⟨A, B, O.comp D (Defect.identity B), F, O.vertical (O.vertical
        (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)) K⟩ : SectorObj) ⟶
      ⟨A, B, O.comp D (Defect.identity B), F, O.vertical (O.vertical (O.rightUnit D) H) K⟩}
    (hk₃u : SectorObj.upperFunctor.map k₃ =
      𝟙 (⟨A, B, O.comp D (Defect.identity B)⟩ : DefectObj))
    (hk₃l : SectorObj.lowerFunctor.map k₃ = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (hk₃ : O.IsVerticalValue eH.hom (SectorHom.id ⟨A, B, E, F, K⟩) (SectorHom.toCLM k₃)) :
    k₁ ≫ a₁.hom ≫ k₂ ≫ a₂.inv ≫ k₃ ≫ a₃.hom = e.hom := by
  obtain ⟨hH₁, hH₂, vE, PH, hvE, hPH, heH⟩ := hH
  obtain ⟨hK₁, hK₂, vF, PK, hvF, hPK, heK⟩ := hK
  obtain ⟨he₁, he₂, v, P, hv, hP, he⟩ := h
  obtain rfl := hv.unique hvF
  obtain ⟨αD, hαD, -, hD₁⟩ := hu D
  obtain ⟨αE, hαE, hE, hE₁⟩ := hu E
  obtain ⟨β, hβ⟩ := exists_isMirroredCollapseHom B.isConformal E.isDefect (exists_isVacuum E)
    (O.fusion E (Defect.identity B)) hd
  obtain ⟨vE', hvE', -, hvr⟩ := exists_isRightExpandedTwist hid hid' hU₀ pE hαE hβ hE₁ hE
  obtain rfl := hvE.unique hvE'
  have hd' := Operations.dewhiskerRight_boundary H K (E := Defect.identity B) pE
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
  let z : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard (O.comp E (Defect.identity B))).space :=
    (ut E).trans vE.symm
  have hz : ∀ w, O.vacuumIso (O.comp E (Defect.identity B)) (z w) =
      Qp (O.vacuumIso E w) := fun w => by
    let z₀ := (O.vacuumIso (O.comp E (Defect.identity B))).symm (Qp (O.vacuumIso E w))
    have hz₀ : vE z₀ = ut E w := hvEp _ w (LinearIsometryEquiv.apply_symm_apply _ _)
    exact (congrArg (O.vacuumIso (O.comp E (Defect.identity B)))
      ((congrArg vE.symm hz₀).symm.trans (vE.symm_apply_apply z₀))).trans
      (LinearIsometryEquiv.apply_symm_apply _ _)
  obtain ⟨q, rfl⟩ := Υ₂.surjective x
  obtain ⟨y, rfl⟩ := Q.surjective q
  let L : (O.vertical (O.whiskerRight (O.vertical H K) (Defect.identity B))
        (O.rightUnit F)).sector.space →L[ℂ]
      (O.vertical (O.rightUnit D) (O.vertical H K)).sector.space :=
    SectorHom.toCLM (k₁ ≫ a₁.hom ≫ k₂ ≫ a₂.inv ≫ k₃ ≫ a₃.hom)
  let R₁ : (O.vertical H K).sector.space →L[ℂ]
      (O.vertical (O.rightUnit D) (O.vertical H K)).sector.space :=
    Υ₁.toContinuousLinearEquiv.toContinuousLinearMap
  let R₂ : (O.vertical H K).sector.space →L[ℂ] (O.vertical
      (O.whiskerRight (O.vertical H K) (Defect.identity B)) (O.rightUnit F)).sector.space :=
    (Q.trans Υ₂).toContinuousLinearEquiv.toContinuousLinearMap
  suffices hL : L ∘L R₂ = R₁ from
    (DFunLike.congr_fun hL y).trans ((hP y).symm.trans (he _).symm)
  refine (O.verticalFusion H K).ext_tmul fun ξ η => ?_
  -- the quasi-identity carries `ξ` to a bounded vector
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : (O.standard (O.comp E (Defect.identity B))).boundedVectors
      (O.whiskerRight H (Defect.identity B)).sector.toBimodule,
      ∀ w, Ξ.1 (z w) = QH (ξ.1 w) := by
    refine ⟨⟨QH.toContinuousLinearEquiv.toContinuousLinearMap ∘L ξ.1 ∘L
      z.symm.toContinuousLinearEquiv.toContinuousLinearMap, mem_boundedVectors.2 fun n =>
      ContinuousLinearMap.ext fun w => ?_⟩, fun w => congrArg (fun a => QH (ξ.1 a))
        (z.symm_apply_apply w)⟩
    have hzn : z.symm (((O.standard (O.comp E (Defect.identity B))).right n).unop w) =
        ((O.standard E).right (β n)).unop (z.symm w) := (ut E).injective
      (((ut E).apply_symm_apply _).trans ((hvr n w).trans
        ((congrArg (fun a => ((O.rightUnit E).sector.toBimodule.right (β n)).unop a)
          ((ut E).apply_symm_apply (vE w)).symm).trans (hE₁ _ _).symm)))
    show QH (ξ.1 (z.symm _)) = _
    refine (congrArg (fun a => QH (ξ.1 a)) hzn).trans ?_
    exact (congrArg QH (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 (β n)) (z.symm w))).trans
      ((rightQuasiIdentity_intertwines hc hd hid hid' hU₀ (H := H.sector)
        (C := O.rightFusion H (Defect.identity B)) hQH hαD hβ).2 n _)
  let w₀ : (O.whiskerRight K (Defect.identity B)).sector.space →L[ℂ]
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
  refine StandardForm.ext_boundedRange (T := O.standard (O.comp F (Defect.identity B)))
    (X := (O.whiskerRight K (Defect.identity B)).sector.toBimodule) fun Θ w => ?_
  obtain ⟨η, hη⟩ : ∃ η, QK η = Θ.1 w := QK.surjective _
  show L (Υ₂ (Q ((O.verticalFusion H K).iso
      ((O.verticalFusion H K).product.tmul ξ (QK.symm (Θ.1 w)))))) =
    Υ₁ ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ (QK.symm (Θ.1 w))))
  rw [show QK.symm (Θ.1 w) = η from (congrArg QK.symm hη).symm.trans (QK.symm_apply_apply η)]
  let Γ' := O.verticalVector _ _ Ξ Θ
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : (O.standard (O.comp F (Defect.identity B))).boundedVectors
      (O.whiskerRight (O.vertical H K) (Defect.identity B)).sector.toBimodule,
      ∀ a, Γ.1 a = SectorHom.toCLM (Operations.dewhiskerRight H K pE).inv (Γ'.1 a) :=
    ⟨(O.standard (O.comp F (Defect.identity B))).boundedVectorsComp _
      (fun n => (SectorHom.comm_right (Operations.dewhiskerRight H K pE).inv n).trans
        (congrArg (fun g : DefectHom _ _ =>
          ((O.whiskerRight (O.vertical H K) (Defect.identity B)).sector.toBimodule.right
            (g.iso.hom standard n)).unop ∘L _) (map_inv_boundary _ hd'.1 hd'.2).2)) Γ',
      fun _ => rfl⟩
  have hΓ' : ∀ a, Γ'.1 a = SectorHom.toCLM (Operations.dewhiskerRight H K pE).hom (Γ.1 a) :=
    fun a => ((congrArg (SectorHom.toCLM (Operations.dewhiskerRight H K pE).hom) (hΓ a)).trans
      (DFunLike.congr_fun
        (congrArg SectorHom.toCLM (Operations.dewhiskerRight H K pE).inv_hom_id) _)).symm
  have hq : Q ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η)) =
      Γ.1 w := by
    refine ((hΓ w).trans ?_).symm
    rw [Operations.verticalVector_apply, ← hη,
      ← Operations.dewhiskerRight_quasi pE hQH hQK hQ hQp hz ξ Ξ hΞ η]
    exact DFunLike.congr_fun
      (congrArg SectorHom.toCLM (Operations.dewhiskerRight H K pE).hom_inv_id) _
  rw [hq, hΥ₂ Γ w]
  show SectorHom.toCLM a₃.hom (SectorHom.toCLM k₃ (SectorHom.toCLM a₂.inv (SectorHom.toCLM k₂
    (SectorHom.toCLM a₁.hom (SectorHom.toCLM k₁ _))))) = _
  let uE := unitVector (X := (O.rightUnit E).sector.toBimodule) (ut E) hE₁
  let uD := unitVector (X := (O.rightUnit D).sector.toBimodule) (ut D) hD₁
  let θ := O.verticalVector _ _ Ξ uE
  let θ' := O.verticalVector _ _ uD ξ
  have h₁ := (congrArg (SectorHom.toCLM a₁.hom) (Operations.IsVerticalValue.apply rfl hk₁ Γ Γ'
    (v w) hΓ')).trans (ha₁.apply Ξ Θ Γ' _ fun a => O.verticalVector_apply Ξ Θ a)
  have h₂ : SectorHom.toCLM eK.hom ((O.verticalFusion (O.whiskerRight K (Defect.identity B))
        (O.rightUnit F)).iso ((O.verticalFusion (O.whiskerRight K (Defect.identity B))
          (O.rightUnit F)).product.tmul Θ (v w))) =
      (O.verticalFusion (O.rightUnit E) K).iso
        ((O.verticalFusion (O.rightUnit E) K).product.tmul uE η) := by
    exact (congrArg (SectorHom.toCLM eK.hom)
      ((congrArg Υ₂K hη).trans (hΥ₂K Θ w)).symm).trans
      ((heK _).trans ((hPK η).trans (hΥ₁K.apply hE₁ η)))
  have h₃ := (congrArg (SectorHom.toCLM k₂) h₁).trans
    ((Operations.IsVerticalValue.apply hK₁ hk₂ Ξ Ξ _ fun _ => rfl).trans
      (congrArg (fun a => (O.verticalFusion (O.whiskerRight H (Defect.identity B))
        (O.vertical (O.rightUnit E) K)).iso
          ((O.verticalFusion (O.whiskerRight H (Defect.identity B))
          (O.vertical (O.rightUnit E) K)).product.tmul Ξ a)) h₂))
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

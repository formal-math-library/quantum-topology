/-
The left and the right identity pass at identity sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassWhiskerLeft

/-!
# The two identity passes at identity sectors

The left pass at a right identity sector, followed by the expansion of the left identity and the
right pass at the left identity sector, is the expansion of the right identity. Each pass is a
composite of units, so both sides send the twist of a vector to the twist of the same vector.

## Main results

* `FieldTheoryResults.ConformalNets.exists_boundedVector_of_inv`: the twist read through an inverse
  expansion.
* `FieldTheoryResults.ConformalNets.IsLeftPassIso.comp_rightPass`: the two passes.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A B : FiniteNet}

/-- A twist of a standard space, read through the inverse of an isomorphism over the identity of
its defect, is a bounded vector. -/
theorem exists_boundedVector_of_inv {F G₁ G₂ : Defect A B} {K : DefectSector G₁ F}
    {K' : DefectSector G₂ F} (i : (⟨A, B, G₁, F, K⟩ : SectorObj) ≅ ⟨A, B, G₂, F, K'⟩)
    (hi : SectorObj.lowerFunctor.map i.hom = 𝟙 (⟨A, B, F⟩ : DefectObj))
    {u : (O.standard F).space ≃ₗᵢ[ℂ] K'.sector.space}
    (hu : ∀ y w, u (((O.standard F).right y).unop w) =
      (K'.sector.toBimodule.right y).unop (u w)) :
    ∃ ι : (O.standard F).boundedVectors K.sector.toBimodule,
      (∀ w, ι.1 w = SectorHom.toCLM i.inv (u w)) ∧ ∀ w, u w = SectorHom.toCLM i.hom (ι.1 w) := by
  have hi' : SectorObj.lowerFunctor.map i.inv = 𝟙 (⟨A, B, F⟩ : DefectObj) := by
    have h := congrArg SectorObj.lowerFunctor.map i.inv_hom_id
    rw [SectorObj.lowerFunctor.map_comp, hi] at h
    exact (Category.comp_id _).symm.trans (h.trans (SectorObj.lowerFunctor.map_id _))
  exact ⟨(O.standard F).boundedVectorsComp (X' := K.sector.toBimodule) (SectorHom.toCLM i.inv)
    (fun n => SectorHom.comm_right_of_map i.inv hi' n)
      (unitVector (X := K'.sector.toBimodule) u hu), fun _ => rfl,
    fun w => (DFunLike.congr_fun (congrArg SectorHom.toCLM i.inv_hom_id) _).symm⟩

variable {D : Defect A B} {c c' : ℝ → ℝ} {hc : IsGapCollapse c} {hc' : IsGapCollapse c'}
  {U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {U' : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {tL : ∀ {A B : FiniteNet} (D : Defect A B),
    (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {tR : ∀ {A B : FiniteNet} (D : Defect A B),
    (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
  {pL : O.VacuumPresentation (Defect.identity A) D}
  {pR : O.VacuumPresentation D (Defect.identity B)}

/-- **The two passes at identity sectors.** -/
theorem IsLeftPassIso.comp_rightPass
    (hU : ∀ y w, U (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U w))
    (hL : O.IsLeftTwist hc tL) (hR : O.IsRightTwist hc' tR) {eL eR}
    (heL : IsLeftPassIso O (O.rightUnit D) U pL (tL (O.comp D (Defect.identity B))) (tL D) eL)
    (heR : IsRightPassIso O (O.leftUnit D) U' pR (tR (O.comp (Defect.identity A) D)) (tR D) eR)
    {iL : (⟨A, B, _, _, O.whiskerRight (O.leftUnit D) (Defect.identity B)⟩ : SectorObj) ≅
      ⟨A, B, _, _, O.leftUnit (O.comp D (Defect.identity B))⟩}
    (hiLl : SectorObj.lowerFunctor.map iL.hom =
      𝟙 (⟨A, B, O.comp D (Defect.identity B)⟩ : DefectObj))
    (hiL : IsLeftIdentityExpansion pR ((O.vacuumIso D).symm.trans (tL D))
      ((O.vacuumIso (O.comp D (Defect.identity B))).symm.trans
        (tL (O.comp D (Defect.identity B)))) (SectorHom.toCLM iL.hom))
    {iR : (⟨A, B, _, _, O.whiskerLeft (Defect.identity A) (O.rightUnit D)⟩ : SectorObj) ≅
      ⟨A, B, _, _, O.rightUnit (O.comp (Defect.identity A) D)⟩}
    (hiRl : SectorObj.lowerFunctor.map iR.hom =
      𝟙 (⟨A, B, O.comp (Defect.identity A) D⟩ : DefectObj))
    (hiR : IsRightIdentityExpansion pL ((O.vacuumIso D).symm.trans (tR D))
      ((O.vacuumIso (O.comp (Defect.identity A) D)).symm.trans
        (tR (O.comp (Defect.identity A) D))) (SectorHom.toCLM iR.hom))
    {kL : (⟨A, B, _, _, O.vertical (O.leftUnit (O.comp D (Defect.identity B)))
        (O.rightUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, O.vertical (O.whiskerRight (O.leftUnit D) (Defect.identity B))
        (O.rightUnit D)⟩}
    (hkLu : SectorObj.upperFunctor.map kL =
      (O.compAssociator (Defect.identity A) D (Defect.identity B)).inv)
    (hkLl : SectorObj.lowerFunctor.map kL = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hkL : O.IsVerticalValue iL.inv
      (SectorHom.id ⟨A, B, O.comp D (Defect.identity B), D, O.rightUnit D⟩) (SectorHom.toCLM kL))
    {kR : (⟨A, B, _, _, O.vertical (O.whiskerLeft (Defect.identity A) (O.rightUnit D))
        (O.leftUnit D)⟩ : SectorObj) ⟶
      ⟨A, B, _, _, O.vertical (O.rightUnit (O.comp (Defect.identity A) D)) (O.leftUnit D)⟩}
    (hkRu : SectorObj.upperFunctor.map kR =
      (O.compAssociator (Defect.identity A) D (Defect.identity B)).inv)
    (hkRl : SectorObj.lowerFunctor.map kR = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hkR : O.IsVerticalValue iR.hom
      (SectorHom.id ⟨A, B, O.comp (Defect.identity A) D, D, O.leftUnit D⟩)
      (SectorHom.toCLM kR)) :
    eL.hom ≫ kL ≫ eR.hom = kR := by
  obtain ⟨hL₁, hL₂, vL, PL, hvL, hPL, heL⟩ := heL
  obtain ⟨hR₁, hR₂, vR, PR, hvR, hPR, heR⟩ := heR
  obtain ⟨αL, hαL, hLD, hL₀⟩ := hL D
  obtain ⟨αR, hαR, hRD, hR₀⟩ := hR D
  obtain ⟨-, -, -, hL'⟩ := hL (O.comp D (Defect.identity B))
  obtain ⟨-, -, -, hR'⟩ := hR (O.comp (Defect.identity A) D)
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, hL₁, hR₁, hkLu, hkRu]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · rw [Functor.map_comp, Functor.map_comp, hL₂, hR₂, hkLl, hkRl]
    exact (Category.id_comp _).trans (Category.id_comp _)
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, hPLv⟩ := hPL
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', hPRv⟩ := hPR
  obtain ⟨Qp, hQp, hvLQ⟩ := hvL
  obtain ⟨Qp', hQp', hvRQ⟩ := hvR
  let aL : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space :=
    (O.vacuumIso D).symm.trans (tL D)
  let aR : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space :=
    (O.vacuumIso D).symm.trans (tR D)
  have haL : IsLeftTwist O hc aL := isLeftTwist_of_standard hαL hLD hL₀
  let uL := unitVector (X := (O.leftUnit (O.comp D (Defect.identity B))).sector.toBimodule)
    (tL (O.comp D (Defect.identity B))) hL'
  let uR := unitVector (X := (O.rightUnit (O.comp (Defect.identity A) D)).sector.toBimodule)
    (tR (O.comp (Defect.identity A) D)) hR'
  obtain ⟨ιL, hιL, -⟩ := exists_boundedVector_of_inv iL hiLl hL'
  obtain ⟨ιR, -, hιR⟩ := exists_boundedVector_of_inv iR hiRl hR'
  -- the two expansions carry the quasi-identities of the twists to the twists
  have hQL : ∀ y, SectorHom.toCLM iL.hom (Q' (aL y)) =
      tL (O.comp D (Defect.identity B))
        ((O.vacuumIso (O.comp D (Defect.identity B))).symm (Qp' y)) := fun y => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.middle B)
      (X := (O.vacuum D).sector.firstBimodule)
      (A := SectorHom.toCLM iL.hom ∘L Q'.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        aL.toContinuousLinearEquiv.toContinuousLinearMap)
      (B := ((O.vacuumIso (O.comp D (Defect.identity B))).symm.trans
        (tL (O.comp D (Defect.identity B)))).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          Qp'.toContinuousLinearEquiv.toContinuousLinearMap) fun η w => ?_) y
    obtain ⟨ξ, hξ⟩ := exists_boundedVector_transfer haL.comp_right η
    refine (congrArg (SectorHom.toCLM iL.hom)
      ((congrArg Q' (hξ w).symm).trans (hQ' ξ w))).trans ?_
    exact (hiL η ξ (U' w) hξ).trans (congrArg
      ((O.vacuumIso (O.comp D (Defect.identity B))).symm.trans
      (tL (O.comp D (Defect.identity B)))) (hQp' η w).symm)
  have hQR : ∀ y, SectorHom.toCLM iR.hom (Q (aR y)) =
      tR (O.comp (Defect.identity A) D)
        ((O.vacuumIso (O.comp (Defect.identity A) D)).symm (Qp y)) := fun y =>
    (congrArg (SectorHom.toCLM iR.hom) (hQ.apply hU (aR y))).trans
      ((hiR (unitVector (X := (O.vacuum (Defect.identity A)).sector.firstBimodule) U hU) y).trans
        (congrArg ((O.vacuumIso (O.comp (Defect.identity A) D)).symm.trans
          (tR (O.comp (Defect.identity A) D))) (hQp.apply hU y).symm))
  have hinv : ∀ {X Y : SectorObj} (i : X ≅ Y) (a : X.sector.sector.space),
      SectorHom.toCLM i.inv (SectorHom.toCLM i.hom a) = a := fun i a =>
    DFunLike.congr_fun (congrArg SectorHom.toCLM i.hom_inv_id) a
  obtain ⟨W₁, hkL⟩ := hkL
  obtain rfl : W₁ = LinearIsometryEquiv.refl ℂ _ :=
    hkL.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  obtain ⟨W₂, hkR⟩ := hkR
  obtain rfl : W₂ = LinearIsometryEquiv.refl ℂ _ :=
    hkR.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  -- both sides on the twist of a vector
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨q, rfl⟩ := Υ₂.surjective x
  obtain ⟨η, rfl⟩ := Q.surjective q
  obtain ⟨t, rfl⟩ := (tR D).surjective η
  let w := (O.vacuumIso (O.comp D (Defect.identity B))).symm (Qp' (O.vacuumIso D t))
  let z := (O.vacuumIso (O.comp (Defect.identity A) D)).symm (Qp (O.vacuumIso D t))
  have hw : vR w = tR D t := hvRQ w t (LinearIsometryEquiv.apply_symm_apply _ _)
  have hz : vL z = tL D t := hvLQ z t (LinearIsometryEquiv.apply_symm_apply _ _)
  have haLt : aL (O.vacuumIso D t) = tL D t :=
    congrArg (tL D) ((O.vacuumIso D).symm_apply_apply t)
  have haRt : aR (O.vacuumIso D t) = tR D t :=
    congrArg (tR D) ((O.vacuumIso D).symm_apply_apply t)
  have hιw : ιL.1 w = Q' (tL D t) := (hιL w).trans ((congrArg (SectorHom.toCLM iL.inv)
    (hQL (O.vacuumIso D t)).symm).trans ((hinv iL _).trans (congrArg Q' haLt)))
  have hιz : ιR.1 z = Q (tR D t) := by
    have h := ((hQR (O.vacuumIso D t)).trans (hιR z)).symm
    exact ((hinv iR _).symm.trans ((congrArg (SectorHom.toCLM iR.inv) h).trans
      (hinv iR _))).trans (congrArg Q haRt)
  have hl : SectorHom.toCLM eR.hom (SectorHom.toCLM kL (SectorHom.toCLM eL.hom
      (Υ₂ (Q (tR D t))))) = Υ₁' (tL D t) := by
    refine (congrArg (fun a => SectorHom.toCLM eR.hom (SectorHom.toCLM kL a))
      ((heL _).trans ((hPLv _).trans (hΥ₁.apply hL' _)))).trans ?_
    refine (congrArg (SectorHom.toCLM eR.hom) (((LinearIsometryEquiv.symm_apply_eq _).1
      (hkL.map_tmul uL ιL (tR D t) hιL)).trans ((congrArg (fun a =>
        (O.verticalFusion (O.whiskerRight (O.leftUnit D) (Defect.identity B)) (O.rightUnit D)).iso
          ((O.verticalFusion (O.whiskerRight (O.leftUnit D) (Defect.identity B))
            (O.rightUnit D)).product.tmul ιL a)) hw.symm).trans
              ((hΥ₂' ιL w).symm.trans (congrArg Υ₂' hιw))))).trans ?_
    exact (heR _).trans (hPRv _)
  refine hl.trans (Eq.trans ?_ (congrArg (SectorHom.toCLM kR)
    ((congrArg Υ₂ hιz.symm).trans (hΥ₂ ιR z))).symm)
  exact (hΥ₁'.apply hR' _).trans (((LinearIsometryEquiv.symm_apply_eq _).1
    (hkR.map_tmul ιR uR (vL z) hιR)).trans (congrArg (fun a =>
      (O.verticalFusion (O.rightUnit (O.comp (Defect.identity A) D)) (O.leftUnit D)).iso
        ((O.verticalFusion (O.rightUnit (O.comp (Defect.identity A) D))
          (O.leftUnit D)).product.tmul uR a)) hz)).symm

end FieldTheoryResults.ConformalNets

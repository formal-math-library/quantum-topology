/-
The whisker of the units is the unit.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightNatural

/-!
# The whisker of the units

The whisker of the unit sector with the unit defect is a horizontal fusion over scalars of two
lines, so it is a line: it maps to the unit sector, over the comparisons of the composite of the
unit with itself, by the product of the coordinates of the two vectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.whiskerRightUnit`: the comparison.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- A fusion over scalars of two lines is a line, spanned by the fused product of unit vectors. -/
theorem exists_lineUnitary {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] {M : VonNeumannAlgebra H}
    {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L} (hN : IsScalar N) {S : StandardForm N}
    {X : Bimodule M N} {Y : Bimodule N P} (F : RelativeTensorProduct S X Y) {v : S.space}
    (hv : ‖v‖ = 1) {x : X.space} (hx : ‖x‖ = 1) (hxs : ∀ x', ∃ r : ℂ, x' = r • x) {y : Y.space}
    (hy : ‖y‖ = 1) (hys : ∀ y', ∃ r : ℂ, y' = r • y) :
    ∃ u : F.toBimodule.space ≃ₗᵢ[ℂ] ℂ, ∀ (ξ : S.boundedVectors X) (s r : ℂ),
      ξ.1 v = s • x → u (F.tmul ξ (r • y)) = s * r := by
  let ξ₀ := hN.vector S X v x
  have hξ₀ : ξ₀.1 v = x := by
    show ⟪v, v⟫_ℂ • x = x
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  let e := F.tmul ξ₀ y
  have hval : ∀ (ξ : S.boundedVectors X) (s r : ℂ), ξ.1 v = s • x →
      ⟪e, F.tmul ξ (r • y)⟫_ℂ = s * r := fun ξ s r h => by
    rw [hN.inner_tmul F hv, hξ₀, h, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx, hy]
    simp
  have he : ⟪e, e⟫_ℂ = 1 := by
    have h := hval ξ₀ 1 1 (hξ₀.trans (one_smul ℂ x).symm)
    rwa [one_smul, mul_one] at h
  have hne : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← inner_self_eq_norm_sq (𝕜 := ℂ), he]
    simp
  have hback : ∀ t, ⟪e, t⟫_ℂ • e = t := fun t =>
    DFunLike.congr_fun (F.ext_tmul
      (A := ContinuousLinearMap.toSpanSingleton ℂ e ∘L innerSL ℂ e)
      (B := ContinuousLinearMap.id ℂ _) fun ξ η => by
      obtain ⟨r, rfl⟩ := hys η
      obtain ⟨s, hs⟩ := hxs (ξ.1 v)
      have hξ : ξ = s • ξ₀ := Subtype.ext (ContinuousLinearMap.ext fun w => by
        show ξ.1 w = s • ξ₀.1 w
        rw [hN.eq_inner_smul S hv w, map_smul, map_smul, hξ₀, hs, smul_comm])
      show ⟪e, F.tmul ξ (r • y)⟫_ℂ • e = F.tmul ξ (r • y)
      rw [hval ξ s r hs, hξ, F.smul_tmul, F.tmul_smul, smul_smul]) t
  let φ : F.toBimodule.space ≃ₗ[ℂ] ℂ :=
    { toFun := fun t => ⟪e, t⟫_ℂ
      map_add' := fun _ _ => inner_add_right _ _ _
      map_smul' := fun _ _ => inner_smul_right _ _ _
      invFun := fun r => r • e
      left_inv := hback
      right_inv := fun r => by
        show ⟪e, r • e⟫_ℂ = r
        rw [inner_smul_right, he, mul_one] }
  exact ⟨⟨φ, fun t => by
    conv_rhs => rw [← hback t, norm_smul, hne, mul_one]
    rfl⟩, hval⟩

/-- A homomorphism carries a multiple of the unit to the same multiple. -/
theorem map_smul_one {M N : VonNeumannAlgCat.{0}} (h : NormalStarAlgHom M.alg N.alg) (r : ℂ) :
    h (r • 1) = r • 1 := by
  show h.toStarAlgHom (r • 1) = r • 1
  rw [map_smul, map_one]

/-- The action of a multiple of the unit. -/
theorem apply_smul_one {M : VonNeumannAlgCat.{0}} {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    (f : M.alg.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)) {x : M.alg.toStarSubalgebra} {r : ℂ}
    (hx : x = r • 1) (v : G) : f x v = r • v := by
  rw [hx, map_smul, map_one]
  rfl

/-- The right action of a multiple of the unit. -/
theorem unop_apply_smul_one {M : VonNeumannAlgCat.{0}} {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    (f : M.alg.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)ᵐᵒᵖ) {x : M.alg.toStarSubalgebra} {r : ℂ}
    (hx : x = r • 1) (v : G) : (f x).unop v = r • v := by
  rw [hx, map_smul, map_one]
  rfl

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting)

/-- The algebra of the composite of the unit defect with itself is scalar. -/
theorem isScalar_compUnit :
    IsScalar ((O.compObj DefectObj.unit DefectObj.unit rfl).defect.net.alg
      BiInterval.standard).alg := fun x => by
  let h := O.compUnit.iso.hom BiInterval.standard
  obtain ⟨r, hr⟩ := ConformalNet.TensorUnit.isScalar_scalarAlgebra (h x)
  refine ⟨r, (O.compUnit.iso.bijective BiInterval.standard).1 (hr.trans ?_)⟩
  show r • 1 = h.toStarAlgHom (r • 1)
  rw [map_smul, map_one]

/-- The whisker of the units maps to the unit over the composite of the unit with itself. -/
theorem exists_whiskerRightUnit :
    ∃ ν : O.whiskerRightObj SectorObj.unit DefectObj.unit rfl ⟶ SectorObj.unit,
      upperFunctor.map ν = O.compUnit ∧ lowerFunctor.map ν = O.compUnit ∧ IsIso ν ∧
        ∀ (ξ : (O.middle FiniteNet.trivial).boundedVectors
            SectorObj.unit.sector.sector.firstBimodule)
          (z : SectorObj.unit.sector.sector.space),
          ν.toCLM ((O.rightFusion SectorObj.unit.sector
              (castSrc (Y := DefectObj.unit) (P := FiniteNet.trivial) rfl)).iso
            ((O.rightFusion SectorObj.unit.sector
              (castSrc (Y := DefectObj.unit) (P := FiniteNet.trivial) rfl)).product.tmul ξ
                (O.vacuumUnit.toCLM z))) =
            (SectorObj.unitSpace (ξ.1 M.unit) * SectorObj.unitSpace z) •
              SectorObj.unitSpace.symm 1 := by
  let c := O.rightFusion SectorObj.unit.sector
    (castSrc (Y := DefectObj.unit) (P := FiniteNet.trivial) rfl)
  let e : SectorObj.unit.sector.sector.space := SectorObj.unitSpace.symm 1
  obtain ⟨p, -, hp', hps, hp⟩ := O.exists_vacuumUnit.choose_spec.2.2.2
  have hη₀ : O.vacuumUnit.toCLM e = O.vacuumIso DefectObj.unit.defect p :=
    (hp e).trans ((congrArg (· • O.vacuumIso DefectObj.unit.defect p)
      (SectorObj.unitSpace.apply_symm_apply 1)).trans (one_smul ℂ _))
  obtain ⟨u, hu⟩ := exists_lineUnitary (N := (FiniteNet.trivial.net.alg gluingInterval).alg)
    ConformalNet.TensorUnit.isScalar_scalarAlgebra c.product M.norm_unit (x := e)
    ((SectorObj.unitSpace.symm.norm_map 1).trans norm_one)
    (fun w => ⟨_, SectorObj.eq_smul_unitSpace w⟩) (y := O.vacuumUnit.toCLM e)
    ((congrArg norm hη₀).trans (((O.vacuumIso DefectObj.unit.defect).norm_map p).trans hp'))
    (fun η => by
      obtain ⟨w, rfl⟩ := (O.vacuumIso DefectObj.unit.defect).surjective η
      obtain ⟨r, rfl⟩ := hps w
      exact ⟨r, (map_smul _ r p).trans (congrArg (r • ·) hη₀.symm)⟩)
  let U : (O.whiskerRightObj SectorObj.unit DefectObj.unit rfl).sector.sector.space ≃ₗᵢ[ℂ]
      SectorObj.unit.sector.sector.space := (c.iso.symm.trans u).trans SectorObj.unitSpace.symm
  let T : (O.whiskerRightObj SectorObj.unit DefectObj.unit rfl).sector.sector.space →L[ℂ]
      SectorObj.unit.sector.sector.space := U.toLinearIsometry.toContinuousLinearMap
  have hTv : ∀ ξ z, T (c.iso (c.product.tmul ξ (O.vacuumUnit.toCLM z))) =
      (SectorObj.unitSpace (ξ.1 M.unit) * SectorObj.unitSpace z) • e := fun ξ z => by
    refine (congrArg (fun t => SectorObj.unitSpace.symm (u t))
      (c.iso.symm_apply_apply _)).trans ((congrArg SectorObj.unitSpace.symm (Eq.trans
        (congrArg (fun η => u (c.product.tmul ξ η)) ((congrArg O.vacuumUnit.toCLM
          (SectorObj.eq_smul_unitSpace z)).trans (map_smul O.vacuumUnit.toCLM _ _)))
        (hu ξ _ _ (SectorObj.eq_smul_unitSpace _)))).trans ?_)
    rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := exists_sectorHom_of_bimodule
    (H := O.whiskerRightObj SectorObj.unit DefectObj.unit rfl) (K := SectorObj.unit)
    O.compUnit.iso O.compUnit.iso T
    (fun x => by
      obtain ⟨r, rfl⟩ := O.isScalar_compUnit x
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg T (apply_smul_one _ rfl v)).trans ((map_smul T r v).trans
        (apply_smul_one SectorObj.unit.sector.sector.toBimodule.left
          (map_smul_one (O.compUnit.iso.hom BiInterval.standard) r) (T v)).symm))
    (fun x => by
      obtain ⟨r, rfl⟩ := O.isScalar_compUnit x
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg T (unop_apply_smul_one _ rfl v)).trans ((map_smul T r v).trans
        (unop_apply_smul_one SectorObj.unit.sector.sector.toBimodule.right
          (map_smul_one (O.compUnit.iso.hom BiInterval.standard) r) (T v)).symm))
  have hb : Function.Bijective k.toCLM := by
    rw [hk]
    exact U.bijective
  exact ⟨k, DefectHom.ext k₁ k₂ k₃, DefectHom.ext k₁ k₂ k₄, SectorObj.isIso_of_bijective k hb,
    fun ξ z => by rw [hk]; exact hTv ξ z⟩

/-- The comparison of the whisker of the units with the unit. -/
def whiskerRightUnit : O.whiskerRightObj SectorObj.unit DefectObj.unit rfl ⟶ SectorObj.unit :=
  (O.exists_whiskerRightUnit M).choose

/-- Its upper defect is the composite of the unit with itself compared with the unit. -/
theorem upper_whiskerRightUnit : upperFunctor.map (O.whiskerRightUnit M) = O.compUnit :=
  (O.exists_whiskerRightUnit M).choose_spec.1

/-- Its lower defect is the composite of the unit with itself compared with the unit. -/
theorem lower_whiskerRightUnit : lowerFunctor.map (O.whiskerRightUnit M) = O.compUnit :=
  (O.exists_whiskerRightUnit M).choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_whiskerRightUnit : IsIso (O.whiskerRightUnit M) :=
  (O.exists_whiskerRightUnit M).choose_spec.2.2.1

/-- It multiplies the coordinates of the two vectors. -/
theorem whiskerRightUnit_apply
    (ξ : (O.middle FiniteNet.trivial).boundedVectors SectorObj.unit.sector.sector.firstBimodule)
    (z : SectorObj.unit.sector.sector.space) :
    (O.whiskerRightUnit M).toCLM ((O.rightFusion SectorObj.unit.sector
        (castSrc (Y := DefectObj.unit) (P := FiniteNet.trivial) rfl)).iso
      ((O.rightFusion SectorObj.unit.sector
        (castSrc (Y := DefectObj.unit) (P := FiniteNet.trivial) rfl)).product.tmul ξ
          (O.vacuumUnit.toCLM z))) =
      (SectorObj.unitSpace (ξ.1 M.unit) * SectorObj.unitSpace z) •
        SectorObj.unitSpace.symm 1 :=
  (O.exists_whiskerRightUnit M).choose_spec.2.2.2 ξ z

end Operations

end FieldTheoryResults.ConformalNets

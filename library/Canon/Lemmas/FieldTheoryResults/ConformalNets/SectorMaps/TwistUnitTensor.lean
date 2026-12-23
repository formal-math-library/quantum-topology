/-
Units and counits of tensor products of twisted standard spaces.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TensorTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VerticalInterchange

/-!
# Units and counits of tensor products of twisted standard spaces

For two twisted standard spaces with inverses, the vertical interchange followed by the tensor
product of the two units and the comparison of vacuum sectors is the unit of the tensor product of
the twisted standard spaces, and likewise for counits. Both sides are read on products of vectors
of standard spaces, where the canonical unitary of a tensor product of isomorphisms splits.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsTwistUnit.tensor`,
  `FieldTheoryResults.ConformalNets.Operations.IsTwistCounit.tensor`: the two equalities.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable {O : Operations} {A B A' B' : FiniteNet} {X D : Defect A B} {X' D' : Defect A' B'}
  {α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg}
  {α' : NormalStarAlgHom (X'.net.alg BiInterval.standard).alg (D'.net.alg BiInterval.standard).alg}
  {γ : NormalStarAlgHom
    ((DefectObj.tensor ⟨A, B, X⟩ ⟨A', B', X'⟩).defect.net.alg BiInterval.standard).alg
    ((DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect.net.alg BiInterval.standard).alg}
  {H : DefectSector X D} {K : DefectSector D X} {H' : DefectSector X' D'}
  {K' : DefectSector D' X'} {u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.space}
  {w : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space}
  {u' : (O.standard D').space ≃ₗᵢ[ℂ] H'.sector.space}
  {w' : (O.standard D').space ≃ₗᵢ[ℂ] K'.sector.space}

/-- **The unit of a tensor product is the interchange, the tensor product of the units and the
comparison of vacuum sectors.** -/
theorem IsTwistUnit.tensor (hα : Function.Bijective α.toStarAlgHom)
    (hα' : Function.Bijective α'.toStarAlgHom) (hγb : Function.Bijective γ.toStarAlgHom)
    (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w) (hu' : O.IsUpperTwist α' H' u')
    (hw' : O.IsLowerTwist α' K' w')
    (hγ : IsTensorMap
      ((DefectObj.tensorProduct ⟨A, B, X⟩ ⟨A', B', X'⟩).iso BiInterval.standard)
      ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).iso BiInterval.standard) α α' γ)
    {e} (he : O.IsTwistUnit α u w e) {e'} (he' : O.IsTwistUnit α' u' w' e') {e₀}
    (he₀ : O.IsTwistUnit γ
      (tensorTwist (H := ⟨A, B, X, D, H⟩) (K := ⟨A', B', X', D', H'⟩) u u')
      (tensorTwist (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) w w') e₀)
    {Θ : (⟨_, _, (DefectObj.tensor ⟨A, B, X⟩ ⟨A', B', X'⟩).defect,
        (DefectObj.tensor ⟨A, B, X⟩ ⟨A', B', X'⟩).defect,
        O.vertical (SectorObj.tensor ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩).sector
          (SectorObj.tensor ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩).sector⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, X, X, O.vertical H K⟩ ⟨A', B', X', X', O.vertical H' K'⟩}
    (hΘu : upperFunctor.map Θ = 𝟙 _) (hΘl : lowerFunctor.map Θ = 𝟙 _)
    (hΘ : IsVerticalInterchange (O.verticalFusion H K) (O.verticalFusion H' K')
      (O.verticalFusion (SectorObj.tensor ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩).sector
        (SectorObj.tensor ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩).sector)
      (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (SectorObj.space ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩)
      (SectorObj.space ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩)
      (SectorObj.space ⟨A, B, X, X, O.vertical H K⟩ ⟨A', B', X', X', O.vertical H' K'⟩)
      (SectorHom.toCLM Θ)) :
    Θ ≫ SectorObj.tensorMap e.hom e'.hom ≫ O.vacuumComparison ⟨A, B, X⟩ ⟨A', B', X'⟩ =
      e₀.hom := by
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · exact (((upperFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q) hΘu
      ((upperFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q)
        ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.1 he'.1).trans
          (DefectObj.tensorMap_id _ _))) (O.upper_vacuumComparison _ _))))).trans
      ((Category.id_comp _).trans (Category.id_comp _))).trans he₀.1.symm
  · exact (((lowerFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q) hΘl
      ((lowerFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q)
        ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.2.1 he'.2.1).trans
          (DefectObj.tensorMap_id _ _))) (O.lower_vacuumComparison _ _))))).trans
      ((Category.id_comp _).trans (Category.id_comp _))).trans he₀.2.1.symm
  obtain ⟨Z₁, hZ₁⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨Z₂, hZ₂⟩ := exists_isCanonicalUnitary (O.standard X') (O.standard D') α' hα'
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary _ _ γ hγb
  have hu₀ := hu.tensor hu' hγ
  obtain ⟨U, -, hU⟩ := exists_twistComposite hu₀ (hw.tensor hw' hγ) hZ
  obtain ⟨z, rfl⟩ := U.surjective v
  refine DFunLike.congr_fun (SectorObj.operator_ext
    (O.tensorStandardIso ⟨A, B, X⟩ ⟨A', B', X'⟩)
    (S := SectorHom.toCLM (Θ ≫ SectorObj.tensorMap e.hom e'.hom ≫
      O.vacuumComparison ⟨A, B, X⟩ ⟨A', B', X'⟩) ∘L U.toLinearIsometry.toContinuousLinearMap)
    (T := SectorHom.toCLM e₀.hom ∘L U.toLinearIsometry.toContinuousLinearMap) fun a b => ?_) z
  let t := (O.tensorStandardIso ⟨A, B, X⟩ ⟨A', B', X'⟩).symm (tensorVector a b)
  have hZt : Z t = (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩).symm
      (tensorVector (Z₁ a) (Z₂ b)) := by
    refine (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩).injective
      (((O.isTensorStandard_tensorStandardIso ⟨A, B, X⟩ ⟨A', B', X'⟩).canonicalUnitary_apply
        ((DefectObj.tensorProduct _ _).bijective BiInterval.standard)
        (O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩) hγ hZ₁ hZ₂ hZ t).trans ?_)
    exact ((congrArg _ (LinearIsometryEquiv.apply_symm_apply _ _)).trans
      (map_tensorVector _ _ _ _)).trans (LinearIsometryEquiv.apply_symm_apply _ _).symm
  show (SectorObj.tensorMap e.hom e'.hom ≫ O.vacuumComparison ⟨A, B, X⟩ ⟨A', B', X'⟩).toCLM
      (SectorHom.toCLM Θ (U t)) = SectorHom.toCLM e₀.hom (U t)
  rw [hU (unitVector _ hu₀.2) t fun _ => rfl, he₀.2.2 hZ (unitVector _ hu₀.2) t fun _ => rfl]
  have h₁ := hΘ (unitVector u hu.2) (unitVector u' hu'.2) (unitVector _ hu₀.2) (w (Z₁ a))
    (w' (Z₂ b)) fun y => space_tensorTwist (H := ⟨A, B, X, D, H⟩)
      (K := ⟨A', B', X', D', H'⟩) u u' y
  rw [← LinearIsometryEquiv.eq_symm_apply] at h₁
  refine ((congrArg (fun s => (SectorObj.tensorMap e.hom e'.hom ≫
    O.vacuumComparison ⟨A, B, X⟩ ⟨A', B', X'⟩).toCLM (SectorHom.toCLM Θ ((O.verticalFusion _ _).iso
      ((O.verticalFusion _ _).product.tmul (unitVector _ hu₀.2) s))))
    ((congrArg _ hZt).trans (tensorTwist_apply (H := ⟨A, B, D, X, K⟩)
      (K := ⟨A', B', D', X', K'⟩) w w' (Z₁ a) (Z₂ b)))).trans
    (congrArg (SectorObj.tensorMap e.hom e'.hom ≫
      O.vacuumComparison ⟨A, B, X⟩ ⟨A', B', X'⟩).toCLM h₁)).trans ?_
  refine (congrArg (O.vacuumComparison ⟨A, B, X⟩ ⟨A', B', X'⟩).toCLM
    ((SectorObj.tensorMap_apply _ _ _ _).trans (congrArg₂ (fun s r =>
      (SectorObj.space (O.vacuumFunctor.obj ⟨A, B, X⟩) (O.vacuumFunctor.obj ⟨A', B', X'⟩)).symm
        (tensorVector s r)) (he.2.2 hZ₁ (unitVector u hu.2) a fun _ => rfl)
        (he'.2.2 hZ₂ (unitVector u' hu'.2) b fun _ => rfl)))).trans ?_
  exact O.vacuumComparison_apply (X := ⟨A, B, X⟩) (Y := ⟨A', B', X'⟩) a b

/-- **The counit of a tensor product is the interchange, the tensor product of the counits and
the comparison of vacuum sectors.** -/
theorem IsTwistCounit.tensor (hα : Function.Bijective α.toStarAlgHom)
    (hα' : Function.Bijective α'.toStarAlgHom) (hγb : Function.Bijective γ.toStarAlgHom)
    (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w) (hu' : O.IsUpperTwist α' H' u')
    (hw' : O.IsLowerTwist α' K' w')
    (hγ : IsTensorMap
      ((DefectObj.tensorProduct ⟨A, B, X⟩ ⟨A', B', X'⟩).iso BiInterval.standard)
      ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).iso BiInterval.standard) α α' γ)
    {e} (he : O.IsTwistCounit α u w e) {e'} (he' : O.IsTwistCounit α' u' w' e') {e₀}
    (he₀ : O.IsTwistCounit γ
      (tensorTwist (H := ⟨A, B, X, D, H⟩) (K := ⟨A', B', X', D', H'⟩) u u')
      (tensorTwist (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) w w') e₀)
    {Θ : (⟨_, _, (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect,
        (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect,
        O.vertical (SectorObj.tensor ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩).sector
          (SectorObj.tensor ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩).sector⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, D, O.vertical K H⟩ ⟨A', B', D', D', O.vertical K' H'⟩}
    (hΘu : upperFunctor.map Θ = 𝟙 _) (hΘl : lowerFunctor.map Θ = 𝟙 _)
    (hΘ : IsVerticalInterchange (O.verticalFusion K H) (O.verticalFusion K' H')
      (O.verticalFusion (SectorObj.tensor ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩).sector
        (SectorObj.tensor ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩).sector)
      (O.tensorStandardIso ⟨A, B, X⟩ ⟨A', B', X'⟩)
      (SectorObj.space ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩)
      (SectorObj.space ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩)
      (SectorObj.space ⟨A, B, D, D, O.vertical K H⟩ ⟨A', B', D', D', O.vertical K' H'⟩)
      (SectorHom.toCLM Θ)) :
    Θ ≫ SectorObj.tensorMap e.hom e'.hom ≫ O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩ =
      e₀.hom := by
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · exact (((upperFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q) hΘu
      ((upperFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q)
        ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.1 he'.1).trans
          (DefectObj.tensorMap_id _ _))) (O.upper_vacuumComparison _ _))))).trans
      ((Category.id_comp _).trans (Category.id_comp _))).trans he₀.1.symm
  · exact (((lowerFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q) hΘl
      ((lowerFunctor.map_comp _ _).trans (congrArg₂ (fun p q => p ≫ q)
        ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap he.2.1 he'.2.1).trans
          (DefectObj.tensorMap_id _ _))) (O.lower_vacuumComparison _ _))))).trans
      ((Category.id_comp _).trans (Category.id_comp _))).trans he₀.2.1.symm
  obtain ⟨Z₁, hZ₁⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨Z₂, hZ₂⟩ := exists_isCanonicalUnitary (O.standard X') (O.standard D') α' hα'
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary _ _ γ hγb
  have hu₀ := hu.tensor hu' hγ
  have hw₀ := hw.tensor hw' hγ
  obtain ⟨U, -, hU⟩ := exists_twistCocomposite hγb hu₀ hw₀ hZ
  let ζ₁ := unitVector (X := K.sector.toBimodule) (Z₁.trans w) fun y v =>
    (congrArg w (hZ₁.right y v)).trans (hw.2 y (Z₁ v))
  let ζ₂ := unitVector (X := K'.sector.toBimodule) (Z₂.trans w') fun y v =>
    (congrArg w' (hZ₂.right y v)).trans (hw'.2 y (Z₂ v))
  let ζ := unitVector (X := (SectorObj.tensor ⟨A, B, D, X, K⟩
      ⟨A', B', D', X', K'⟩).sector.sector.toBimodule)
    (Z.trans (tensorTwist (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) w w')) fun y v =>
      (congrArg _ (hZ.right y v)).trans (hw₀.2 y (Z v))
  have hζ : ∀ y, SectorObj.space ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩ (ζ.1 y) =
      map ζ₁.1 ζ₂.1 (O.tensorStandardIso ⟨A, B, X⟩ ⟨A', B', X'⟩ y) := fun y => by
    refine (space_tensorTwist (H := ⟨A, B, D, X, K⟩) (K := ⟨A', B', D', X', K'⟩) w w' (Z y)).trans
      ((congrArg _ ((O.isTensorStandard_tensorStandardIso ⟨A, B, X⟩ ⟨A', B', X'⟩)
        |>.canonicalUnitary_apply ((DefectObj.tensorProduct _ _).bijective BiInterval.standard)
          (O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩) hγ hZ₁ hZ₂ hZ y)).trans ?_)
    exact (DFunLike.congr_fun (HilbertTensor.map_comp _ _ _ _) _).symm
  obtain ⟨z, rfl⟩ := U.surjective v
  refine DFunLike.congr_fun (SectorObj.operator_ext
    (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩)
    (S := SectorHom.toCLM (Θ ≫ SectorObj.tensorMap e.hom e'.hom ≫
      O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩) ∘L U.toLinearIsometry.toContinuousLinearMap)
    (T := SectorHom.toCLM e₀.hom ∘L U.toLinearIsometry.toContinuousLinearMap) fun a b => ?_) z
  let t := (O.tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩).symm (tensorVector a b)
  show (SectorObj.tensorMap e.hom e'.hom ≫ O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩).toCLM
      (SectorHom.toCLM Θ (U t)) = SectorHom.toCLM e₀.hom (U t)
  rw [hU ζ t fun _ => rfl, he₀.2.2 hZ ζ t fun _ => rfl]
  have h₁ := hΘ ζ₁ ζ₂ ζ (u a) (u' b) hζ
  rw [← LinearIsometryEquiv.eq_symm_apply] at h₁
  refine ((congrArg (fun s => (SectorObj.tensorMap e.hom e'.hom ≫
    O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩).toCLM (SectorHom.toCLM Θ ((O.verticalFusion _ _).iso
      ((O.verticalFusion _ _).product.tmul ζ s))))
    (tensorTwist_apply (H := ⟨A, B, X, D, H⟩)
      (K := ⟨A', B', X', D', H'⟩) u u' a b)).trans
    (congrArg (SectorObj.tensorMap e.hom e'.hom ≫
      O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩).toCLM h₁)).trans ?_
  refine (congrArg (O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩).toCLM
    ((SectorObj.tensorMap_apply _ _ _ _).trans (congrArg₂ (fun s r =>
      (SectorObj.space (O.vacuumFunctor.obj ⟨A, B, D⟩) (O.vacuumFunctor.obj ⟨A', B', D'⟩)).symm
        (tensorVector s r)) (he.2.2 hZ₁ ζ₁ a fun _ => rfl)
        (he'.2.2 hZ₂ ζ₂ b fun _ => rfl)))).trans ?_
  exact O.vacuumComparison_apply (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) a b

end Operations

end FieldTheoryResults.ConformalNets

end

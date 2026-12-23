/-
The vertical identity is a braided monoidal functor.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.CanonicalCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VacuumTensor

/-!
# The vertical identity is a braided monoidal functor

The standard form of a tensor product of two algebras is the tensor product of their standard
forms, compatibly with the cones. So the vacuum sector of a tensor product of two defects is the
tensor product of their vacuum sectors, by a comparison that lies over identities of the defects.
It is natural and respects the constraints because canonical unitaries do, and the vacuum sector
of the unit is a line.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.vacuumComparison`,
  `FieldTheoryResults.ConformalNets.Operations.vacuumUnit`: the comparisons.
* `FieldTheoryResults.ConformalNets.Operations.vacuumBraided`: the structure on the vertical identity.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.upper_vacuumComparison`,
  `FieldTheoryResults.ConformalNets.Operations.lower_vacuumComparison`,
  `FieldTheoryResults.ConformalNets.Operations.upper_vacuumUnit`,
  `FieldTheoryResults.ConformalNets.Operations.lower_vacuumUnit`: the comparisons lie over identities.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  ConformalNet.TensorUnit.nontrivial_scalarAlgebra instHomCoe ConformalNet.instElementsCoe
  ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) {X X' Y Y' Z : DefectObj}

/-- The standard form of a tensor product of defects is a tensor product of standard forms. -/
theorem exists_tensorStandardIso (X Y : DefectObj) :
    ∃ w : (O.standard (DefectObj.tensor X Y).defect).space ≃ₗᵢ[ℂ]
        HilbertTensor (O.standard X.defect).space (O.standard Y.defect).space,
      IsTensorStandard ((DefectObj.tensorProduct X Y).iso BiInterval.standard) w := by
  have := X.defect.separable BiInterval.standard
  have := Y.defect.separable BiInterval.standard
  exact exists_isTensorStandard_on
    ((DefectObj.tensorProduct X Y).bijective BiInterval.standard) _ _ _

/-- The identification of the standard form of a tensor product of defects. -/
def tensorStandardIso (X Y : DefectObj) :
    (O.standard (DefectObj.tensor X Y).defect).space ≃ₗᵢ[ℂ]
      HilbertTensor (O.standard X.defect).space (O.standard Y.defect).space :=
  (O.exists_tensorStandardIso X Y).choose

/-- It respects both actions and the cones. -/
theorem isTensorStandard_tensorStandardIso (X Y : DefectObj) :
    IsTensorStandard ((DefectObj.tensorProduct X Y).iso BiInterval.standard)
      (O.tensorStandardIso X Y) :=
  (O.exists_tensorStandardIso X Y).choose_spec

/-- The tensor product of two vacuum sectors maps to the vacuum sector of the tensor product, over
identities. -/
theorem exists_vacuumComparison (X Y : DefectObj) :
    ∃ c : SectorObj.tensor (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y) ⟶
        O.vacuumFunctor.obj (DefectObj.tensor X Y),
      upperFunctor.map c = 𝟙 _ ∧ lowerFunctor.map c = 𝟙 _ ∧ IsIso c ∧
        ∀ a b, c.toCLM ((SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm
            (tensorVector (O.vacuumIso X.defect a) (O.vacuumIso Y.defect b))) =
          O.vacuumIso (DefectObj.tensor X Y).defect
            ((O.tensorStandardIso X Y).symm (tensorVector a b)) := by
  obtain ⟨Θ, W, hW, hΘ⟩ := exists_vacuum_tensor (X.src.tensor Y.src).isConformal
    (X.tgt.tensor Y.tgt).isConformal (DefectObj.tensor X Y).defect.isDefect
    (O.isTensorStandard_tensorStandardIso X Y) (O.isBimoduleUnitary_vacuumIso X.defect)
    (O.isBimoduleUnitary_vacuumIso Y.defect)
    (O.isBimoduleUnitary_vacuumIso (DefectObj.tensor X Y).defect)
    (SectorObj.isTensor (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y))
  let k : O.vacuumFunctor.obj (DefectObj.tensor X Y) ⟶
      SectorObj.tensor (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y) :=
    ⟨NetIso.id _, NetIso.id _, DefectIsoOver.id _, DefectIsoOver.id _, Θ.toCLM, Θ.comm_white,
      Θ.comm_black, Θ.comm_upper, Θ.comm_lower⟩
  have hk : Function.Bijective k.toCLM := by
    rw [show (k.toCLM : _ → _) = W from funext hW]
    exact W.bijective
  have := SectorObj.isIso_of_bijective k hk
  have hku : upperFunctor.map k = 𝟙 _ := rfl
  have hkl : lowerFunctor.map k = 𝟙 _ := rfl
  refine ⟨inv k, ?_, ?_, inferInstance, fun a b => ?_⟩
  · rw [Functor.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id (hku.symm ▸ Category.id_comp _)
  · rw [Functor.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id (hkl.symm ▸ Category.id_comp _)
  have h := hΘ ((O.tensorStandardIso X Y).symm (tensorVector a b))
  rw [LinearIsometryEquiv.apply_symm_apply, map_tensorVector] at h
  refine Eq.trans ?_ (congrArg (fun f : O.vacuumFunctor.obj (DefectObj.tensor X Y) ⟶
    O.vacuumFunctor.obj (DefectObj.tensor X Y) => f.toCLM (O.vacuumIso (DefectObj.tensor X Y).defect
      ((O.tensorStandardIso X Y).symm (tensorVector a b)))) (IsIso.hom_inv_id k))
  exact congrArg (inv k).toCLM
    ((SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm_apply_eq.2 h.symm)

/-- The comparison of the vertical identity with tensor products. -/
def vacuumComparison (X Y : DefectObj) :
    SectorObj.tensor (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y) ⟶
      O.vacuumFunctor.obj (DefectObj.tensor X Y) :=
  (O.exists_vacuumComparison X Y).choose

/-- It lies over the identity of the upper defect. -/
theorem upper_vacuumComparison (X Y : DefectObj) :
    upperFunctor.map (O.vacuumComparison X Y) = 𝟙 (DefectObj.tensor X Y) :=
  (O.exists_vacuumComparison X Y).choose_spec.1

/-- It lies over the identity of the lower defect. -/
theorem lower_vacuumComparison (X Y : DefectObj) :
    lowerFunctor.map (O.vacuumComparison X Y) = 𝟙 (DefectObj.tensor X Y) :=
  (O.exists_vacuumComparison X Y).choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_vacuumComparison (X Y : DefectObj) : IsIso (O.vacuumComparison X Y) :=
  (O.exists_vacuumComparison X Y).choose_spec.2.2.1

/-- It reads products of vectors of standard forms as products of vectors of standard forms. -/
theorem vacuumComparison_apply (a : (O.standard X.defect).space)
    (b : (O.standard Y.defect).space) :
    (O.vacuumComparison X Y).toCLM
      ((SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm
        (tensorVector (O.vacuumIso X.defect a) (O.vacuumIso Y.defect b))) =
      O.vacuumIso (DefectObj.tensor X Y).defect
        ((O.tensorStandardIso X Y).symm (tensorVector a b)) :=
  (O.exists_vacuumComparison X Y).choose_spec.2.2.2 a b

/-- The upper defect of the morphism of vacuum sectors of an isomorphism is the isomorphism. -/
theorem upper_vacuumFunctor_map (f : X ⟶ Y) :
    upperFunctor.map (O.vacuumFunctor.map f) = f :=
  (O.exists_vacuumHom f).choose_spec.1

/-- The lower defect of the morphism of vacuum sectors of an isomorphism is the isomorphism. -/
theorem lower_vacuumFunctor_map (f : X ⟶ Y) :
    lowerFunctor.map (O.vacuumFunctor.map f) = f :=
  (O.exists_vacuumHom f).choose_spec.2.1

/-- The comparison is natural. -/
theorem vacuumComparison_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    SectorObj.tensorMap (O.vacuumFunctor.map f) (O.vacuumFunctor.map g) ≫
        O.vacuumComparison X' Y' =
      O.vacuumComparison X Y ≫ O.vacuumFunctor.map (DefectObj.tensorMap f g) := by
  refine SectorObj.hom_ext ?_ ?_
    (SectorObj.operator_ext (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y))
      fun ξ η => ?_)
  · simp only [Functor.map_comp, SectorObj.upper_tensorMap, upper_vacuumFunctor_map,
      upper_vacuumComparison]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp only [Functor.map_comp, SectorObj.lower_tensorMap, lower_vacuumFunctor_map,
      lower_vacuumComparison]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨a, rfl⟩ := (O.vacuumIso X.defect).surjective ξ
  obtain ⟨b, rfl⟩ := (O.vacuumIso Y.defect).surjective η
  obtain ⟨W₁, hW₁, h₁⟩ := (O.isVacuumMap_vacuumFunctor f).exists_isCanonicalUnitary
  obtain ⟨W₂, hW₂, h₂⟩ := (O.isVacuumMap_vacuumFunctor g).exists_isCanonicalUnitary
  obtain ⟨W, hW, h⟩ :=
    (O.isVacuumMap_vacuumFunctor (DefectObj.tensorMap f g)).exists_isCanonicalUnitary
  refine (congrArg (O.vacuumComparison X' Y').toCLM ((SectorObj.tensorMap_apply _ _ _ _).trans
    (congrArg₂ (fun s t => (SectorObj.space (O.vacuumFunctor.obj X')
      (O.vacuumFunctor.obj Y')).symm (tensorVector s t)) (h₁ a) (h₂ b)))).trans
    ((O.vacuumComparison_apply _ _).trans (Eq.trans
      (congrArg (O.vacuumIso (DefectObj.tensor X' Y').defect) ?_)
      ((congrArg (O.vacuumFunctor.map (DefectObj.tensorMap f g)).toCLM
        (O.vacuumComparison_apply a b)).trans (h _)).symm))
  rw [LinearIsometryEquiv.symm_apply_eq, (O.isTensorStandard_tensorStandardIso X Y)
    |>.canonicalUnitary_apply ((DefectObj.tensorProduct X Y).bijective BiInterval.standard)
      (O.isTensorStandard_tensorStandardIso X' Y')
      (DefectObj.isTensorMap_tensorMap f g BiInterval.standard) hW₁ hW₂ hW,
    LinearIsometryEquiv.apply_symm_apply, map_tensorVector]
  rfl

/-- The comparison respects the exchange. -/
theorem vacuumComparison_exchange (X Y : DefectObj) :
    O.vacuumComparison X Y ≫ O.vacuumFunctor.map (DefectObj.exchange X Y) =
      SectorObj.exchange (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y) ≫
        O.vacuumComparison Y X := by
  refine SectorObj.hom_ext ?_ ?_
    (SectorObj.operator_ext (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y))
      fun ξ η => ?_)
  · simp only [Functor.map_comp, SectorObj.upper_exchange, upper_vacuumFunctor_map,
      upper_vacuumComparison]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · simp only [Functor.map_comp, SectorObj.lower_exchange, lower_vacuumFunctor_map,
      lower_vacuumComparison]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨a, rfl⟩ := (O.vacuumIso X.defect).surjective ξ
  obtain ⟨b, rfl⟩ := (O.vacuumIso Y.defect).surjective η
  obtain ⟨W, hW, h⟩ :=
    (O.isVacuumMap_vacuumFunctor (DefectObj.exchange X Y)).exists_isCanonicalUnitary
  exact ((congrArg (O.vacuumFunctor.map (DefectObj.exchange X Y)).toCLM
    (O.vacuumComparison_apply a b)).trans (h _)).trans <|
    (congrArg (O.vacuumIso (DefectObj.tensor Y X).defect)
      ((O.isTensorStandard_tensorStandardIso X Y).canonicalUnitary_exchange
        ((DefectObj.tensorProduct X Y).bijective BiInterval.standard)
        (O.isTensorStandard_tensorStandardIso Y X)
        (DefectObj.isExchangeMap_exchange X Y BiInterval.standard) hW a b)).trans <|
      ((congrArg (O.vacuumComparison Y X).toCLM (SectorObj.exchange_apply _ _)).trans
        (O.vacuumComparison_apply b a)).symm

/-- The comparison on the first two of three vectors. -/
theorem vacuumComparison_tensorMap_left (a : (O.standard X.defect).space)
    (b : (O.standard Y.defect).space) (ζ : (O.vacuumFunctor.obj Z).sector.sector.space) :
    (SectorObj.tensorMap (O.vacuumComparison X Y) (𝟙 (O.vacuumFunctor.obj Z))).toCLM
        ((SectorObj.space (SectorObj.tensor (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y))
          (O.vacuumFunctor.obj Z)).symm (tensorVector
            ((SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm
              (tensorVector (O.vacuumIso X.defect a) (O.vacuumIso Y.defect b))) ζ)) =
      (SectorObj.space (O.vacuumFunctor.obj (DefectObj.tensor X Y))
        (O.vacuumFunctor.obj Z)).symm (tensorVector (O.vacuumIso (DefectObj.tensor X Y).defect
          ((O.tensorStandardIso X Y).symm (tensorVector a b))) ζ) :=
  (SectorObj.tensorMap_apply _ _ _ _).trans (congrArg (fun t =>
    (SectorObj.space (O.vacuumFunctor.obj (DefectObj.tensor X Y)) (O.vacuumFunctor.obj Z)).symm
      (tensorVector t ζ)) (O.vacuumComparison_apply a b))

/-- The comparison on the last two of three vectors. -/
theorem vacuumComparison_tensorMap_right (ξ : (O.vacuumFunctor.obj X).sector.sector.space)
    (b : (O.standard Y.defect).space) (d : (O.standard Z.defect).space) :
    (SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj X)) (O.vacuumComparison Y Z)).toCLM
        ((SectorObj.space (O.vacuumFunctor.obj X)
          (SectorObj.tensor (O.vacuumFunctor.obj Y) (O.vacuumFunctor.obj Z))).symm
          (tensorVector ξ ((SectorObj.space (O.vacuumFunctor.obj Y) (O.vacuumFunctor.obj Z)).symm
            (tensorVector (O.vacuumIso Y.defect b) (O.vacuumIso Z.defect d))))) =
      (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj (DefectObj.tensor Y Z))).symm
        (tensorVector ξ (O.vacuumIso (DefectObj.tensor Y Z).defect
          ((O.tensorStandardIso Y Z).symm (tensorVector b d)))) :=
  (SectorObj.tensorMap_apply _ _ _ _).trans (congrArg (fun t =>
    (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj (DefectObj.tensor Y Z))).symm
      (tensorVector ξ t)) (O.vacuumComparison_apply b d))

/-- The morphism of vacuum sectors of a reassociation moves the brackets. -/
theorem vacuumFunctor_map_reassociation (a : (O.standard X.defect).space)
    (b : (O.standard Y.defect).space) (d : (O.standard Z.defect).space) :
    (O.vacuumFunctor.map (DefectObj.reassociation X Y Z)).toCLM
        (O.vacuumIso (DefectObj.tensor (DefectObj.tensor X Y) Z).defect
          ((O.tensorStandardIso (DefectObj.tensor X Y) Z).symm
            (tensorVector ((O.tensorStandardIso X Y).symm (tensorVector a b)) d))) =
      O.vacuumIso (DefectObj.tensor X (DefectObj.tensor Y Z)).defect
        ((O.tensorStandardIso X (DefectObj.tensor Y Z)).symm
          (tensorVector a ((O.tensorStandardIso Y Z).symm (tensorVector b d)))) := by
  obtain ⟨W, hW, h⟩ :=
    (O.isVacuumMap_vacuumFunctor (DefectObj.reassociation X Y Z)).exists_isCanonicalUnitary
  exact (h _).trans (congrArg (O.vacuumIso (DefectObj.tensor X (DefectObj.tensor Y Z)).defect)
    ((O.isTensorStandard_tensorStandardIso X Y).canonicalUnitary_reassociation
      ((DefectObj.tensorProduct X Y).bijective BiInterval.standard)
      ((DefectObj.tensorProduct (DefectObj.tensor X Y) Z).bijective BiInterval.standard)
      ((DefectObj.tensorProduct Y Z).bijective BiInterval.standard)
      (O.isTensorStandard_tensorStandardIso (DefectObj.tensor X Y) Z)
      (O.isTensorStandard_tensorStandardIso Y Z)
      (O.isTensorStandard_tensorStandardIso X (DefectObj.tensor Y Z))
      (DefectObj.isReassociationMap_reassociation X Y Z BiInterval.standard) hW a b d))

/-- The comparison respects the reassociation. -/
theorem vacuumComparison_reassociation (X Y Z : DefectObj) :
    SectorObj.tensorMap (O.vacuumComparison X Y) (𝟙 (O.vacuumFunctor.obj Z)) ≫
        O.vacuumComparison (DefectObj.tensor X Y) Z ≫
          O.vacuumFunctor.map (DefectObj.reassociation X Y Z) =
      SectorObj.reassociation (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)
          (O.vacuumFunctor.obj Z) ≫
        SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj X)) (O.vacuumComparison Y Z) ≫
          O.vacuumComparison X (DefectObj.tensor Y Z) := by
  refine SectorObj.hom_ext ?_ ?_ (ext_threefold
    (u := SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y))
    (v := SectorObj.space (SectorObj.tensor (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y))
      (O.vacuumFunctor.obj Z))
    fun ξ η ζ => ?_)
  · simp only [Functor.map_comp, SectorObj.upper_tensorMap, SectorObj.upper_reassociation,
      upper_vacuumFunctor_map, upper_vacuumComparison]
    erw [DefectObj.tensorMap_id, Category.id_comp, Category.id_comp,
      DefectObj.tensorMap_id, Category.id_comp, Category.comp_id]
    rfl
  · simp only [Functor.map_comp, SectorObj.lower_tensorMap, SectorObj.lower_reassociation,
      lower_vacuumFunctor_map, lower_vacuumComparison]
    erw [DefectObj.tensorMap_id, Category.id_comp, Category.id_comp,
      DefectObj.tensorMap_id, Category.id_comp, Category.comp_id]
    rfl
  obtain ⟨a, rfl⟩ := (O.vacuumIso X.defect).surjective ξ
  obtain ⟨b, rfl⟩ := (O.vacuumIso Y.defect).surjective η
  obtain ⟨d, rfl⟩ := (O.vacuumIso Z.defect).surjective ζ
  exact ((congrArg (fun v => (O.vacuumFunctor.map (DefectObj.reassociation X Y Z)).toCLM
      ((O.vacuumComparison (DefectObj.tensor X Y) Z).toCLM v))
      (O.vacuumComparison_tensorMap_left a b _)).trans
    ((congrArg (O.vacuumFunctor.map (DefectObj.reassociation X Y Z)).toCLM
      (O.vacuumComparison_apply _ d)).trans (O.vacuumFunctor_map_reassociation a b d))).trans
    ((congrArg (fun v => (O.vacuumComparison X (DefectObj.tensor Y Z)).toCLM
      ((SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj X)) (O.vacuumComparison Y Z)).toCLM v))
      (SectorObj.reassociation_apply _ _ _)).trans
    ((congrArg (O.vacuumComparison X (DefectObj.tensor Y Z)).toCLM
      (O.vacuumComparison_tensorMap_right _ b d)).trans
      (O.vacuumComparison_apply a _))).symm

/-- The line maps to the vacuum sector of the unit, its unit vector going to a unit vector of the
cone. -/
theorem exists_vacuumUnit :
    ∃ c : SectorObj.unit ⟶ O.vacuumFunctor.obj DefectObj.unit,
      upperFunctor.map c = 𝟙 _ ∧ lowerFunctor.map c = 𝟙 _ ∧ IsIso c ∧
        ∃ o ∈ (O.standard DefectObj.unit.defect).cone, ‖o‖ = 1 ∧
          (∀ v : (O.standard DefectObj.unit.defect).space, ∃ r : ℂ, v = r • o) ∧
          ∀ z, c.toCLM z = SectorObj.unitSpace z • O.vacuumIso DefectObj.unit.defect o := by
  have := DefectObj.unit.defect.separable BiInterval.standard
  have : Nontrivial (DefectObj.unit.defect.net.alg BiInterval.standard).space :=
    inferInstanceAs (Nontrivial scalarAlgebra.space)
  have hs : IsScalar (DefectObj.unit.defect.net.alg BiInterval.standard).alg :=
    ConformalNet.TensorUnit.isScalar_scalarAlgebra
  obtain ⟨o, ho, ho', hspan⟩ := exists_coneVector_of_isScalar hs (O.standard DefectObj.unit.defect)
  let T : SectorObj.unit.sector.sector.space →L[ℂ]
      (O.vacuumFunctor.obj DefectObj.unit).sector.sector.space :=
    ContinuousLinearMap.toSpanSingleton ℂ (O.vacuumIso DefectObj.unit.defect o) ∘L
      (SectorObj.unitSpace.toContinuousLinearEquiv : _ →L[ℂ] ℂ)
  have hT : ∀ z, T z = SectorObj.unitSpace z • O.vacuumIso DefectObj.unit.defect o := fun _ => rfl
  obtain ⟨k, hks, hkt, hu, hl, hk⟩ := exists_sectorHom_of_bimodule (H := SectorObj.unit)
    (K := O.vacuumFunctor.obj DefectObj.unit) (DefectIsoOver.id _) (DefectIsoOver.id _) T
    (fun x => by
      obtain ⟨r, rfl⟩ := hs x
      refine ContinuousLinearMap.ext fun v => ?_
      show T (SectorObj.unit.sector.sector.toBimodule.left (r • 1) v) =
        (O.vacuum DefectObj.unit.defect).sector.toBimodule.left (r • 1) (T v)
      rw [map_smul, map_one, map_smul, map_one]
      exact map_smul T r v)
    (fun x => by
      obtain ⟨r, rfl⟩ := hs x
      refine ContinuousLinearMap.ext fun v => ?_
      show T ((SectorObj.unit.sector.sector.toBimodule.right (r • 1)).unop v) =
        ((O.vacuum DefectObj.unit.defect).sector.toBimodule.right (r • 1)).unop (T v)
      rw [map_smul, map_one, map_smul, map_one]
      exact map_smul T r v)
  have hne : O.vacuumIso DefectObj.unit.defect o ≠ 0 := fun h0 => by
    simpa [ho'] using congrArg norm h0
  have hb : Function.Bijective k.toCLM := by
    rw [hk]
    refine ⟨fun z z' h => ?_, fun v => ?_⟩
    · rw [hT, hT] at h
      exact SectorObj.unitSpace.injective (smul_left_injective ℂ hne h)
    · obtain ⟨w, rfl⟩ := (O.vacuumIso DefectObj.unit.defect).surjective v
      obtain ⟨r, rfl⟩ := hspan w
      exact ⟨SectorObj.unitSpace.symm r, by
        rw [hT, LinearIsometryEquiv.apply_symm_apply, map_smul]⟩
  exact ⟨k, DefectHom.ext hks hkt hu, DefectHom.ext hks hkt hl,
    SectorObj.isIso_of_bijective k hb, o, ho, ho', hspan, fun z => by rw [hk]; exact hT z⟩

/-- The comparison of the vertical identity with units. -/
def vacuumUnit : SectorObj.unit ⟶ O.vacuumFunctor.obj DefectObj.unit :=
  O.exists_vacuumUnit.choose

/-- It lies over the identity of the upper defect. -/
theorem upper_vacuumUnit : upperFunctor.map O.vacuumUnit = 𝟙 DefectObj.unit :=
  O.exists_vacuumUnit.choose_spec.1

/-- It lies over the identity of the lower defect. -/
theorem lower_vacuumUnit : lowerFunctor.map O.vacuumUnit = 𝟙 DefectObj.unit :=
  O.exists_vacuumUnit.choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_vacuumUnit : IsIso O.vacuumUnit :=
  O.exists_vacuumUnit.choose_spec.2.2.1

/-- The unit vector of the line goes to a unit vector spanning the vacuum sector of the unit, and
removing it is the morphism of the removal of the unit. -/
theorem exists_vacuumFunctor_map_removal (X : DefectObj) :
    ∃ o : (O.standard DefectObj.unit.defect).space,
      (∀ z, O.vacuumUnit.toCLM z =
        SectorObj.unitSpace z • O.vacuumIso DefectObj.unit.defect o) ∧
      ∀ a, (O.vacuumFunctor.map (DefectObj.removal X)).toCLM
          (O.vacuumIso (DefectObj.tensor X DefectObj.unit).defect
            ((O.tensorStandardIso X DefectObj.unit).symm (tensorVector a o))) =
        O.vacuumIso X.defect a := by
  obtain ⟨W, hW, h⟩ := (O.isVacuumMap_vacuumFunctor (DefectObj.removal X)).exists_isCanonicalUnitary
  obtain ⟨o, ho, ho', hspan, hc⟩ := O.exists_vacuumUnit.choose_spec.2.2.2
  exact ⟨o, hc, fun a => (h _).trans (congrArg (O.vacuumIso X.defect)
    ((O.isTensorStandard_tensorStandardIso X DefectObj.unit).canonicalUnitary_rightUnit ho ho' hspan
      (DefectObj.isRightUnitMap_removal X BiInterval.standard) hW a))⟩

/-- The comparisons on a vector and the line. -/
theorem tensorMap_vacuumUnit_apply (ξ : (O.vacuumFunctor.obj X).sector.sector.space)
    (z : SectorObj.unit.sector.sector.space) :
    (SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj X)) O.vacuumUnit).toCLM
        ((SectorObj.space (O.vacuumFunctor.obj X) SectorObj.unit).symm (tensorVector ξ z)) =
      (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj DefectObj.unit)).symm
        (tensorVector ξ (O.vacuumUnit.toCLM z)) :=
  SectorObj.tensorMap_apply _ _ _ _

/-- The comparisons respect the removal of the unit. -/
theorem vacuumComparison_removal (X : DefectObj) :
    SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj X)) O.vacuumUnit ≫
        O.vacuumComparison X DefectObj.unit ≫ O.vacuumFunctor.map (DefectObj.removal X) =
      SectorObj.removal (O.vacuumFunctor.obj X) := by
  refine SectorObj.hom_ext ?_ ?_
    (SectorObj.operator_ext (SectorObj.space (O.vacuumFunctor.obj X) SectorObj.unit) fun ξ z => ?_)
  · simp only [Functor.map_comp, SectorObj.upper_tensorMap, SectorObj.upper_removal,
      upper_vacuumFunctor_map, upper_vacuumComparison, upper_vacuumUnit]
    erw [DefectObj.tensorMap_id, Category.id_comp, Category.id_comp]
    rfl
  · simp only [Functor.map_comp, SectorObj.lower_tensorMap, SectorObj.lower_removal,
      lower_vacuumFunctor_map, lower_vacuumComparison, lower_vacuumUnit]
    erw [DefectObj.tensorMap_id, Category.id_comp, Category.id_comp]
    rfl
  obtain ⟨a, rfl⟩ := (O.vacuumIso X.defect).surjective ξ
  obtain ⟨o, hc, ho⟩ := O.exists_vacuumFunctor_map_removal X
  have h₁ : (O.vacuumComparison X DefectObj.unit).toCLM
      ((SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj DefectObj.unit)).symm
        (tensorVector (O.vacuumIso X.defect a) (O.vacuumUnit.toCLM z))) =
      SectorObj.unitSpace z • O.vacuumIso (DefectObj.tensor X DefectObj.unit).defect
        ((O.tensorStandardIso X DefectObj.unit).symm (tensorVector a o)) := by
    have e : ∀ (r : ℂ) (ξ : (O.vacuumFunctor.obj X).sector.sector.space)
        (η : (O.vacuumFunctor.obj DefectObj.unit).sector.sector.space),
        (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj DefectObj.unit)).symm
            (tensorVector ξ (r • η)) =
          r • (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj DefectObj.unit)).symm
            (tensorVector ξ η) := fun r ξ η => by rw [tensorVector_smul, map_smul]
    exact (congrArg (O.vacuumComparison X DefectObj.unit).toCLM
      ((congrArg (fun η => (SectorObj.space (O.vacuumFunctor.obj X)
        (O.vacuumFunctor.obj DefectObj.unit)).symm (tensorVector (O.vacuumIso X.defect a) η))
        (hc z)).trans (e _ _ _))).trans
      ((map_smul (O.vacuumComparison X DefectObj.unit).toCLM _ _).trans
        (congrArg (SectorObj.unitSpace z • ·) (O.vacuumComparison_apply a o)))
  refine ((congrArg (fun v => (O.vacuumFunctor.map (DefectObj.removal X)).toCLM
    ((O.vacuumComparison X DefectObj.unit).toCLM v)) (O.tensorMap_vacuumUnit_apply _ z)).trans
      ?_).trans (SectorObj.removal_apply _ z).symm
  exact (congrArg (O.vacuumFunctor.map (DefectObj.removal X)).toCLM h₁).trans
    ((map_smul _ _ _).trans (congrArg (SectorObj.unitSpace z • ·) (ho a)))

attribute [local instance] FiniteNet.monoidalCategory FiniteNet.symmetricCategory
  DefectObj.monoidalCategory DefectObj.symmetricCategory SectorObj.monoidalCategory
  SectorObj.symmetricCategory

/-- **The vertical identity is a braided monoidal functor.** -/
abbrev vacuumBraided : O.vacuumFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := @asIso _ _ _ _ O.vacuumUnit O.isIso_vacuumUnit
      μIso := fun X Y => @asIso _ _ _ _ (O.vacuumComparison X Y) (O.isIso_vacuumComparison X Y)
      μIso_hom_natural_left := fun f Y =>
        (congrArg (SectorObj.tensorMap (O.vacuumFunctor.map f) · ≫ _)
          (O.vacuumFunctor.map_id Y).symm).trans (O.vacuumComparison_natural f (𝟙 Y))
      μIso_hom_natural_right := fun X f =>
        (congrArg (SectorObj.tensorMap · (O.vacuumFunctor.map f) ≫ _)
          (O.vacuumFunctor.map_id X).symm).trans (O.vacuumComparison_natural (𝟙 X) f)
      associativity := O.vacuumComparison_reassociation
      left_unitality := fun X => by
        show SectorObj.exchange _ _ ≫ SectorObj.removal _ =
          SectorObj.tensorMap O.vacuumUnit (𝟙 _) ≫ O.vacuumComparison DefectObj.unit X ≫
            O.vacuumFunctor.map (DefectObj.exchange DefectObj.unit X ≫ DefectObj.removal X)
        rw [Functor.map_comp, ← Category.assoc (O.vacuumComparison _ _),
          vacuumComparison_exchange, Category.assoc, ← Category.assoc,
          SectorObj.exchange_natural, Category.assoc]
        exact congrArg (SectorObj.exchange _ _ ≫ ·) (O.vacuumComparison_removal X).symm
      right_unitality := fun X => (O.vacuumComparison_removal X).symm }
  braided X Y := O.vacuumComparison_exchange X Y

end Operations

end FieldTheoryResults.ConformalNets

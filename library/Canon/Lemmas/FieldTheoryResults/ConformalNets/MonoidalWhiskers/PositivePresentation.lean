/-
Positive presentations of fused vacuum sectors and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.Splitting
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Chosen
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.PositiveTensor

/-!
# Positive presentations are multiplicative

When a splitting of the middle standard forms reads a unit of a tensor product of nets as the
tensor product of units of the factors, tensor products of positive vectors are positive. So the
positive presentation of a tensor product of two pairs of defects is the tensor product of the
positive presentations of the pairs.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.vacuumTensorSpace_apply`: the vacuum sector of a tensor
  product read on standard forms.
* `FieldTheoryResults.ConformalNets.Operations.isPositiveVector_tensor`: tensor products of positive
  vectors.
* `FieldTheoryResults.ConformalNets.Operations.IsPositive.isHorizontalInterchange`: positive presentations
  are multiplicative.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open TopologicalSpace
open BiInterval (isUpper_standard)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {O : Operations}

/-- The vacuum sector of a tensor product, read on standard forms, is the tensor product of the
vacuum sectors. -/
theorem vacuumTensorSpace_apply (X Y : DefectObj)
    (v : (O.standard (DefectObj.tensor X Y).defect).space) :
    O.vacuumTensorSpace X Y (O.vacuumIso (DefectObj.tensor X Y).defect v) =
      map ((O.vacuumIso X.defect).toContinuousLinearEquiv :
          (O.standard X.defect).space →L[ℂ] (O.vacuum X.defect).sector.space)
        ((O.vacuumIso Y.defect).toContinuousLinearEquiv :
          (O.standard Y.defect).space →L[ℂ] (O.vacuum Y.defect).sector.space)
        (O.tensorStandardIso X Y v) := by
  obtain ⟨t, rfl⟩ := (O.tensorStandardIso X Y).symm.surjective v
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine DFunLike.congr_fun (f :=
    (O.vacuumTensorSpace X Y).toLinearIsometry.toContinuousLinearMap ∘L
      (O.vacuumIso (DefectObj.tensor X Y).defect).toLinearIsometry.toContinuousLinearMap ∘L
      (O.tensorStandardIso X Y).symm.toLinearIsometry.toContinuousLinearMap)
    (HilbertTensor.ext fun a b => ?_) t
  refine Eq.trans ?_ (map_tensorVector _ _ _ _).symm
  refine (LinearIsometryEquiv.eq_symm_apply _).1 ?_
  exact (O.vacuumComparison_apply a b).symm.trans (O.vacuumTensorSpace_symm X Y _).symm

variable {M : O.MiddleSplitting} {A A' B B' C C' : FiniteNet} {D : Defect A B}
  {D' : Defect A' B'} {E : Defect B C} {E' : Defect B' C'}
  {U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {U' : (O.middle B').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B')).sector.space}
  {U₂ : (O.middle (B.tensor B')).space ≃ₗᵢ[ℂ]
    (O.vacuum (Defect.identity (B.tensor B'))).sector.space}
  {e : NormalStarAlgHom ((Defect.identity (B.tensor B')).net.alg BiInterval.standard).alg
    (spatialTensor ((Defect.identity B).net.alg BiInterval.standard).alg
      ((Defect.identity B').net.alg BiInterval.standard).alg)}
  {w₀ : (O.standard (Defect.identity (B.tensor B'))).space ≃ₗᵢ[ℂ]
    HilbertTensor (O.standard (Defect.identity B)).space (O.standard (Defect.identity B')).space}

/-- **A tensor product of positive vectors is positive.** -/
theorem isPositiveVector_tensor (he : Function.Bijective e.toStarAlgHom)
    (hw₀ : IsTensorStandard e w₀)
    (hM : ∀ v, w₀ (O.middleRead (B.tensor B') U₂ v) =
      map ((O.middleRead B U).toContinuousLinearEquiv :
          (O.middle B).space →L[ℂ] (O.standard (Defect.identity B)).space)
        ((O.middleRead B' U').toContinuousLinearEquiv :
          (O.middle B').space →L[ℂ] (O.standard (Defect.identity B')).space) (M.iso B B' v))
    {ξ₁ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule}
    (h₁ : IsPositiveVector (O.middleRead B U) (O.vacuumIso D) ξ₁)
    {ξ₂ : (O.middle B').boundedVectors (O.vacuum D').sector.firstBimodule}
    (h₂ : IsPositiveVector (O.middleRead B' U') (O.vacuumIso D') ξ₂)
    {ξ : (O.middle (B.tensor B')).boundedVectors
      (O.vacuum (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).sector.firstBimodule}
    (hξ : ∀ v, O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩ (ξ.1 v) =
      map ξ₁.1 ξ₂.1 (M.iso B B' v)) :
    IsPositiveVector (O.middleRead (B.tensor B') U₂)
      (O.vacuumIso (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect) ξ := by
  have := (Defect.identity B).separable BiInterval.standard
  have := (Defect.identity B').separable BiInterval.standard
  have := D.separable BiInterval.standard
  have := D'.separable BiInterval.standard
  intro P _ y z
  refine IsConeMap.tensor he
    ((DefectObj.tensorProduct ⟨A, B, D⟩ ⟨A', B', D'⟩).bijective BiInterval.standard)
    hw₀ (O.isTensorStandard_tensorStandardIso ⟨A, B, D⟩ ⟨A', B', D'⟩) @h₁ @h₂ (fun v => ?_) y z
  obtain ⟨x, rfl⟩ := (O.middleRead (B.tensor B') U₂).surjective v
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let m := map ((O.vacuumIso D).symm.toContinuousLinearEquiv :
      (O.vacuum D).sector.space →L[ℂ] (O.standard D).space)
    ((O.vacuumIso D').symm.toContinuousLinearEquiv :
      (O.vacuum D').sector.space →L[ℂ] (O.standard D').space)
  have hm : ∀ t, m (map ((O.vacuumIso D).toContinuousLinearEquiv :
      (O.standard D).space →L[ℂ] (O.vacuum D).sector.space)
    ((O.vacuumIso D').toContinuousLinearEquiv :
      (O.standard D').space →L[ℂ] (O.vacuum D').sector.space) t) = t := fun t => by
    refine DFunLike.congr_fun (g := ContinuousLinearMap.id ℂ _) (f := m ∘L _)
      (HilbertTensor.ext fun a b => ?_) t
    simp [m]
  rw [hM]
  have hr : map ((O.vacuumIso X.defect).toContinuousLinearEquiv :
        (O.standard X.defect).space →L[ℂ] (O.vacuum X.defect).sector.space)
      ((O.vacuumIso X'.defect).toContinuousLinearEquiv :
        (O.standard X'.defect).space →L[ℂ] (O.vacuum X'.defect).sector.space)
      (O.tensorStandardIso X X' ((O.vacuumIso (DefectObj.tensor X X').defect).symm (ξ.1 x))) =
      map ξ₁.1 ξ₂.1 (M.iso B B' x) :=
    (vacuumTensorSpace_apply X X' _).symm.trans ((congrArg (O.vacuumTensorSpace X X')
      ((O.vacuumIso (DefectObj.tensor X X').defect).apply_symm_apply _)).trans (hξ x))
  refine Eq.trans (congrArg (fun y => O.tensorStandardIso X X'
    ((O.vacuumIso (DefectObj.tensor X X').defect).symm (ξ.1 y)))
    ((O.middleRead (B.tensor B') U₂).symm_apply_apply x)) ?_
  refine (hm _).symm.trans ((congrArg m hr).trans ?_)
  refine DFunLike.congr_fun (f := m ∘L map ξ₁.1 ξ₂.1)
    (g := map _ _ ∘L map _ _) (HilbertTensor.ext fun a b => ?_) (M.iso B B' x)
  simp only [m, ContinuousLinearMap.comp_apply, map_tensorVector]
  refine ((congrArg _ (map_tensorVector ξ₁.1 ξ₂.1 a b)).trans (map_tensorVector _ _ _ _)).trans ?_
  exact congrArg₂ tensorVector
    (congrArg (fun w => (O.vacuumIso D).symm (ξ₁.1 w))
      ((O.middleRead B U).symm_apply_apply a).symm)
    (congrArg (fun w => (O.vacuumIso D').symm (ξ₂.1 w))
      ((O.middleRead B' U').symm_apply_apply b).symm)

set_option maxHeartbeats 400000 in
-- the Connes fusion makes the unification of instances slow
/-- **Positive presentations are multiplicative**: the presentation of two tensor products sends
`(ξ ⊗ ξ') ⊠ (k ⊗ k')` to the tensor product of the images of `ξ ⊠ k` and `ξ' ⊠ k'`. -/
theorem IsPositive.isHorizontalInterchange (hU : O.IsRealUnit B U) (hU' : O.IsRealUnit B' U')
    (he : Function.Bijective e.toStarAlgHom) (hw₀ : IsTensorStandard e w₀)
    (hM : ∀ v, w₀ (O.middleRead (B.tensor B') U₂ v) =
      map ((O.middleRead B U).toContinuousLinearEquiv :
          (O.middle B).space →L[ℂ] (O.standard (Defect.identity B)).space)
        ((O.middleRead B' U').toContinuousLinearEquiv :
          (O.middle B').space →L[ℂ] (O.standard (Defect.identity B')).space) (M.iso B B' v))
    {p₁ : O.VacuumPresentation D E} (h₁ : O.IsPositive U p₁)
    {p₂ : O.VacuumPresentation D' E'} (h₂ : O.IsPositive U' p₂)
    {p : O.VacuumPresentation (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
      (DefectObj.tensor ⟨B, C, E⟩ ⟨B', C', E'⟩).defect} (hp : O.IsPositive U₂ p) :
    IsHorizontalInterchange p₁ p₂ p (M.iso B B') (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩)
      (O.vacuumTensorSpace ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩)
      (O.vacuumFunctor.map (O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', C', E'⟩) rfl rfl)).toCLM := by
  have := D.separable BiInterval.standard
  have := D'.separable BiInterval.standard
  have := E.separable BiInterval.standard
  have := E'.separable BiInterval.standard
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  let F : DefectObj := ⟨A.tensor A', C.tensor C',
    O.comp (DefectObj.tensor X X').defect (DefectObj.tensor Y Y').defect⟩
  let G : DefectObj := DefectObj.tensor ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩
  let k : F ⟶ G := O.splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl
  let W := O.vacuumTensorSpace ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩
  have hX := O.isTensor_vacuumTensorSpace X X'
  have hw := M.isTensorSplit B B'
  obtain ⟨Θ, hΘ⟩ := exists_unitary_isHorizontalInterchange hX
    (O.isTensor_vacuumTensorSpace Y Y') hw W p₁ p₂ p
  obtain ⟨Wk, hWk, hT⟩ := (O.isVacuumMap_vacuumFunctor k).exists_isCanonicalUnitary
  let u := O.vacuumIso F.defect
  let u' := O.vacuumIso G.defect
  obtain ⟨hul, -⟩ := O.isBimoduleUnitary_vacuumIso F.defect
  obtain ⟨hul', -⟩ := O.isBimoduleUnitary_vacuumIso G.defect
  obtain ⟨hkl, hkr⟩ := O.isTensorMap_splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl
    BiInterval.standard
  let κ : NormalStarAlgHom (F.defect.net.alg BiInterval.standard).alg
      (G.defect.net.alg BiInterval.standard).alg :=
    k.iso.hom BiInterval.standard
  have hΘu := hΘ.comp_upper hX (O.isTensor_vacuumTensorSpace Y Y')
    (O.isTensor_vacuumTensorSpace ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩) hw (κ := κ) hkl hkr
  let z : (O.standard F.defect).space ≃ₗᵢ[ℂ] (O.standard F.defect).space :=
    (u.trans Θ).trans (u'.symm.trans Wk.symm)
  have hz : ∀ x v, z ((O.standard F.defect).rep x v) = (O.standard F.defect).rep x (z v) :=
    fun x v => by
    refine Wk.injective ((Wk.apply_symm_apply _).trans (Eq.trans ?_ (hWk.1 x _).symm))
    refine u'.injective ((u'.apply_symm_apply _).trans (Eq.trans ?_ (hul' _ _).symm))
    refine (congrArg Θ (hul x v)).trans ((DFunLike.congr_fun (hΘu x) (u v)).trans ?_)
    refine congrArg ((O.vacuum G.defect).sector.upper _ isUpper_standard (κ x)) ?_
    exact ((congrArg u' (Wk.apply_symm_apply _)).trans (u'.apply_symm_apply _)).symm
  obtain ⟨-, -, -, hd₁, -⟩ := dense_positiveTensors hU (D := D) (E := E) p₁.product
  obtain ⟨-, -, -, hd₂, -⟩ := dense_positiveTensors hU' (D := D') (E := E') p₂.product
  let j : HilbertTensor (O.vacuum (O.comp D E)).sector.space
      (O.vacuum (O.comp D' E')).sector.space ≃ₗᵢ[ℂ] (O.standard F.defect).space :=
    (W.symm.trans Θ.symm).trans u.symm
  let P : Set (O.standard F.defect).space := j '' Set.image2 tensorVector
    (p₁.iso '' positiveTensors (O.middleRead B U) (O.vacuumIso D) (O.vacuumIso E) p₁.product)
    (p₂.iso '' positiveTensors (O.middleRead B' U') (O.vacuumIso D') (O.vacuumIso E') p₂.product)
  have hP : ∀ v ∈ P, v ∈ (O.standard F.defect).cone ∧ z v ∈ (O.standard F.defect).cone := by
    rintro _ ⟨_, ⟨_, ⟨_, ⟨ξ₁, a, hξ₁, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨ξ₂, b, hξ₂, hb, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩
    obtain ⟨ξ, hξ⟩ := exists_tensor_boundedVector ((B.tensorProduct B').bijective gluingInterval) hw
      (X₁ := (O.vacuum D).sector.firstBimodule) (X₂ := (O.vacuum D').sector.firstBimodule)
      (X := (O.vacuum (DefectObj.tensor X X').defect).sector.firstBimodule)
      (U := O.vacuumTensorSpace X X')
      (fun z x h v => (hX.2.1 _ _ _ v).1 _
        ((B.tensorProduct B').map_left toGluingBlack z x h))
      (fun z y h v => (hX.2.1 _ _ _ v).2 _
        ((B.tensorProduct B').map_right toGluingBlack z y h)) ξ₁ ξ₂
    let η := (O.vacuumTensorSpace Y Y').symm (tensorVector a b)
    have hη : η = O.vacuumIso (DefectObj.tensor Y Y').defect ((O.tensorStandardIso Y Y').symm
        (tensorVector ((O.vacuumIso E).symm a) ((O.vacuumIso E').symm b))) := by
      refine (O.vacuumTensorSpace Y Y').injective ?_
      rw [LinearIsometryEquiv.apply_symm_apply, vacuumTensorSpace_apply,
        LinearIsometryEquiv.apply_symm_apply, map_tensorVector]
      exact congrArg₂ tensorVector ((O.vacuumIso E).apply_symm_apply a).symm
        ((O.vacuumIso E').apply_symm_apply b).symm
    have hval := hΘ ξ₁ ξ₂ ξ a b hξ
    have hj : j (tensorVector (p₁.iso (p₁.product.tmul ξ₁ a)) (p₂.iso (p₂.product.tmul ξ₂ b))) =
        u.symm (p.iso (p.product.tmul ξ η)) := by
      show u.symm (Θ.symm (W.symm _)) = _
      exact congrArg u.symm ((congrArg Θ.symm ((congrArg W.symm hval.symm).trans
        (W.symm_apply_apply _))).trans (Θ.symm_apply_apply _))
    refine ⟨hj ▸ hp ξ η (isPositiveVector_tensor he hw₀ hM hξ₁ hξ₂ hξ) ?_, ?_⟩
    · refine (congrArg (fun w => (O.vacuumIso (DefectObj.tensor Y Y').defect).symm w ∈
        (O.standard (DefectObj.tensor Y Y').defect).cone) hη).mpr ?_
      exact ((O.vacuumIso _).symm_apply_apply _).symm ▸
        (O.isTensorStandard_tensorStandardIso Y Y').2.2 _ ha _ hb
    · refine (hWk.2 _).2 ?_
      show Wk (Wk.symm (u'.symm (Θ (u (u.symm (Θ.symm (W.symm _))))))) ∈ _
      refine (congrArg (fun w => w ∈ (O.standard G.defect).cone) ((Wk.apply_symm_apply _).trans
        (congrArg u'.symm ((congrArg Θ (u.apply_symm_apply _)).trans
          (Θ.apply_symm_apply _))))).mpr ?_
      let G₁ : DefectObj := ⟨A, C, O.comp D E⟩
      let G₂ : DefectObj := ⟨A', C', O.comp D' E'⟩
      have ec : W.symm (tensorVector (p₁.iso (p₁.product.tmul ξ₁ a))
          (p₂.iso (p₂.product.tmul ξ₂ b))) = u' ((O.tensorStandardIso G₁ G₂).symm (tensorVector
            ((O.vacuumIso (O.comp D E)).symm (p₁.iso (p₁.product.tmul ξ₁ a)))
            ((O.vacuumIso (O.comp D' E')).symm (p₂.iso (p₂.product.tmul ξ₂ b))))) := by
        refine W.injective ?_
        rw [LinearIsometryEquiv.apply_symm_apply, vacuumTensorSpace_apply,
          LinearIsometryEquiv.apply_symm_apply, map_tensorVector]
        exact congrArg₂ tensorVector ((O.vacuumIso _).apply_symm_apply _).symm
          ((O.vacuumIso _).apply_symm_apply _).symm
      refine (congrArg (fun w => w ∈ (O.standard G.defect).cone)
        ((congrArg u'.symm ec).trans (u'.symm_apply_apply _))).mpr ?_
      exact (O.isTensorStandard_tensorStandardIso G₁ G₂).2.2 _ (h₁ ξ₁ a hξ₁ ha) _
        (h₂ ξ₂ b hξ₂ hb)
  have hd : Dense (Submodule.span ℂ P : Set (O.standard F.defect).space) := by
    have himage : ∀ {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
        [NormedAddCommGroup L] [InnerProductSpace ℂ L] (q : K ≃ₗᵢ[ℂ] L) (s : Set K),
        Dense (Submodule.span ℂ s : Set K) → Dense (Submodule.span ℂ (q '' s) : Set L) := by
      intro K L _ _ _ _ q s hs
      refine (q.surjective.denseRange.dense_image q.continuous hs).mono ?_
      exact ((congrArg (fun p : Submodule ℂ L => (p : Set L))
        (Submodule.map_span q.toLinearEquiv.toLinearMap s)).subset :)
    exact himage j _ (dense_span_of_dense (himage _ _ hd₁) (himage _ _ hd₂))
  have hTΘ : (O.vacuumFunctor.map k).toCLM = Θ.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := u.surjective v
    refine (hT v).trans ?_
    have hzv : z v = v :=
      eq_self_of_commute_of_mem_cone _ z.toLinearIsometry hz hP hd v
    exact ((congrArg (fun q => u' (Wk q)) hzv).symm.trans
      ((congrArg u' (Wk.apply_symm_apply _)).trans (u'.apply_symm_apply _)))
  exact hTΘ ▸ hΘ

end Operations

end FieldTheoryResults.ConformalNets

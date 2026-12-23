/-
The comparison of vertical composites of tensor products with tensor products of composites.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.OverIsomorphisms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VerticalInterchange

/-!
# Vertical composites of tensor products

The vertical composite of two tensor products of sectors is the tensor product of the two
composites, by the interchange of vertical fusion and tensor product read as a morphism over
identities of the outer defects. It is natural in morphisms of the composable pairs.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsVerticalSplit`: the property of the comparison.
* `FieldTheoryResults.ConformalNets.Operations.splitVert`: the comparison.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitVert_spec`: its defects and its values.
* `FieldTheoryResults.ConformalNets.Operations.splitVert_natural`: it is natural.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations)

/-- The tensor products of two composable pairs of sectors are composable. -/
theorem tensor_vertComposable {H K H' K' : SectorObj}
    (e : lowerFunctor.obj H = upperFunctor.obj K) (e' : lowerFunctor.obj H' = upperFunctor.obj K') :
    lowerFunctor.obj (SectorObj.tensor H H') = upperFunctor.obj (SectorObj.tensor K K') :=
  congrArg₂ DefectObj.tensor e e'

variable {A B A' B' : FiniteNet} {D E F : Defect A B} {D' E' F' : Defect A' B'}
  (H : DefectSector D E) (K : DefectSector E F) (H' : DefectSector D' E')
  (K' : DefectSector E' F')

/-- The vertical composite of the tensor products of two composable pairs, as a sector. -/
abbrev tensorVertObj : SectorObj :=
  ⟨_, _, (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect,
    (DefectObj.tensor ⟨A, B, F⟩ ⟨A', B', F'⟩).defect,
    O.vertical (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
      (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector⟩

/-- The operator carries fused products of tensor products to tensor products of fused
products. -/
abbrev IsVerticalSplit (T : (O.tensorVertObj H K H' K').sector.sector.space →L[ℂ]
      (SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩
        ⟨A', B', D', F', O.vertical H' K'⟩).sector.sector.space) : Prop :=
  IsVerticalInterchange (O.verticalFusion H K) (O.verticalFusion H' K')
    (O.verticalFusion (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
      (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector)
    (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩)
    (SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (SectorObj.space ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)
    (SectorObj.space ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩) T

/-- There is such a morphism over the identities of the outer defects. -/
theorem exists_splitVert :
    ∃ k : O.tensorVertObj H K H' K' ⟶
        SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩,
      upperFunctor.map k = 𝟙 _ ∧ lowerFunctor.map k = 𝟙 _ ∧ Function.Bijective k.toCLM ∧
        O.IsVerticalSplit H K H' K' k.toCLM := by
  obtain ⟨Θ, W, hW, hΘ⟩ := exists_isVerticalInterchange (A.tensor A').isConformal
    (B.tensor B').isConformal (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect.isDefect
    (DefectObj.tensor ⟨A, B, F⟩ ⟨A', B', F'⟩).defect.isDefect
    (SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (SectorObj.isTensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)
    (SectorObj.isTensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) (O.verticalFusion H K)
    (O.verticalFusion H' K')
    (O.verticalFusion (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
      (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector)
  refine ⟨⟨NetIso.id _, NetIso.id _, DefectIsoOver.id _, DefectIsoOver.id _, Θ.toCLM,
    Θ.comm_white, Θ.comm_black, Θ.comm_upper, Θ.comm_lower⟩, rfl, rfl, ?_, hΘ⟩
  show Function.Bijective Θ.toCLM
  rw [show (Θ.toCLM : _ → _) = W from funext hW]
  exact W.bijective

omit H K H' K'

/-- The vertical composite of tensor products compared with the tensor product of the
composites. -/
def splitVert {H K H' K' : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (e' : lowerFunctor.obj H' = upperFunctor.obj K') :
    O.vertObj (tensor_vertComposable e e') ⟶ SectorObj.tensor (O.vertObj e) (O.vertObj e') := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  exact (O.exists_splitVert H K H' K').choose

/-- **The defects and the values of the comparison.** -/
theorem splitVert_spec (H : DefectSector D E) (K : DefectSector E F) (H' : DefectSector D' E')
    (K' : DefectSector E' F') :
    upperFunctor.map (O.splitVert (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
        (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩) rfl rfl) = 𝟙 _ ∧
      lowerFunctor.map (O.splitVert (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
        (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩) rfl rfl) = 𝟙 _ ∧
      O.IsVerticalSplit H K H' K' (SectorHom.toCLM (O.splitVert (H := ⟨A, B, D, E, H⟩)
        (K := ⟨A, B, E, F, K⟩) (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩)
        rfl rfl)) :=
  have h := (O.exists_splitVert H K H' K').choose_spec
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- It is an isomorphism. -/
theorem isIso_splitVert {H K H' K' : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (e' : lowerFunctor.obj H' = upperFunctor.obj K') : IsIso (O.splitVert e e') := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  exact SectorObj.isIso_of_bijective _ (O.exists_splitVert H K H' K').choose_spec.2.2.1

/-- It lies over an equality of upper defects. -/
theorem upper_splitVert {H K H' K' : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (e' : lowerFunctor.obj H' = upperFunctor.obj K') :
    ∃ h, upperFunctor.map (O.splitVert e e') = eqToHom h := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  exact ⟨rfl, (O.splitVert_spec H K H' K').1⟩

/-- It lies over an equality of lower defects. -/
theorem lower_splitVert {H K H' K' : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (e' : lowerFunctor.obj H' = upperFunctor.obj K') :
    ∃ h, lowerFunctor.map (O.splitVert e e') = eqToHom h := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  exact ⟨rfl, (O.splitVert_spec H K H' K').2.1⟩

variable {A₂ B₂ A₂' B₂' : FiniteNet} {D₂ E₂ F₂ : Defect A₂ B₂} {D₂' E₂' F₂' : Defect A₂' B₂'}
  {H : DefectSector D E} {K : DefectSector E F} {H' : DefectSector D' E'}
  {K' : DefectSector E' F'} {H₂ : DefectSector D₂ E₂} {K₂ : DefectSector E₂ F₂}
  {H₂' : DefectSector D₂' E₂'} {K₂' : DefectSector E₂' F₂'}

/-- A map induced by two morphisms carries a fused product to the fused product of the images,
over the canonical unitary of the middle isomorphism. -/
theorem verticalValue_apply {f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A₂, B₂, D₂, E₂, H₂⟩}
    {g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A₂, B₂, E₂, F₂, K₂⟩}
    {T : (O.vertical H K).sector.space →L[ℂ] (O.vertical H₂ K₂).sector.space}
    (hT : O.IsVerticalValue f g T)
    {W : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard E₂).space}
    (hW : IsCanonicalUnitary (O.standard E) (O.standard E₂)
      ((SectorHom.upper g).hom BiInterval.standard) W)
    (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
    (ξ' : (O.standard E₂).boundedVectors H₂.sector.toBimodule)
    (h : ∀ v, ξ'.1 (W v) = f.toCLM (ξ.1 v)) (η : K.sector.space) :
    T ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ η)) =
      (O.verticalFusion H₂ K₂).iso ((O.verticalFusion H₂ K₂).product.tmul ξ' (g.toCLM η)) := by
  obtain ⟨W', hT⟩ := hT
  obtain rfl := hW.unique ((SectorHom.upper g).bijective _) hT.isCanonicalUnitary
  exact (O.verticalFusion H₂ K₂).iso.symm.injective
    ((hT.map_tmul ξ ξ' η h).trans ((O.verticalFusion H₂ K₂).iso.symm_apply_apply _).symm)

/-- A comparison carries a fused product of tensor products to the tensor product of the fused
products. -/
theorem verticalSplit_apply {Θ : (O.tensorVertObj H K H' K').sector.sector.space →L[ℂ]
      (SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩
        ⟨A', B', D', F', O.vertical H' K'⟩).sector.sector.space}
    (hΘ : O.IsVerticalSplit H K H' K' Θ) {ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule}
    {ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule}
    {ξ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
      (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector.sector.toBimodule}
    (hξ : ∀ v, SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩ (ξ.1 v) =
      map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v))
    (η₁ : K.sector.space) (η₂ : K'.sector.space) :
    Θ ((O.verticalFusion (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
        (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector).iso
        ((O.verticalFusion (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
          (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector).product.tmul ξ
          ((SectorObj.space ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).symm (tensorVector η₁ η₂)))) =
      (SectorObj.space ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩).symm
        (tensorVector ((O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ₁ η₁))
          ((O.verticalFusion H' K').iso ((O.verticalFusion H' K').product.tmul ξ₂ η₂))) :=
  (LinearIsometryEquiv.eq_symm_apply _).2 (hΘ ξ₁ ξ₂ ξ η₁ η₂ hξ)

/-- The middle isomorphism of a tensor product of morphisms is a tensor product of the two. -/
theorem isTensorMap_middle (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A₂, B₂, E₂, F₂, K₂⟩)
    (g' : (⟨A', B', E', F', K'⟩ : SectorObj) ⟶ ⟨A₂', B₂', E₂', F₂', K₂'⟩) :
    IsTensorMap ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).iso BiInterval.standard)
      ((DefectObj.tensorProduct ⟨A₂, B₂, E₂⟩ ⟨A₂', B₂', E₂'⟩).iso BiInterval.standard)
      ((SectorHom.upper g).hom BiInterval.standard) ((SectorHom.upper g').hom BiInterval.standard)
      ((SectorHom.upper (SectorObj.tensorMap g g')).hom BiInterval.standard) :=
  (congrArg (fun q : DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩ ⟶
    DefectObj.tensor ⟨A₂, B₂, E₂⟩ ⟨A₂', B₂', E₂'⟩ => IsTensorMap
      ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).iso BiInterval.standard)
      ((DefectObj.tensorProduct ⟨A₂, B₂, E₂⟩ ⟨A₂', B₂', E₂'⟩).iso BiInterval.standard)
      ((upperFunctor.map g).iso.hom BiInterval.standard)
      ((upperFunctor.map g').iso.hom BiInterval.standard) (q.iso.hom BiInterval.standard))
    (SectorObj.upper_tensorMap g g')).mpr
      (DefectObj.isTensorMap_tensorMap _ _ BiInterval.standard)

/-- The operators of the comparisons commute with those of vertical composites and their tensor
product. -/
theorem toCLM_splitVert_natural (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A₂, B₂, D₂, E₂, H₂⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A₂, B₂, E₂, F₂, K₂⟩)
    (f' : (⟨A', B', D', E', H'⟩ : SectorObj) ⟶ ⟨A₂', B₂', D₂', E₂', H₂'⟩)
    (g' : (⟨A', B', E', F', K'⟩ : SectorObj) ⟶ ⟨A₂', B₂', E₂', F₂', K₂'⟩)
    {a : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ⟶ ⟨A₂, B₂, D₂, F₂, O.vertical H₂ K₂⟩}
    (ha : O.IsVerticalValue f g a.toCLM)
    {b : (⟨A', B', D', F', O.vertical H' K'⟩ : SectorObj) ⟶
      ⟨A₂', B₂', D₂', F₂', O.vertical H₂' K₂'⟩}
    (hb : O.IsVerticalValue f' g' b.toCLM)
    {t : O.tensorVertObj H K H' K' ⟶ O.tensorVertObj H₂ K₂ H₂' K₂'}
    (ht : O.IsVerticalValue (SectorObj.tensorMap f f') (SectorObj.tensorMap g g') t.toCLM)
    {Θ} (hΘ : O.IsVerticalSplit H K H' K' Θ) {Θ'} (hΘ' : O.IsVerticalSplit H₂ K₂ H₂' K₂' Θ') :
    Θ' ∘L t.toCLM = (SectorObj.tensorMap a b).toCLM ∘L Θ := by
  have h₁ := SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  exact interchange_natural_over
    (e := (DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).iso BiInterval.standard)
    (U := SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (U' := SectorObj.space ⟨A₂, B₂, D₂, E₂, H₂⟩ ⟨A₂', B₂', D₂', E₂', H₂'⟩)
    (X₁ := H.sector.toBimodule) (X₂ := H'.sector.toBimodule)
    (X := (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector.sector.toBimodule)
    (X₁' := H₂.sector.toBimodule) (X₂' := H₂'.sector.toBimodule)
    (X' := (SectorObj.tensor ⟨A₂, B₂, D₂, E₂, H₂⟩
      ⟨A₂', B₂', D₂', E₂', H₂'⟩).sector.sector.toBimodule)
    (f₁ := f.toCLM) (f₂ := f'.toCLM) (f := (SectorObj.tensorMap f f').toCLM)
    ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).bijective BiInterval.standard)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).isTensorSplit
    (fun x y z =>
      (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).canonicalUnitary_apply
        ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).bijective BiInterval.standard)
        (O.isTensorStandard_tensorStandardIso ⟨A₂, B₂, E₂⟩ ⟨A₂', B₂', E₂'⟩)
        (isTensorMap_middle g g') x y z)
    (fun _ _ hz v => h₁.right_leftFactor hz v) (fun _ _ hz v => h₁.right_rightFactor hz v)
    (SectorObj.exists_tensorMap f f').choose_spec.2.2
    (SectorObj.exists_tensorMap g g').choose_spec.2.2 ha hb ht
    (SectorObj.exists_tensorMap a b).choose_spec.2.2 hΘ hΘ'

/-- Morphisms with the properties of the comparisons and of vertical composites form a square. -/
theorem split_square (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A₂, B₂, D₂, E₂, H₂⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A₂, B₂, E₂, F₂, K₂⟩)
    (f' : (⟨A', B', D', E', H'⟩ : SectorObj) ⟶ ⟨A₂', B₂', D₂', E₂', H₂'⟩)
    (g' : (⟨A', B', E', F', K'⟩ : SectorObj) ⟶ ⟨A₂', B₂', E₂', F₂', K₂'⟩)
    (a : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ⟶ ⟨A₂, B₂, D₂, F₂, O.vertical H₂ K₂⟩)
    (u₁ : upperFunctor.map a = upperFunctor.map f) (l₁ : lowerFunctor.map a = lowerFunctor.map g)
    (v₁ : O.IsVerticalValue f g a.toCLM)
    (b : (⟨A', B', D', F', O.vertical H' K'⟩ : SectorObj) ⟶
      ⟨A₂', B₂', D₂', F₂', O.vertical H₂' K₂'⟩)
    (u₂ : upperFunctor.map b = upperFunctor.map f') (l₂ : lowerFunctor.map b = lowerFunctor.map g')
    (v₂ : O.IsVerticalValue f' g' b.toCLM)
    (t : O.tensorVertObj H K H' K' ⟶ O.tensorVertObj H₂ K₂ H₂' K₂')
    (u : upperFunctor.map t = upperFunctor.map (SectorObj.tensorMap f f'))
    (l : lowerFunctor.map t = lowerFunctor.map (SectorObj.tensorMap g g'))
    (v : O.IsVerticalValue (SectorObj.tensorMap f f') (SectorObj.tensorMap g g') t.toCLM)
    (Θ : O.tensorVertObj H K H' K' ⟶
      SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩)
    (su : upperFunctor.map Θ = 𝟙 _) (sl : lowerFunctor.map Θ = 𝟙 _)
    (hs : O.IsVerticalSplit H K H' K' Θ.toCLM)
    (Θ₂ : O.tensorVertObj H₂ K₂ H₂' K₂' ⟶
      SectorObj.tensor ⟨A₂, B₂, D₂, F₂, O.vertical H₂ K₂⟩ ⟨A₂', B₂', D₂', F₂', O.vertical H₂' K₂'⟩)
    (su₂ : upperFunctor.map Θ₂ = 𝟙 _) (sl₂ : lowerFunctor.map Θ₂ = 𝟙 _)
    (hs₂ : O.IsVerticalSplit H₂ K₂ H₂' K₂' Θ₂.toCLM) :
    Θ ≫ SectorObj.tensorMap a b = t ≫ Θ₂ := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_splitVert_natural f g f' g' v₁ v₂ v hs hs₂).symm
  · exact (upperFunctor.map_comp _ _).trans <| ((congrArg₂ (fun p q => p ≫ q) su
      ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap u₁ u₂))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans <|
      ((congrArg₂ (fun p q => p ≫ q) (u.trans (SectorObj.upper_tensorMap f f')) su₂).symm).trans
        (upperFunctor.map_comp _ _).symm
  · exact (lowerFunctor.map_comp _ _).trans <| ((congrArg₂ (fun p q => p ≫ q) sl
      ((SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap l₁ l₂))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans <|
      ((congrArg₂ (fun p q => p ≫ q) (l.trans (SectorObj.lower_tensorMap g g')) sl₂).symm).trans
        (lowerFunctor.map_comp _ _).symm

/-- **The comparison is natural.** -/
theorem splitVert_natural {H K H' K' H₂ K₂ H₂' K₂' : SectorObj}
    (e : lowerFunctor.obj H = upperFunctor.obj K) (e' : lowerFunctor.obj H' = upperFunctor.obj K')
    (e₂ : lowerFunctor.obj H₂ = upperFunctor.obj K₂)
    (e₂' : lowerFunctor.obj H₂' = upperFunctor.obj K₂') (f : H ⟶ H₂) (g : K ⟶ K₂)
    (f' : H' ⟶ H₂') (g' : K' ⟶ K₂')
    (w : lowerFunctor.map f ≫ eqToHom e₂ = eqToHom e ≫ upperFunctor.map g)
    (w' : lowerFunctor.map f' ≫ eqToHom e₂' = eqToHom e' ≫ upperFunctor.map g')
    (w'' : lowerFunctor.map (SectorObj.tensorMap f f') ≫ eqToHom (tensor_vertComposable e₂ e₂') =
      eqToHom (tensor_vertComposable e e') ≫ upperFunctor.map (SectorObj.tensorMap g g')) :
    O.splitVert e e' ≫ SectorObj.tensorMap (O.vertMap e e₂ f g w) (O.vertMap e' e₂' f' g' w') =
      O.vertMap _ _ (SectorObj.tensorMap f f') (SectorObj.tensorMap g g') w'' ≫
        O.splitVert e₂ e₂' := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  obtain ⟨A₂, B₂, D₂, E₂, H₂⟩ := H₂
  obtain ⟨A₃, B₃, E₃, F₂, K₂⟩ := K₂
  obtain ⟨A₂', B₂', D₂', E₂', H₂'⟩ := H₂'
  obtain ⟨A₃', B₃', E₃', F₂', K₂'⟩ := K₂'
  cases e
  cases e'
  cases e₂
  cases e₂'
  obtain ⟨u₁, l₁, v₁⟩ := O.vertMap_spec f g w
  obtain ⟨u₂, l₂, v₂⟩ := O.vertMap_spec f' g' w'
  obtain ⟨u, l, v⟩ := O.vertMap_spec (SectorObj.tensorMap f f') (SectorObj.tensorMap g g') w''
  obtain ⟨su, sl, hs⟩ := O.splitVert_spec H K H' K'
  obtain ⟨su₂, sl₂, hs₂⟩ := O.splitVert_spec H₂ K₂ H₂' K₂'
  exact O.split_square f g f' g' _ u₁ l₁ v₁ _ u₂ l₂ v₂ _ u l v _ su sl hs _ su₂ sl₂ hs₂

end Operations

end FieldTheoryResults.ConformalNets

/-
Vertical composites of tensor products respect moving brackets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplitValues

/-!
# Vertical composites of tensor products and the reassociation

The composite of two reassociations moves the brackets of a composite of threefold tensor
products: the canonical unitary over the reassociation of the middle defects moves the brackets of
the standard forms.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitVert_assoc`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor productVector)

namespace Operations

variable (O : Operations) {A A' A'' B B' B'' : FiniteNet} {D E G : Defect A B}
  {D' E' G' : Defect A' B'} {D'' E'' G'' : Defect A'' B''} {H : DefectSector D E}
  {K : DefectSector E G} {H' : DefectSector D' E'} {K' : DefectSector E' G'}
  {H'' : DefectSector D'' E''} {K'' : DefectSector E'' G''}

/-- Operators out of the tensor product of a composite of tensor products with a composite are
determined on the products of their generating vectors. -/
theorem ext_vertical_tensor {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {S T : (SectorObj.tensor (O.vertical (H.tensor H') (K.tensor K')).toObj
      (O.vertical H'' K'').toObj).sector.sector.space →L[ℂ] X}
    (h : ∀ (ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule)
      (ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule)
      (ξ₁₂ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
        (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule) η₁ η₂
      (ξ₃ : (O.standard E'').boundedVectors H''.sector.toBimodule) η₃,
      (∀ v, SectorObj.space H.toObj H'.toObj (ξ₁₂.1 v) =
        map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v)) →
      S (productVector (O.vertical (H.tensor H') (K.tensor K')).toObj (O.vertical H'' K'').toObj
          (O.fusedVector (H.tensor H') (K.tensor K') ξ₁₂
            (productVector K.toObj K'.toObj η₁ η₂)) (O.fusedVector H'' K'' ξ₃ η₃)) =
        T (productVector (O.vertical (H.tensor H') (K.tensor K')).toObj (O.vertical H'' K'').toObj
          (O.fusedVector (H.tensor H') (K.tensor K') ξ₁₂
            (productVector K.toObj K'.toObj η₁ η₂)) (O.fusedVector H'' K'' ξ₃ η₃))) : S = T := by
  let u := SectorObj.space (O.vertical (H.tensor H') (K.tensor K')).toObj
    (O.vertical H'' K'').toObj
  refine SectorObj.operator_ext_left u fun z => ?_
  refine ext_verticalFusion_tensor (U₂ := SectorObj.space K.toObj K'.toObj)
    (SectorObj.isTensor H.toObj H'.toObj)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩)
    (O.verticalFusion (H.tensor H') (K.tensor K')) fun ξ₁ ξ₂ ξ₁₂ η₁ η₂ hξ => ?_
  let c := O.verticalFusion H'' K''
  obtain ⟨t, rfl⟩ := c.iso.surjective z
  let ι : c.product.toBimodule.space →L[ℂ]
      (SectorObj.tensor (O.vertical (H.tensor H') (K.tensor K')).toObj
        (O.vertical H'' K'').toObj).sector.sector.space :=
    u.symm.toLinearIsometry.toContinuousLinearMap ∘L
      tensorCLM (O.fusedVector (H.tensor H') (K.tensor K') ξ₁₂
        (productVector K.toObj K'.toObj η₁ η₂)) ∘L c.iso.toLinearIsometry.toContinuousLinearMap
  exact DFunLike.congr_fun (c.product.ext_tmul (A := S ∘L ι) (B := T ∘L ι)
    fun ξ₃ η₃ => h ξ₁ ξ₂ ξ₁₂ η₁ η₂ ξ₃ η₃ hξ) t

/-- Two bounded vectors have a tensor product. -/
theorem exists_tensor_standardVector (ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule)
    (ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule) :
    ∃ ξ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
        (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule,
      ∀ v, SectorObj.space H.toObj H'.toObj (ξ.1 v) =
        map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v) :=
  exists_tensor_boundedVector
    (X₁ := H.sector.toBimodule) (X₂ := H'.sector.toBimodule)
    (X := (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule)
    (U := SectorObj.space H.toObj H'.toObj)
    ((DefectObj.tensorProduct ⟨A, B, E⟩ ⟨A', B', E'⟩).bijective BiInterval.standard)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩).isTensorSplit
    (fun _ _ hz v => (SectorObj.isTensor H.toObj H'.toObj).right_leftFactor hz v)
    (fun _ _ hz v => (SectorObj.isTensor H.toObj H'.toObj).right_rightFactor hz v) ξ₁ ξ₂

/-- The canonical unitary over a reassociation of defects moves the brackets. -/
theorem exists_standard_reassociation (X Y Z : DefectObj) :
    ∃ W : (O.standard (DefectObj.tensor (DefectObj.tensor X Y) Z).defect).space ≃ₗᵢ[ℂ]
        (O.standard (DefectObj.tensor X (DefectObj.tensor Y Z)).defect).space,
      IsCanonicalUnitary (O.standard _) (O.standard _)
          ((DefectObj.reassociation X Y Z).iso.hom BiInterval.standard) W ∧
        ∀ a b d, W ((O.tensorStandardIso (DefectObj.tensor X Y) Z).symm
            (tensorVector ((O.tensorStandardIso X Y).symm (tensorVector a b)) d)) =
          (O.tensorStandardIso X (DefectObj.tensor Y Z)).symm
            (tensorVector a ((O.tensorStandardIso Y Z).symm (tensorVector b d))) := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.standard (DefectObj.tensor (DefectObj.tensor X Y) Z).defect)
    (O.standard (DefectObj.tensor X (DefectObj.tensor Y Z)).defect)
    ((DefectObj.reassociation X Y Z).iso.hom BiInterval.standard)
    ((DefectObj.reassociation X Y Z).iso.bijective _)
  exact ⟨W, hW, fun a b d =>
    (O.isTensorStandard_tensorStandardIso X Y).canonicalUnitary_reassociation
      ((DefectObj.tensorProduct X Y).bijective BiInterval.standard)
      ((DefectObj.tensorProduct (DefectObj.tensor X Y) Z).bijective BiInterval.standard)
      ((DefectObj.tensorProduct Y Z).bijective BiInterval.standard)
      (O.isTensorStandard_tensorStandardIso (DefectObj.tensor X Y) Z)
      (O.isTensorStandard_tensorStandardIso Y Z)
      (O.isTensorStandard_tensorStandardIso X (DefectObj.tensor Y Z))
      (DefectObj.isReassociationMap_reassociation X Y Z BiInterval.standard) hW a b d⟩

/-- A threefold tensor product of bounded vectors, carried along the reassociation, is that with
the brackets moved. -/
theorem exists_reassociated_boundedVector
    {ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule}
    {ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule}
    {ξ₃ : (O.standard E'').boundedVectors H''.sector.toBimodule}
    {ξ₁₂ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
      (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule}
    {ξ : (O.standard (DefectObj.tensor (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩).defect).boundedVectors
      (SectorObj.tensor (SectorObj.tensor H.toObj H'.toObj) H''.toObj).sector.sector.toBimodule}
    (h₁₂ : ∀ v, SectorObj.space H.toObj H'.toObj (ξ₁₂.1 v) =
      map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v))
    (h : ∀ v, SectorObj.space (SectorObj.tensor H.toObj H'.toObj) H''.toObj (ξ.1 v) =
      map ξ₁₂.1 ξ₃.1 (O.tensorStandardIso (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩ v)) :
    ∃ (W : (O.standard (DefectObj.tensor (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
          ⟨A'', B'', E''⟩).defect).space ≃ₗᵢ[ℂ]
        (O.standard (DefectObj.tensor ⟨A, B, E⟩
          (DefectObj.tensor ⟨A', B', E'⟩ ⟨A'', B'', E''⟩)).defect).space)
      (ξ₂₃ : (O.standard (DefectObj.tensor ⟨A', B', E'⟩ ⟨A'', B'', E''⟩).defect).boundedVectors
        (SectorObj.tensor H'.toObj H''.toObj).sector.sector.toBimodule)
      (ξ' : (O.standard (DefectObj.tensor ⟨A, B, E⟩
          (DefectObj.tensor ⟨A', B', E'⟩ ⟨A'', B'', E''⟩)).defect).boundedVectors
        (SectorObj.tensor H.toObj (SectorObj.tensor H'.toObj H''.toObj)).sector.sector.toBimodule),
      IsCanonicalUnitary (O.standard _) (O.standard _)
          ((DefectObj.reassociation ⟨A, B, E⟩ ⟨A', B', E'⟩ ⟨A'', B'', E''⟩).iso.hom
            BiInterval.standard) W ∧
        (∀ v, ξ'.1 (W v) =
          (SectorObj.reassociation H.toObj H'.toObj H''.toObj).toCLM (ξ.1 v)) ∧
        (∀ v, SectorObj.space H.toObj (SectorObj.tensor H'.toObj H''.toObj) (ξ'.1 v) =
          map ξ₁.1 ξ₂₃.1 (O.tensorStandardIso ⟨A, B, E⟩
            (DefectObj.tensor ⟨A', B', E'⟩ ⟨A'', B'', E''⟩) v)) ∧
        ∀ v, SectorObj.space H'.toObj H''.toObj (ξ₂₃.1 v) =
          map ξ₂.1 ξ₃.1 (O.tensorStandardIso ⟨A', B', E'⟩ ⟨A'', B'', E''⟩ v) := by
  refine (O.exists_tensor_standardVector ξ₂ ξ₃).elim fun ξ₂₃ h₂₃ => ?_
  refine (O.exists_standard_reassociation ⟨A, B, E⟩ ⟨A', B', E'⟩ ⟨A'', B'', E''⟩).elim
    fun W hW => ?_
  refine (exists_boundedVector_over
    (X := (SectorObj.tensor (SectorObj.tensor H.toObj H'.toObj)
      H''.toObj).sector.sector.toBimodule)
    (X' := (SectorObj.tensor H.toObj
      (SectorObj.tensor H'.toObj H''.toObj)).sector.sector.toBimodule)
    (f := (SectorObj.reassociation H.toObj H'.toObj H''.toObj).toCLM)
    ((DefectObj.reassociation ⟨A, B, E⟩ ⟨A', B', E'⟩ ⟨A'', B'', E''⟩).iso.bijective
      BiInterval.standard) hW.1.right
    (comm_right_of_lower (δ := DefectObj.reassociation ⟨A, B, E⟩ ⟨A', B', E'⟩ ⟨A'', B'', E''⟩)
      (SectorObj.reassociation H.toObj H'.toObj H''.toObj)
      (SectorObj.lower_reassociation H.toObj H'.toObj H''.toObj)) ξ).elim fun ξ' hξ' => ?_
  exact ⟨W, ξ₂₃, ξ', hW.1, hξ', map_reassociated hW.2
    (SectorObj.reassociation_apply (H := H.toObj) (K := H'.toObj) (L := H''.toObj))
    h₁₂ h₂₃ h hξ', h₂₃⟩

/-- The right side of the law on a fused product of threefold tensor products. -/
theorem verticalSplit_reassociation_right
    {k : (O.vertical ((H.tensor H').tensor H'') ((K.tensor K').tensor K'')).toObj ⟶
      (O.vertical (H.tensor (H'.tensor H'')) (K.tensor (K'.tensor K''))).toObj}
    (hk : O.IsVerticalValue (SectorObj.reassociation H.toObj H'.toObj H''.toObj)
      (SectorObj.reassociation K.toObj K'.toObj K''.toObj) k.toCLM)
    {ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule}
    {ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule}
    {ξ₃ : (O.standard E'').boundedVectors H''.sector.toBimodule}
    {ξ₁₂ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
      (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule}
    {ξ : (O.standard (DefectObj.tensor (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩).defect).boundedVectors
      (SectorObj.tensor (SectorObj.tensor H.toObj H'.toObj) H''.toObj).sector.sector.toBimodule}
    (h₁₂ : ∀ v, SectorObj.space H.toObj H'.toObj (ξ₁₂.1 v) =
      map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v))
    (h : ∀ v, SectorObj.space (SectorObj.tensor H.toObj H'.toObj) H''.toObj (ξ.1 v) =
      map ξ₁₂.1 ξ₃.1 (O.tensorStandardIso (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩ v))
    (η₁ : K.sector.space) (η₂ : K'.sector.space) (η₃ : K''.sector.space) :
    (SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) (O.verticalSplit H' K' H'' K'')).toCLM
        ((O.verticalSplit H K (H'.tensor H'') (K'.tensor K'')).toCLM
          (k.toCLM (O.fusedVector ((H.tensor H').tensor H'') ((K.tensor K').tensor K'') ξ
            (productVector (SectorObj.tensor K.toObj K'.toObj) K''.toObj
              (productVector K.toObj K'.toObj η₁ η₂) η₃)))) =
      productVector (O.vertical H K).toObj
        (SectorObj.tensor (O.vertical H' K').toObj (O.vertical H'' K'').toObj)
        (O.fusedVector H K ξ₁ η₁)
        (productVector (O.vertical H' K').toObj (O.vertical H'' K'').toObj
          (O.fusedVector H' K' ξ₂ η₂) (O.fusedVector H'' K'' ξ₃ η₃)) := by
  obtain ⟨W, ξ₂₃, ξ', hW, hξ', h', h₂₃⟩ := O.exists_reassociated_boundedVector h₁₂ h
  let η₂₃ := productVector K'.toObj K''.toObj η₂ η₃
  have e₁ : k.toCLM (O.fusedVector ((H.tensor H').tensor H'') ((K.tensor K').tensor K'') ξ
        (productVector (SectorObj.tensor K.toObj K'.toObj) K''.toObj
          (productVector K.toObj K'.toObj η₁ η₂) η₃)) =
      O.fusedVector (H.tensor (H'.tensor H'')) (K.tensor (K'.tensor K'')) ξ'
        (productVector K.toObj (SectorObj.tensor K'.toObj K''.toObj) η₁ η₂₃) :=
    (O.verticalValue_apply_over hk (A := (A.tensor A').tensor A'') (B := (B.tensor B').tensor B'')
      (δ := DefectObj.reassociation ⟨A, B, E⟩ ⟨A', B', E'⟩ ⟨A'', B'', E''⟩)
      (SectorObj.upper_reassociation K.toObj K'.toObj K''.toObj) hW hξ' _).trans
      (congrArg (fun η => O.fusedVector (H.tensor (H'.tensor H'')) (K.tensor (K'.tensor K'')) ξ' η)
        (SectorObj.reassociation_apply (H := K.toObj) (K := K'.toObj) (L := K''.toObj) η₁ η₂ η₃))
  have e₂ : (O.verticalSplit H K (H'.tensor H'') (K'.tensor K'')).toCLM
        (O.fusedVector (H.tensor (H'.tensor H'')) (K.tensor (K'.tensor K'')) ξ'
          (productVector K.toObj (SectorObj.tensor K'.toObj K''.toObj) η₁ η₂₃)) =
      productVector (O.vertical H K).toObj (O.vertical (H'.tensor H'') (K'.tensor K'')).toObj
        (O.fusedVector H K ξ₁ η₁) (O.fusedVector (H'.tensor H'') (K'.tensor K'') ξ₂₃ η₂₃) :=
    O.verticalSplit_fusedVector (H := H) (K := K) (H' := H'.tensor H'') (K' := K'.tensor K'')
      h' η₁ η₂₃
  have e₃ := congrArg (productVector (O.vertical H K).toObj
      (SectorObj.tensor (O.vertical H' K').toObj (O.vertical H'' K'').toObj)
      (O.fusedVector H K ξ₁ η₁))
    (O.verticalSplit_fusedVector (H := H') (K := K') (H' := H'') (K' := K'') h₂₃ η₂ η₃)
  rw [e₁, e₂]
  exact (SectorObj.tensorMap_apply (H := (O.vertical H K).toObj)
    (K := (O.vertical (H'.tensor H'') (K'.tensor K'')).toObj) (H' := (O.vertical H K).toObj)
    (K' := SectorObj.tensor (O.vertical H' K').toObj (O.vertical H'' K'').toObj)
    (𝟙 (O.vertical H K).toObj) (O.verticalSplit H' K' H'' K'') (O.fusedVector H K ξ₁ η₁)
    (O.fusedVector (H'.tensor H'') (K'.tensor K'') ξ₂₃ η₂₃)).trans e₃

/-- The outer comparison on a fused product of threefold tensor products. -/
theorem verticalSplit_apply_threefold
    {ξ₁₂ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
      (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule}
    {ξ₃ : (O.standard E'').boundedVectors H''.sector.toBimodule}
    {ξ : (O.standard (DefectObj.tensor (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩).defect).boundedVectors
      (SectorObj.tensor (SectorObj.tensor H.toObj H'.toObj) H''.toObj).sector.sector.toBimodule}
    (h : ∀ v, SectorObj.space (SectorObj.tensor H.toObj H'.toObj) H''.toObj (ξ.1 v) =
      map ξ₁₂.1 ξ₃.1 (O.tensorStandardIso (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩ v))
    (η₁ : K.sector.space) (η₂ : K'.sector.space) (η₃ : K''.sector.space) :
    (O.verticalSplit (H.tensor H') (K.tensor K') H'' K'').toCLM
        (O.fusedVector ((H.tensor H').tensor H'') ((K.tensor K').tensor K'') ξ
          (productVector (SectorObj.tensor K.toObj K'.toObj) K''.toObj
            (productVector K.toObj K'.toObj η₁ η₂) η₃)) =
      productVector (O.vertical (H.tensor H') (K.tensor K')).toObj (O.vertical H'' K'').toObj
        (O.fusedVector (H.tensor H') (K.tensor K') ξ₁₂ (productVector K.toObj K'.toObj η₁ η₂))
        (O.fusedVector H'' K'' ξ₃ η₃) :=
  O.verticalSplit_fusedVector (H := H.tensor H') (K := K.tensor K') (H' := H'') (K' := K'') h _ η₃

/-- The left side of the law on a product of generating vectors. -/
theorem verticalSplit_reassociation_left
    {ξ₁ : (O.standard E).boundedVectors H.sector.toBimodule}
    {ξ₂ : (O.standard E').boundedVectors H'.sector.toBimodule}
    {ξ₁₂ : (O.standard (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect).boundedVectors
      (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule}
    (h₁₂ : ∀ v, SectorObj.space H.toObj H'.toObj (ξ₁₂.1 v) =
      map ξ₁.1 ξ₂.1 (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩ v))
    (ξ₃ : (O.standard E'').boundedVectors H''.sector.toBimodule)
    (η₁ : K.sector.space) (η₂ : K'.sector.space) (η₃ : K''.sector.space) :
    (SectorObj.tensorMap (O.verticalSplit H K H' K') (𝟙 (O.vertical H'' K'').toObj) ≫
        SectorObj.reassociation (O.vertical H K).toObj (O.vertical H' K').toObj
          (O.vertical H'' K'').toObj).toCLM
      (productVector (O.vertical (H.tensor H') (K.tensor K')).toObj (O.vertical H'' K'').toObj
        (O.fusedVector (H.tensor H') (K.tensor K') ξ₁₂ (productVector K.toObj K'.toObj η₁ η₂))
        (O.fusedVector H'' K'' ξ₃ η₃)) =
      productVector (O.vertical H K).toObj
        (SectorObj.tensor (O.vertical H' K').toObj (O.vertical H'' K'').toObj)
        (O.fusedVector H K ξ₁ η₁)
        (productVector (O.vertical H' K').toObj (O.vertical H'' K'').toObj
          (O.fusedVector H' K' ξ₂ η₂) (O.fusedVector H'' K'' ξ₃ η₃)) := by
  let z := O.fusedVector H'' K'' ξ₃ η₃
  refine (congrArg (SectorObj.reassociation (O.vertical H K).toObj (O.vertical H' K').toObj
      (O.vertical H'' K'').toObj).toCLM
    ((SectorObj.tensorMap_apply (H := (O.vertical (H.tensor H') (K.tensor K')).toObj)
      (K := (O.vertical H'' K'').toObj)
      (H' := SectorObj.tensor (O.vertical H K).toObj (O.vertical H' K').toObj)
      (K' := (O.vertical H'' K'').toObj) (O.verticalSplit H K H' K')
      (𝟙 (O.vertical H'' K'').toObj)
      (O.fusedVector (H.tensor H') (K.tensor K') ξ₁₂ (productVector K.toObj K'.toObj η₁ η₂))
      z).trans (congrArg
        (fun t => productVector (SectorObj.tensor (O.vertical H K).toObj (O.vertical H' K').toObj)
          (O.vertical H'' K'').toObj t z)
        (O.verticalSplit_fusedVector (H := H) (K := K) (H' := H') (K' := K') h₁₂ η₁ η₂)))).trans ?_
  exact SectorObj.reassociation_apply (H := (O.vertical H K).toObj)
    (K := (O.vertical H' K').toObj) (L := (O.vertical H'' K'').toObj)
    (O.fusedVector H K ξ₁ η₁) (O.fusedVector H' K' ξ₂ η₂) z

/-- The operators of the law agree. -/
theorem toCLM_verticalSplit_reassociation
    {k : (O.vertical ((H.tensor H').tensor H'') ((K.tensor K').tensor K'')).toObj ⟶
      (O.vertical (H.tensor (H'.tensor H'')) (K.tensor (K'.tensor K''))).toObj}
    (hk : O.IsVerticalValue (SectorObj.reassociation H.toObj H'.toObj H''.toObj)
      (SectorObj.reassociation K.toObj K'.toObj K''.toObj) k.toCLM) :
    (O.verticalSplit (H.tensor H') (K.tensor K') H'' K'' ≫
        SectorObj.tensorMap (O.verticalSplit H K H' K') (𝟙 (O.vertical H'' K'').toObj) ≫
          SectorObj.reassociation (O.vertical H K).toObj (O.vertical H' K').toObj
            (O.vertical H'' K'').toObj).toCLM =
      (k ≫ O.verticalSplit H K (H'.tensor H'') (K'.tensor K'') ≫
        SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) (O.verticalSplit H' K' H'' K'')).toCLM := by
  let L := SectorObj.tensorMap (O.verticalSplit H K H' K') (𝟙 (O.vertical H'' K'').toObj) ≫
    SectorObj.reassociation (O.vertical H K).toObj (O.vertical H' K').toObj
      (O.vertical H'' K'').toObj
  let R := k ≫ O.verticalSplit H K (H'.tensor H'') (K'.tensor K'') ≫
    SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) (O.verticalSplit H' K' H'' K'')
  let s := O.verticalSplit (H.tensor H') (K.tensor K') H'' K''
  have : IsIso s := O.isIso_verticalSplit
  have hs : ∀ x, (inv s).toCLM (s.toCLM x) = x := fun x =>
    congrArg (fun q : (O.vertical ((H.tensor H').tensor H'')
      ((K.tensor K').tensor K'')).toObj ⟶ _ => q.toCLM x) (IsIso.hom_inv_id s)
  have key : L.toCLM = R.toCLM ∘L (inv s).toCLM := by
    refine O.ext_vertical_tensor fun ξ₁ ξ₂ ξ₁₂ η₁ η₂ ξ₃ η₃ h₁₂ => ?_
    obtain ⟨ξ, h⟩ := exists_tensor_boundedVector
      (X₁ := (SectorObj.tensor H.toObj H'.toObj).sector.sector.toBimodule)
      (X₂ := H''.sector.toBimodule)
      (X := (SectorObj.tensor (SectorObj.tensor H.toObj H'.toObj)
        H''.toObj).sector.sector.toBimodule)
      (U := SectorObj.space (SectorObj.tensor H.toObj H'.toObj) H''.toObj)
      ((DefectObj.tensorProduct (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩).bijective BiInterval.standard)
      (O.isTensorStandard_tensorStandardIso (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        ⟨A'', B'', E''⟩).isTensorSplit
      (fun _ _ hz v => (SectorObj.isTensor (SectorObj.tensor H.toObj H'.toObj)
        H''.toObj).right_leftFactor hz v)
      (fun _ _ hz v => (SectorObj.isTensor (SectorObj.tensor H.toObj H'.toObj)
        H''.toObj).right_rightFactor hz v) ξ₁₂ ξ₃
    exact ((O.verticalSplit_reassociation_left h₁₂ ξ₃ η₁ η₂ η₃).trans
      (O.verticalSplit_reassociation_right hk h₁₂ h η₁ η₂ η₃).symm).trans
        ((congrArg R.toCLM (hs _)).symm.trans (congrArg (fun v => R.toCLM ((inv s).toCLM v))
          (O.verticalSplit_apply_threefold h η₁ η₂ η₃)))
  exact ContinuousLinearMap.ext fun x =>
    (DFunLike.congr_fun key (s.toCLM x)).trans (congrArg R.toCLM (hs x))

/-- **The comparison commutes with moving brackets.** -/
theorem verticalSplit_reassociation
    {k : (O.vertical ((H.tensor H').tensor H'') ((K.tensor K').tensor K'')).toObj ⟶
      (O.vertical (H.tensor (H'.tensor H'')) (K.tensor (K'.tensor K''))).toObj}
    (hk : O.IsVerticalValue (SectorObj.reassociation H.toObj H'.toObj H''.toObj)
      (SectorObj.reassociation K.toObj K'.toObj K''.toObj) k.toCLM)
    (hu : upperFunctor.map k =
      upperFunctor.map (SectorObj.reassociation H.toObj H'.toObj H''.toObj))
    (hl : lowerFunctor.map k =
      lowerFunctor.map (SectorObj.reassociation K.toObj K'.toObj K''.toObj)) :
    O.verticalSplit (H.tensor H') (K.tensor K') H'' K'' ≫
        SectorObj.tensorMap (O.verticalSplit H K H' K') (𝟙 (O.vertical H'' K'').toObj) ≫
          SectorObj.reassociation (O.vertical H K).toObj (O.vertical H' K').toObj
            (O.vertical H'' K'').toObj =
      k ≫ O.verticalSplit H K (H'.tensor H'') (K'.tensor K'') ≫
        SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) (O.verticalSplit H' K' H'' K'') := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_verticalSplit_reassociation hk)
  · let χ := DefectObj.reassociation ⟨A, B, D⟩ ⟨A', B', D'⟩ ⟨A'', B'', D''⟩
    have h₁ : upperFunctor.map (SectorObj.tensorMap (O.verticalSplit H K H' K')
          (𝟙 (O.vertical H'' K'').toObj)) =
        𝟙 (DefectObj.tensor (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩) ⟨A'', B'', D''⟩) :=
      (SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap O.upper_verticalSplit
        (upperFunctor.map_id (O.vertical H'' K'').toObj)).trans (DefectObj.tensorMap_id _ _))
    have h₂ : upperFunctor.map (SectorObj.tensorMap (𝟙 (O.vertical H K).toObj)
          (O.verticalSplit H' K' H'' K'')) =
        𝟙 (DefectObj.tensor ⟨A, B, D⟩ (DefectObj.tensor ⟨A', B', D'⟩ ⟨A'', B'', D''⟩)) :=
      (SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap
        (upperFunctor.map_id (O.vertical H K).toObj) O.upper_verticalSplit).trans
          (DefectObj.tensorMap_id _ _))
    have h₀ : upperFunctor.map k = χ := hu.trans (SectorObj.upper_reassociation _ _ _)
    refine (map_comp₃_eq upperFunctor O.upper_verticalSplit h₁
      (SectorObj.upper_reassociation _ _ _)).trans (Eq.trans ?_
        (map_comp₃_eq upperFunctor h₀ O.upper_verticalSplit h₂).symm)
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((congrArg (χ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm
  · let χ := DefectObj.reassociation ⟨A, B, G⟩ ⟨A', B', G'⟩ ⟨A'', B'', G''⟩
    have h₁ : lowerFunctor.map (SectorObj.tensorMap (O.verticalSplit H K H' K')
          (𝟙 (O.vertical H'' K'').toObj)) =
        𝟙 (DefectObj.tensor (DefectObj.tensor ⟨A, B, G⟩ ⟨A', B', G'⟩) ⟨A'', B'', G''⟩) :=
      (SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap O.lower_verticalSplit
        (lowerFunctor.map_id (O.vertical H'' K'').toObj)).trans (DefectObj.tensorMap_id _ _))
    have h₂ : lowerFunctor.map (SectorObj.tensorMap (𝟙 (O.vertical H K).toObj)
          (O.verticalSplit H' K' H'' K'')) =
        𝟙 (DefectObj.tensor ⟨A, B, G⟩ (DefectObj.tensor ⟨A', B', G'⟩ ⟨A'', B'', G''⟩)) :=
      (SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap
        (lowerFunctor.map_id (O.vertical H K).toObj) O.lower_verticalSplit).trans
          (DefectObj.tensorMap_id _ _))
    have h₀ : lowerFunctor.map k = χ := hl.trans (SectorObj.lower_reassociation _ _ _)
    refine (map_comp₃_eq lowerFunctor O.lower_verticalSplit h₁
      (SectorObj.lower_reassociation _ _ _)).trans (Eq.trans ?_
        (map_comp₃_eq lowerFunctor h₀ O.lower_verticalSplit h₂).symm)
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((congrArg (χ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm

/-- **The comparison commutes with moving brackets.** -/
theorem splitVert_assoc {H K H' K' H'' K'' : SectorObj}
    (e : lowerFunctor.obj H = upperFunctor.obj K) (e' : lowerFunctor.obj H' = upperFunctor.obj K')
    (e'' : lowerFunctor.obj H'' = upperFunctor.obj K'')
    (w : lowerFunctor.map (SectorObj.reassociation H H' H'') ≫
        eqToHom (tensor_vertComposable e (tensor_vertComposable e' e'')) =
      eqToHom (tensor_vertComposable (tensor_vertComposable e e') e'') ≫
        upperFunctor.map (SectorObj.reassociation K K' K'')) :
    O.splitVert (tensor_vertComposable e e') e'' ≫
        SectorObj.tensorMap (O.splitVert e e') (𝟙 (O.vertObj e'')) ≫
          SectorObj.reassociation (O.vertObj e) (O.vertObj e') (O.vertObj e'') =
      O.vertMap _ _ (SectorObj.reassociation H H' H'') (SectorObj.reassociation K K' K'') w ≫
        O.splitVert e (tensor_vertComposable e' e'') ≫
          SectorObj.tensorMap (𝟙 (O.vertObj e)) (O.splitVert e' e'') := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, G, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', G', K'⟩ := K'
  obtain ⟨A'', B'', D'', E'', H''⟩ := H''
  obtain ⟨A₀'', B₀'', E₀'', G'', K''⟩ := K''
  cases e; cases e'; cases e''
  have h := O.vertMap_spec (A := (A.tensor A').tensor A'') (B := (B.tensor B').tensor B'')
    (A' := A.tensor (A'.tensor A'')) (B' := B.tensor (B'.tensor B''))
    (H := (H.tensor H').tensor H'') (K := (K.tensor K').tensor K'')
    (H' := H.tensor (H'.tensor H'')) (K' := K.tensor (K'.tensor K''))
    (SectorObj.reassociation H.toObj H'.toObj H''.toObj)
    (SectorObj.reassociation K.toObj K'.toObj K''.toObj) w
  have h' := O.verticalSplit_reassociation h.2.2 h.1 h.2.1
  exact h'

end Operations

end FieldTheoryResults.ConformalNets

/-
Positive presentations of tensor products, for splittings through gap units.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapSplitting
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.PositivePresentation

/-!
# Presentations split through gap units

The comparison of the horizontal identity makes the standard form of the identity defect of a
tensor product of nets a tensor product of standard forms, and on it the gap unit of the tensor
product is the tensor product of the gap units. So presentations that are positive for the left gap
units are multiplicative for the splitting through them.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_isTensorStandard_gapSplitting`: gap units of tensor
  products read on standard forms.
* `FieldTheoryResults.ConformalNets.Choices.isHorizontalInterchange_presentation`: the presentations are
  multiplicative.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable (O : Operations) (U : ∀ N : FiniteNet,
  (O.middle N).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity N)).sector.space)

/-- The standard form of the identity defect of a tensor product of nets is a tensor product of
standard forms on which the gap unit is the tensor product of the gap units. -/
theorem exists_isTensorStandard_gapSplitting (N N' : FiniteNet) :
    ∃ w₀ : (O.standard (Defect.identity (N.tensor N'))).space ≃ₗᵢ[ℂ]
        HilbertTensor (O.standard (Defect.identity N)).space
          (O.standard (Defect.identity N')).space,
      IsTensorStandard (S := O.standard (Defect.identity (N.tensor N')))
          ((N.tensorProduct N').iso BiInterval.standard.oriented) w₀ ∧
        ∀ v, w₀ (O.middleRead (N.tensor N') (U (N.tensor N')) v) =
          map ((O.middleRead N (U N)).toContinuousLinearEquiv :
              (O.middle N).space →L[ℂ] (O.standard (Defect.identity N)).space)
            ((O.middleRead N' (U N')).toContinuousLinearEquiv :
              (O.middle N').space →L[ℂ] (O.standard (Defect.identity N')).space)
            (O.gapSplitting U N N' v) := by
  let X := identityFunctor.obj N
  let Y := identityFunctor.obj N'
  let Z := identityFunctor.obj (N.tensor N')
  obtain ⟨K, hK, hKv⟩ :=
    (O.isVacuumMap_vacuumFunctor (identityComparison N N')).exists_isCanonicalUnitary
  obtain ⟨t₁, t₂, t₃⟩ := O.isTensorStandard_tensorStandardIso X Y
  let w₀ := K.symm.trans (O.tensorStandardIso X Y)
  have hl : ∀ u' z, (identityComparison N N').iso.hom BiInterval.standard u' = z → ∀ v,
      K.symm ((O.standard Z.defect).rep z v) =
        (O.standard (DefectObj.tensor X Y).defect).rep u' (K.symm v) := fun u' z h v => by
    refine K.injective ((K.apply_symm_apply _).trans (Eq.trans ?_ (hK.1 u' _).symm))
    exact (congrArg (fun a => (O.standard Z.defect).rep z a) (K.apply_symm_apply v).symm).trans
      (congrArg (fun a => (O.standard Z.defect).rep a (K (K.symm v))) h.symm)
  have hr : ∀ u' z, (identityComparison N N').iso.hom BiInterval.standard u' = z → ∀ v,
      K.symm (((O.standard Z.defect).right z).unop v) =
        ((O.standard (DefectObj.tensor X Y).defect).right u').unop (K.symm v) := fun u' z h v => by
    refine K.injective ((K.apply_symm_apply _).trans (Eq.trans ?_ (hK.right u' _).symm))
    exact (congrArg (fun a => ((O.standard Z.defect).right z).unop a)
      (K.apply_symm_apply v).symm).trans
      (congrArg (fun a => ((O.standard Z.defect).right a).unop (K (K.symm v))) h.symm)
  refine ⟨w₀, ⟨fun z x hz => ?_, fun z y hz => ?_, fun a ha b hb => ?_⟩, fun v => ?_⟩
  · obtain ⟨u', hu', h⟩ := exists_identityComparison_left N N' BiInterval.standard z x hz
    exact ⟨fun v => (congrArg (O.tensorStandardIso X Y) (hl u' z h v)).trans
        ((t₁ u' x hu').1 _),
      fun v => (congrArg (O.tensorStandardIso X Y) (hr u' z h v)).trans ((t₁ u' x hu').2 _)⟩
  · obtain ⟨u', hu', h⟩ := exists_identityComparison_right N N' BiInterval.standard z y hz
    exact ⟨fun v => (congrArg (O.tensorStandardIso X Y) (hl u' z h v)).trans
        ((t₂ u' y hu').1 _),
      fun v => (congrArg (O.tensorStandardIso X Y) (hr u' z h v)).trans ((t₂ u' y hu').2 _)⟩
  · exact (hK.2 _).1 (t₃ a ha b hb)
  · refine DFunLike.congr_fun (SectorObj.operator_ext (O.gapSplitting U N N')
      (S := w₀.toLinearIsometry.toContinuousLinearMap ∘L
        (O.middleRead (N.tensor N') (U (N.tensor N'))).toLinearIsometry.toContinuousLinearMap)
      (T := map _ _ ∘L (O.gapSplitting U N N').toLinearIsometry.toContinuousLinearMap)
      fun a b => ?_) v
    show w₀ ((O.vacuumIso Z.defect).symm
        (U (N.tensor N') ((O.gapSplitting U N N').symm (tensorVector a b)))) =
      map _ _ (O.gapSplitting U N N' ((O.gapSplitting U N N').symm (tensorVector a b)))
    rw [LinearIsometryEquiv.apply_symm_apply]
    refine Eq.trans ?_ (map_tensorVector _ _ _ _).symm
    have h := (congrArg (fun t => (O.vacuumComparison X Y).toCLM ((SectorObj.space
        (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)).symm t))
        (congrArg₂ tensorVector ((O.vacuumIso X.defect).apply_symm_apply (U N a))
          ((O.vacuumIso Y.defect).apply_symm_apply (U N' b)))).symm.trans
      (O.vacuumComparison_apply _ _)
    refine (congrArg (fun t => w₀ ((O.vacuumIso Z.defect).symm t))
      ((O.gapSplitting_spec U N N' a b).trans
        ((congrArg (O.vacuumFunctor.map (identityComparison N N')).toCLM h).trans
          (hKv _)))).trans ?_
    exact (congrArg w₀ ((O.vacuumIso Z.defect).symm_apply_apply _)).trans
      ((congrArg (O.tensorStandardIso X Y) (K.symm_apply_apply _)).trans
        ((O.tensorStandardIso X Y).apply_symm_apply _))

end Operations

namespace Choices

variable (C : Choices)

/-- **Presentations positive for the left gap units are multiplicative** for the splittings
through them. -/
theorem isHorizontalInterchange_presentation {A A' B B' F F' : FiniteNet} {D : Defect A B}
    {D' : Defect A' B'} {E : Defect B F} {E' : Defect B' F'}
    (hB : C.op.IsRealUnit B (C.leftGapUnit B)) (hB' : C.op.IsRealUnit B' (C.leftGapUnit B'))
    (h₁ : C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    (h₂ : C.op.IsPositive (C.leftGapUnit B') (C.presentation D' E'))
    (h : C.op.IsPositive (C.leftGapUnit (B.tensor B'))
      (C.presentation (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, F, E⟩ ⟨B', F', E'⟩).defect)) :
    IsHorizontalInterchange (C.presentation D E) (C.presentation D' E')
      (C.presentation (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, F, E⟩ ⟨B', F', E'⟩).defect)
      (C.middleSplitting.iso B B') (C.op.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (C.op.vacuumTensorSpace ⟨B, F, E⟩ ⟨B', F', E'⟩)
      (C.op.vacuumTensorSpace ⟨A, F, C.op.comp D E⟩ ⟨A', F', C.op.comp D' E'⟩)
      (C.op.vacuumFunctor.map (C.op.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, F, E⟩)
        (X' := ⟨A', B', D'⟩) (Y' := ⟨B', F', E'⟩) rfl rfl)).toCLM := by
  obtain ⟨w₀, hw₀, hM⟩ := C.op.exists_isTensorStandard_gapSplitting C.leftGapUnit B B'
  exact Operations.IsPositive.isHorizontalInterchange (M := C.middleSplitting) hB hB'
    ((B.tensorProduct B').bijective BiInterval.standard.oriented) hw₀ hM h₁ h₂ h

end Choices

end FieldTheoryResults.ConformalNets

import Canon.Bridge.Proofs.InfinityCat.LinearTransform.UnitTensor
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctor
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable

/-!
# Free linear functors: colimits and the value at the unit

The functor `a ↦ g a ⊗ c` underlying a free linear functor preserves small colimits when `g` does
and the tensor product of the target does in each variable, and it carries a unit to `c`.

## Main results

* `InfinityCat.IsLinearFunctor.preservesSmallColimits_free`
* `InfinityCat.IsMonoidalProduct.nonempty_iso_free_unit`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {g : A ⟶ C}
  {T₂ : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
    (deltaUnderlying 1 qC : SSet.{u})}
  {c : (deltaUnderlying 1 qC : SSet.{u}) _⦋0⦌}

open leftModuleOfFunctor in
/-- **Free linear functors preserve small colimits.** -/
theorem IsLinearFunctor.preservesSmallColimits_free (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hg : IsMonoidalFunctor p qC g)
    {F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qC g}
    (hF : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) F)
    [Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    (hU : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) →
      HasColimitsOfShape K (deltaUnderlying 1 qC : SSet.{u}))
    (hg₁ : SSet.PreservesSmallColimits.{w} (fibreMap g hg.1 (NDelta.corolla 1)))
    (hc : PreservesColimitsInEachVariable.{w} T₂)
    (hFc : AreNaturallyEquivalent (hF.underlying ≫ fibreSource hg.1 0)
      (lift (fibreSource (IsMonoidalFunctor.id p).1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1))
        (SSet.const c) ≫ T₂)) :
    SSet.PreservesSmallColimits.{w} hF.underlying := by
  have := quasicategory_nDelta_one.{u}
  have hid := IsMonoidalFunctor.id p
  have := hp.isCoCartesianFibration.1
  have := (hid.isLeftTensored_module hp hp).isCoCartesianFibration.1
  have := (hg.isLeftTensored_module hp hqC).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := hqC.isCoCartesianFibration.1
  have : Quasicategory (fibre qC (NDelta.pt.{u} fun _ : Fin 1 => ⦋0 + 1⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hS : IsEquivalence (fibreSource hid.1 0 :
      (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⟶ deltaUnderlying 1 p) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hp hid)
  have hS' : IsEquivalence (fibreSource hg.1 0 :
      (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) ⟶ deltaUnderlying 1 qC) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  refine preservesSmallColimits_of_comp_isEquivalence hS'
    (preservesSmallColimits_of_areNaturallyEquivalent hU ?_ hFc.symm)
  have e : lift (fibreSource hid.1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1)) (SSet.const c) ≫ T₂ =
      fibreSource hid.1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1) ≫
        lift (𝟙 _) (SSet.const c) ≫ T₂ := by
    erw [← Category.assoc, comp_lift_assoc, comp_const, Category.comp_id]
  refine (congrArg (fun m => SSet.PreservesSmallColimits.{w} m) e).mpr ?_
  exact PresentableObj.preservesSmallColimits_comp hS.preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp hg₁ (hc.1 c))

/-- **The value at the unit.**  The tensor product of a unit with `c` is equivalent to `c`. -/
theorem IsMonoidalProduct.areEquivalentMaps_unit_const (hT₂ : IsMonoidalProduct qC T₂)
    {U : (fibre qC (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 qC : SSet.{u})}
    (hU : IsAssociatedFunctor qC (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (z : (fibre qC (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) :
    AreEquivalentMaps
      (lift (SSet.const (X := (Δ[0] : SSet.{u})) (U.app _ z)) (SSet.const c) ≫ T₂)
      (SSet.const c) := by
  have h := (hT₂.areEquivalentMaps_unit_left hU (SSet.const z)).precomp
    (SSet.const (X := (Δ[0] : SSet.{u})) c)
  refine (AreEquivalentMaps.of_eq ?_).trans (h.trans (.of_eq (Category.comp_id _)))
  rw [const_comp z U, ← Category.assoc, comp_lift, comp_const, Category.comp_id]

end InfinityCat

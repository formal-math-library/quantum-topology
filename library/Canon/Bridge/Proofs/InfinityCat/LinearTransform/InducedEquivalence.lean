import Canon.Bridge.Proofs.InfinityCat.LinearTransform.AdjunctionOfDualisables
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.InfinityCat.InducedModuleMap

/-!
# Tensored infinity-categories of equivalent monoidal functors

A monoidal functor under `A` that is an equivalence of underlying infinity-categories induces a
linear functor of tensored infinity-categories that is an equivalence of underlying
infinity-categories: on the fibres over `[0]` the marked sources are equivalences.

## Main results

* `InfinityCat.IsInducedModuleMap.exists_of_monoidalFunctor`: the induced map, which is linear.
* `InfinityCat.IsInducedModuleMap.isEquivalence_underlying`: it is an equivalence if `v` is.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A C C' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qC' : C' ⟶ NDelta.{u} 1} {g : A ⟶ C} {g' : A ⟶ C'} {v : C ⟶ C'}

open leftModuleOfFunctor in
/-- A monoidal functor under `A` induces a linear functor. -/
theorem IsInducedModuleMap.exists_of_monoidalFunctor (hp : IsCoCartesianFibration p)
    (hqC : IsCoCartesianFibration qC) (hqC' : IsCoCartesianFibration qC')
    (hg : IsMonoidalFunctor p qC g) (hv : IsMonoidalFunctor qC qC' v) (hgv : g ≫ v = g') :
    ∃ S, IsInducedModuleMap qC qC' g g' v S ∧
      IsLinearFunctor p (toAlgebra qC g) (toAlgebra qC' g') S := by
  subst hgv
  obtain ⟨S, hS₁, hS₂⟩ := hv.exists_moduleMap g
  exact ⟨S, ⟨hS₁, hS₂⟩,
    IsMonoidalFunctor.isLinearFunctor_moduleMap hS₁ hS₂ hv hg hp hqC hqC'⟩

open leftModuleOfFunctor in
/-- The linear functor induced by a monoidal functor that is an equivalence of underlying
infinity-categories is one. -/
theorem IsInducedModuleMap.isEquivalence_underlying (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hqC' : IsDeltaMonoidal 1 qC') (hg : IsMonoidalFunctor p qC g)
    (hv : IsMonoidalFunctor qC qC' v) (hgv : g ≫ v = g')
    {S : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qC' g'}
    (hS : IsInducedModuleMap qC qC' g g' v S)
    (hSl : IsLinearFunctor p (toAlgebra qC g) (toAlgebra qC' g') S)
    (he : IsEquivalence (fibreMap v hv.1 (NDelta.corolla 1))) :
    IsEquivalence hSl.underlying := by
  subst hgv
  have hg' : IsMonoidalFunctor p qC' (g ≫ v) :=
    ⟨hg.comp_proj hv, fun e he => hv.2 _ (hg.2 e he)⟩
  have := quasicategory_nDelta_one.{u}
  have := hqC.isCoCartesianFibration.1
  have := hqC'.isCoCartesianFibration.1
  have := (hg.isLeftTensored_module hp hqC).isCoCartesianFibration.1
  have := (hg'.isLeftTensored_module hp hqC').isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC' (g ≫ v)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC' (NDelta.corolla.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  have hC₀ : IsEquivalence (fibreSource hg.1 0 :
      (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) ⟶ fibre qC (NDelta.corolla 1)) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  have hC₁ : IsEquivalence (fibreSource hg'.1 0 :
      (tensoredUnderlying p (toAlgebra qC' (g ≫ v)) : SSet.{u}) ⟶ fibre qC' (NDelta.corolla 1)) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqC' hg')
  refine hC₁.of_comp_right ?_
  rw [IsMonoidalFunctor.underlying_moduleMap_fibreSource hS.2 hv hg hSl]
  exact hC₀.comp_isEquivalence he

end InfinityCat

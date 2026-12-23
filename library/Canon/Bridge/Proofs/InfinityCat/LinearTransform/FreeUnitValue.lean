import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctorValues
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeRankOne
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The value of a free linear functor at the unit

A linear functor out of `A`, tensored over itself, with values `a ↦ g a ⊗ c` sends a unit object to
an object equivalent to the one of which `c` is the underlying object (Lurie, *Higher algebra*,
Corollary 4.2.4.8).

## Main results

* `InfinityCat.IsMonoidalFunctor.exists_invertibleEdge_free_unit`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.IsMonoidalFunctor

variable {A C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {g : A ⟶ C}

open leftModuleOfFunctor in
/-- The underlying object of the value at the unit of the functor free at `c` is `c`. -/
theorem areEquivalentMaps_free_unit (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g)
    {U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1)
    {T₂ : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
      (deltaUnderlying 1 qC : SSet.{u})} (hT₂ : IsMonoidalProduct qC T₂)
    {F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qC g}
    (hF : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) F)
    {c : (deltaUnderlying 1 qC : SSet.{u}) _⦋0⦌}
    (hFc : AreNaturallyEquivalent (hF.underlying ≫ fibreSource hg.1 0)
      (lift (fibreSource (IsMonoidalFunctor.id p).1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1))
        (SSet.const c) ≫ T₂)) :
    AreEquivalentMaps
      ((SSet.const (X := (Δ[0] : SSet.{u})) u₀) ≫ hF.underlying ≫ fibreSource hg.1 0)
      (SSet.const c) := by
  have := quasicategory_nDelta_one.{u}
  have := hqC.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 qC : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.pt.{u} fun _ : Fin 1 => ⦋0 + 1⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  obtain ⟨UC, hUC⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    hqC.isCoCartesianFibration (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  refine (hFc.areEquivalentMaps.precomp _).trans ?_
  refine AreEquivalentMaps.trans ?_
    (hT₂.areEquivalentMaps_unit_const (c := c) hUC ((fibreMap g hg.1 _).app _ y))
  erw [comp_lift_assoc, comp_const]
  refine AreEquivalentMaps.postcomp
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_) T₂
  · erw [lift_fst, lift_fst]
    refine AreEquivalentMaps.trans ?_ ((hg.areEquivalentMaps_unit hqC hU hUC).precomp
      (SSet.const (X := (Δ[0] : SSet.{u})) y) |>.trans (.of_eq ?_))
    · refine .of_eq ?_
      erw [← Category.assoc, const_comp, ← Category.assoc, const_comp, const_comp, const_comp]
      exact congrArg (fun z => SSet.const ((fibreMap g hg.1 (NDelta.corolla 1)).app _ z))
        (Subtype.ext hu)
    · erw [← Category.assoc, const_comp, const_comp]
  · exact .of_eq (by simp)

open leftModuleOfFunctor in
/-- **The value at the unit of the functor free at `c` is `c`.** -/
theorem exists_invertibleEdge_free_unit (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g)
    {U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1)
    {T₂ : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
      (deltaUnderlying 1 qC : SSet.{u})} (hT₂ : IsMonoidalProduct qC T₂)
    {F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qC g}
    (hF : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) F)
    {m : (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) _⦋0⦌}
    (hFm : AreNaturallyEquivalent (hF.underlying ≫ fibreSource hg.1 0)
      (lift (fibreSource (IsMonoidalFunctor.id p).1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1))
        (SSet.const ((fibreSource hg.1 0).app _ m)) ≫ T₂)) :
    ∃ e : Edge (hF.underlying.app _ u₀) m, IsInvertibleEdge e := by
  have := quasicategory_nDelta_one.{u}
  have hN := hg.isLeftTensored_module hp hqC
  have := hN.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := hqC.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 qC : SSet.{u}) := quasicategory_fibre _ _
  let S := fibreSource hg.1 0
  have hval := hg.areEquivalentMaps_free_unit hp hqC hU hu hT₂ hF hFm
  have hS : IsEquivalence S := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  obtain ⟨i, hi⟩ := (areNaturallyEquivalent_of_areEquivalentMaps hval).exists_edge
    (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨j, hj⟩ :=
    exists_edge_homMk_map_eq S (isFullyFaithful_iff.1 hS.isFullyFaithful_mapSpace _ _)
    (x := hF.underlying.app _ u₀) (y := m)
    (i.ofEq (congrArg (fun z => S.app _ (hF.underlying.app _ z)) (const_app_vertex u₀ _))
      (const_app_vertex (S.app _ m) _))
  refine ⟨j, hS.isInvertibleEdge_of_map j ((isInvertibleEdge_iff_isIso_class _).2 ?_)⟩
  rw [hj]
  exact (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq (f := i) rfl hi)

end InfinityCat.IsMonoidalFunctor

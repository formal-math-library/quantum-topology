import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedEquivalence
import Canon.Lemmas.InfinityCat.LinearTransform.Inverse
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules

/-!
# Equivalent infinity-categories as the same module

A monoidal infinity-category `C` with a monoidal functor from `A` is a left module over `A`.  If
`C` and `C'` are equivalent under `A`, then they are the same module.

## Main results

* `InfinityCat.IsModuleCategory.of_isEquivalence_fibreMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet

namespace InfinityCat

variable {A C C' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qC' : C' ⟶ NDelta.{u} 1} {g : A ⟶ C} {g' : A ⟶ C'} {v : C ⟶ C'}
  {χ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u}}

open leftModuleOfFunctor in
/-- **Equivalent monoidal infinity-categories under `A` are the same left module over `A`.** -/
theorem IsModuleCategory.of_isEquivalence_fibreMap
    (h : IsModuleCategory χ p (toAlgebra qC' g')) (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hqC' : IsDeltaMonoidal 1 qC') (hg : IsMonoidalFunctor p qC g)
    (hv : IsMonoidalFunctor qC qC' v) (hgv : g ≫ v = g')
    (he : IsEquivalence (fibreMap v hv.1 (NDelta.corolla 1))) :
    IsModuleCategory χ p (toAlgebra qC g) := by
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  obtain ⟨S, hS, hSl⟩ := IsInducedModuleMap.exists_of_monoidalFunctor hp.isCoCartesianFibration
    hqC.isCoCartesianFibration hqC'.isCoCartesianFibration hg hv hgv
  have hN := hg.isLeftTensored_module hp hqC
  obtain ⟨G, hG, -, -, hGe, -⟩ := hSl.exists_linear_inverse hN h.1
    (hS.isEquivalence_underlying hp hqC hqC' hg hv hgv hSl he)
  have hG' : G ≫ toAlgebra qC g ≫ p = toAlgebra qC' g' ≫ p := by rw [← Category.assoc, hG.1]
  refine ⟨hN, (h.2.iff_exists_isEquivalenceOver (isCoCartesianFibration_catElementsProj _)).2
    ⟨G, 𝟙 A, (hG.isEquivalence h.1 hN hGe).isEquivalenceOver h.1.isCoCartesianFibration
      hN.isCoCartesianFibration hG', CatTransfer.isEquivalenceOver_refl _, ?_⟩⟩
  rw [hG.1, Category.comp_id]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

end InfinityCat

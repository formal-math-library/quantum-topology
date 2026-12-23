import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.InfinityCat.PresentableTensorProduct
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction

/-!
# Tensor products from universal maps of two variables

A map of two variables through which all maps preserving colimits in each variable factor
uniquely exhibits a tensor product of presentable infinity-categories.

## Main results

* `InfinityCat.isPresentableTensorProduct_of_universal`
* `InfinityCat.HasUniversalBilinearMaps.exists_isPresentableTensorProduct`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

/-- A map of two variables through which all maps preserving colimits in each variable factor
uniquely exhibits a tensor product. -/
theorem isPresentableTensorProduct_of_universal {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (T : PresentableObj.{w, u}) (b : C ⊗ D ⟶ T.carrier)
    (hb : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence b (cocontinuousMaps.{w} T.carrier E)
          (separatelyCocontinuousMaps.{w} C D E)) :
    IsPresentableTensorProduct.{w} b := by
  have hT := T.hasColimitsOfShape
  refine ⟨⟨inferInstance, T.isPresentable⟩, ?_, fun E hEq hE => ?_⟩
  · obtain ⟨R, hR, -⟩ := hb T.carrier hT
    let v := SSet.diagramVertex (𝟙 T.carrier)
    have hv : v ∈ cocontinuousMaps.{w} T.carrier T.carrier := by
      change PreservesSmallColimits.{w} (homOfVertex v)
      rw [SSet.homOfVertex_diagramVertex_eq]
      exact PresentableObj.preservesSmallColimits_id _
    have h : ((pre b).app T.carrier).app _ v ∈
        separatelyCocontinuousMaps.{w} C D T.carrier := by
      refine (vertex_mem_fullSubcomplex_iff _).1 ?_
      have e := congrArg (fun f => f.app _ (⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩ :
        (fullSubcomplex _ (cocontinuousMaps.{w} T.carrier T.carrier) : SSet.{u}) _⦋0⦌)) hR
      exact e ▸ (R.app _ _).2
    simp only [separatelyCocontinuousMaps, Set.mem_ofPred_eq, homOfVertex_pre_app_vertex, v,
      SSet.homOfVertex_diagramVertex_eq, Category.comp_id] at h
    exact h
  · rw [biCocontinuousFunctors_eq, cocontinuousFunctors_eq]
    exact hb E fun K hK => hE.hasColimitsOfShape hK

/-- A universal map of two variables exhibits a tensor product. -/
theorem HasUniversalBilinearMaps.exists_isPresentableTensorProduct
    (hB : HasUniversalBilinearMaps.{w, u}) {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D) :
    ∃ (T : SSet.{u}) (P : C ⊗ D ⟶ T), IsPresentableTensorProduct.{w} P := by
  obtain ⟨T, b, hb⟩ := hB ⟨C, inferInstance, hC⟩ ⟨D, inferInstance, hD⟩
  exact ⟨T.carrier, b, isPresentableTensorProduct_of_universal T b hb⟩

end InfinityCat

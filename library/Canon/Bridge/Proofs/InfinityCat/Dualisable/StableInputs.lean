import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.TensorExists
import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousStable
import Canon.Lemmas.InfinityCat.Proofs.TensorStableLocal

/-!
# Tensor products and functor categories of presentable stable infinity-categories

Presentable stable infinity-categories have tensor products, the tensor product of presentable
ones being stable, and the colimit-preserving functors between two of them form a presentable
stable infinity-category.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 and 4.8.2.18, Proposition 1.1.3.1.

## Main results

* `InfinityCat.exists_isStableTensorProduct`
* `InfinityCat.isPresentable_and_isStableCategory_cocontinuousMaps`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- **Presentable stable infinity-categories have tensor products.** -/
theorem exists_isStableTensorProduct {B D : SSet.{w + 1}} [Quasicategory B] [Quasicategory D]
    (hB : IsPresentable.{w} B) (hD : IsPresentable.{w} D) (hDs : SSet.IsStableCategory D) :
    ∃ (T : SSet.{w + 1}) (P : B ⊗ D ⟶ T), IsStableTensorProduct.{w} P := by
  obtain ⟨T, P, hP⟩ := hasUniversalBilinearMaps.{w, w + 1}.exists_isPresentableTensorProduct hB hD
  obtain ⟨hTq, hT⟩ := hP.1
  exact ⟨T, P, ⟨hTq, hT⟩, isStableCategory_of_tensor hD hDs hT hP, hP.2.1,
    fun E hE hEp _ => hP.2.2 E hE hEp⟩

/-- **The colimit-preserving functors form a presentable stable infinity-category.** -/
theorem isPresentable_and_isStableCategory_cocontinuousMaps {B D : SSet.{w + 1}} [Quasicategory B]
    [Quasicategory D] (hB : IsPresentable.{w} B) (hD : IsPresentable.{w} D)
    (hDs : SSet.IsStableCategory D) :
    IsPresentable.{w} (fullSubcomplex _ (cocontinuousMaps.{w} B D) : SSet.{w + 1}) ∧
      SSet.IsStableCategory (fullSubcomplex _ (cocontinuousMaps.{w} B D) : SSet.{w + 1}) :=
  ⟨isPresentable_cocontinuousMaps_of_isPresentable.{w, w + 1} hB hD,
    isStableCategory_cocontinuousMaps hDs fun _ hK => hD.hasColimitsOfShape hK⟩

end InfinityCat

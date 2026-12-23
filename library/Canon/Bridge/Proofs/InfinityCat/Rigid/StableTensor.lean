import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction
import Canon.Lemmas.InfinityCat.Proofs.TensorStableLocal
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Universal maps of two variables into stable tensor products

A map of two variables out of presentable infinity-categories through which all maps preserving
colimits in each variable factor uniquely is a tensor product of presentable infinity-categories.
If one of the factors is stable then so is the target, and the map is a tensor product in
presentable stable infinity-categories; being one is unchanged by an equivalence of the target.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.18 and Example 4.8.1.21.

## Main results

* `InfinityCat.isPresentableTensorProduct_of_restrictsToEquivalence`
* `InfinityCat.isStableCategory_of_restrictsToEquivalence`: the target is stable.
* `InfinityCat.isStableTensorProduct_of_restrictsToEquivalence`: the stable tensor product.
* `InfinityCat.IsStableTensorProduct.comp_equivalence_of_areNaturallyEquivalent`: invariance.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D T : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory T] {P : C ⊗ D ⟶ T}

omit [Quasicategory C] [Quasicategory D] in
/-- A map preserving colimits in each variable that is universal among these for all targets with
small colimits is a tensor product of presentable infinity-categories. -/
theorem isPresentableTensorProduct_of_restrictsToEquivalence (hT : IsPresentable.{w} T)
    (hP : PreservesColimitsInEachVariable.{w} P)
    (huniv : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} C D E)) :
    IsPresentableTensorProduct.{w} P :=
  ⟨⟨inferInstance, hT⟩, hP, fun E _ hE => by
    rw [biCocontinuousFunctors_eq, cocontinuousFunctors_eq]
    exact huniv E fun K hK => hE.hasColimitsOfShape hK⟩

/-- The target of a universal map of two variables, one of them from a stable presentable
infinity-category, is stable. -/
theorem isStableCategory_of_restrictsToEquivalence (hD : IsPresentable.{w} D)
    (hDs : IsStableCategory D) (hT : IsPresentable.{w} T)
    (hP : PreservesColimitsInEachVariable.{w} P)
    (huniv : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} C D E)) :
    IsStableCategory T :=
  isStableCategory_of_tensor hD hDs hT
    (isPresentableTensorProduct_of_restrictsToEquivalence hT hP huniv)

/-- **A universal map of two variables out of a stable presentable infinity-category is a tensor
product in presentable stable infinity-categories.** -/
theorem isStableTensorProduct_of_restrictsToEquivalence (hD : IsPresentable.{w} D)
    (hDs : IsStableCategory D) (hT : IsPresentable.{w} T)
    (hP : PreservesColimitsInEachVariable.{w} P)
    (huniv : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} C D E)) :
    IsStableTensorProduct.{w} P :=
  ⟨⟨inferInstance, hT⟩, isStableCategory_of_restrictsToEquivalence hD hDs hT hP huniv, hP,
    fun E _ hE _ =>
      (isPresentableTensorProduct_of_restrictsToEquivalence hT hP huniv).2.2 E inferInstance hE⟩

omit [Quasicategory T] in
/-- A stable tensor product followed by an equivalence of targets is one, also up to natural
equivalence. -/
theorem IsStableTensorProduct.comp_equivalence_of_areNaturallyEquivalent {T' : SSet.{u}}
    (hP : IsStableTensorProduct.{w} P) {e : T ⟶ T'} (he : IsEquivalence e) {P' : C ⊗ D ⟶ T'}
    (h : AreNaturallyEquivalent P' (P ≫ e)) : IsStableTensorProduct.{w} P' := by
  obtain ⟨⟨hTq, hTp⟩, hTs, -⟩ := id hP
  have := hTq
  have := he.2.1
  exact (hP.comp_equivalence (he.isPresentable_iff.1 hTp)
    (isStableCategory_of_isEquivalence he hTs) he).of_areNaturallyEquivalent h.symm

end InfinityCat

import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.TensorExists
import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.Proofs.TensorStableLocal

/-!
# The idempotent pair of spectra

Given that spectra are presentable and stable, that `Ω^∞` has left adjoints `L` and that
evaluation at `L` of the point identifies the colimit-preserving functors from spectra to a stable
presentable category with its objects, every such `L` preserves small colimits, the pair of
spectra and the sphere is idempotent and the stable presentable categories are its local objects.

## Main results

* `InfinityCat.preservesSmallColimits_of_isLeftAdjoint`
* `InfinityCat.spectraPair`: the clauses of the classification that do not mention algebras.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A left adjoint preserves small colimits. -/
theorem preservesSmallColimits_of_isLeftAdjoint {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] {F : A ⟶ B} {G : B ⟶ A} (h : IsLeftAdjoint F G) :
    SSet.PreservesSmallColimits.{w} F := by
  let F' : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk F
  let G' : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A, inferInstance⟩ := ObjectProperty.homMk G
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F') (G := G') h
  exact (preservesSmallColimits_iff F).2 fun K _ c x hc => adj.isColimitCocone_comp hc

/-- **The clauses on spectra and the sphere that do not mention algebras.**  For every left
adjoint `L` of `Ω^∞`: it preserves small colimits, spectra with `L` of the point are idempotent,
and a presentable category is stable exactly when it is local for this pair. -/
theorem spectraPair (hB : HasUniversalBilinearMaps.{w, w + 1})
    [Quasicategory InfinityFoundations.spectra.{w}]
    (hSp : IsPresentable.{w} InfinityFoundations.spectra.{w})
    (hst : IsStableCategory InfinityFoundations.spectra.{w})
    (hev : ∀ L : infinityCategoryOfSpaces.{w} ⟶ InfinityFoundations.spectra.{w},
      IsLeftAdjoint L InfinityFoundations.omegaInfinity.{w} →
      ∀ (D : SSet.{w + 1}) [D.Quasicategory], IsPresentable.{w} D → IsStableCategory D →
        IsEquivalence ((cocontinuousFunctors.{w} InfinityFoundations.spectra.{w} D).ι ≫
          evalAt D (L.app (op ⦋0⦌) kanComplexNerve.point.{w})))
    (L : infinityCategoryOfSpaces.{w} ⟶ InfinityFoundations.spectra.{w})
    (hL : IsLeftAdjoint L InfinityFoundations.omegaInfinity.{w}) :
    SSet.PreservesSmallColimits.{w} L ∧
      IsIdempotentPresentable.{w} InfinityFoundations.spectra.{w}
        (L.app (op ⦋0⦌) kanComplexNerve.point.{w}) ∧
      ∀ (C T : SSet.{w + 1}) [C.Quasicategory], IsPresentable.{w} C →
        ∀ P : InfinityFoundations.spectra.{w} ⊗ C ⟶ T, IsPresentableTensorProduct.{w} P →
          (IsStableCategory C ↔ IsEquivalence
            (lift (SSet.const (L.app (op ⦋0⦌) kanComplexNerve.point.{w})) (𝟙 C) ≫ P)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  refine ⟨preservesSmallColimits_of_isLeftAdjoint hL,
    isIdempotentPresentable_of_evalAt hSp hst (hev L hL)
      (hB.exists_isPresentableTensorProduct hSp hSp), fun C T _ hC P hP => ?_⟩
  obtain ⟨⟨hTq, hT⟩, -⟩ := id hP
  rw [isStableCategory_iff_isEquivalence_lift_const_comp hC hSp hst hT (hev L hL)
    hP.braiding_comp, ← Category.assoc]
  rw [show lift (𝟙 C) (SSet.const (L.app (op ⦋0⦌) kanComplexNerve.point.{w})) ≫
      (β_ C InfinityFoundations.spectra.{w}).hom =
    lift (SSet.const (L.app (op ⦋0⦌) kanComplexNerve.point.{w})) (𝟙 C) by ext : 1 <;> simp]

end InfinityCat

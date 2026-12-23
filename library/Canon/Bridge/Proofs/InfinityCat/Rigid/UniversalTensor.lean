import Canon.Bridge.Proofs.InfinityCat.Rigid.FoldUniversal
import Canon.Bridge.Proofs.InfinityCat.Rigid.StableTensorUnique

/-!
# Tensor products of presentable infinity-categories are universal for cocomplete targets

A tensor product of presentable infinity-categories is universal not only for presentable targets
but for all infinity-categories with small colimits, because it is unique and some map of two
variables is universal in this way.  If one of the factors is stable, the same holds for a tensor
product of presentable stable infinity-categories.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 and 4.8.2.18.

## Main results

* `InfinityCat.isPresentableTensorProduct_iff_restrictsToEquivalence`
* `InfinityCat.isStableTensorProduct_iff_restrictsToEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D : PresentableObj.{w, u}} {T : SSet.{u}} [Quasicategory T]
  {P : C.carrier ⊗ D.carrier ⟶ T}

/-- A map of two variables that preserves colimits in each is universal for cocomplete targets if
every factorisation of it through a map that is so is an equivalence. -/
theorem restrictsToEquivalence_of_isEquivalence_factor (hB : HasUniversalBilinearMaps.{w, u})
    (hT : IsPresentable.{w} T) (hP : PreservesColimitsInEachVariable.{w} P)
    (h : ∀ (T₀ : PresentableObj.{w, u}) (b : C.carrier ⊗ D.carrier ⟶ T₀.carrier)
      (φ : T₀.carrier ⟶ T), (∀ (E : SSet.{u}) [Quasicategory E],
        (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          RestrictsToEquivalence b (cocontinuousMaps.{w} T₀.carrier E)
            (separatelyCocontinuousMaps.{w} C.carrier D.carrier E)) →
        SSet.PreservesSmallColimits.{w} φ → AreNaturallyEquivalent P (b ≫ φ) → IsEquivalence φ)
    (E : SSet.{u}) [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
      (separatelyCocontinuousMaps.{w} C.carrier D.carrier E) := by
  have hTc : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T :=
    fun _ hK => hT.hasColimitsOfShape hK
  obtain ⟨T₀, b, hb⟩ := hB C D
  obtain ⟨R, hR, he⟩ := hb T hTc
  obtain ⟨φ, hφ, e⟩ := CocontinuousRestriction.exists_factor hR he (G := P)
    ((vertex_mem_fullSubcomplex_iff _).2 (by
      change PreservesColimitsInEachVariable.{w} (homOfVertex (diagramVertex P))
      rwa [homOfVertex_diagramVertex_eq]))
  exact restrictsToEquivalence_comp_equivalence_of_areNaturallyEquivalent T₀.hasColimitsOfShape hTc
    hb (h T₀ b φ hb hφ e.symm) e.symm E hE

/-- **Tensor products of presentable infinity-categories are the universal maps of two variables**
among those to infinity-categories with small colimits. -/
theorem isPresentableTensorProduct_iff_restrictsToEquivalence
    (hB : HasUniversalBilinearMaps.{w, u}) (hT : IsPresentable.{w} T) :
    IsPresentableTensorProduct.{w} P ↔ ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} C.carrier D.carrier E) := by
  refine ⟨fun hP => restrictsToEquivalence_of_isEquivalence_factor hB hT hP.2.1
    fun T₀ b φ hb hφ e => ?_, fun hu => isPresentableTensorProduct_of_restrictsToEquivalence hT
      (preservesColimitsInEachVariable_of_restrictsToEquivalence
        (fun _ hK => hT.hasColimitsOfShape hK) hu) hu⟩
  exact (isPresentableTensorProduct_of_restrictsToEquivalence T₀.isPresentable
    (preservesColimitsInEachVariable_of_restrictsToEquivalence T₀.hasColimitsOfShape hb)
      hb).isEquivalence_of_comp hP hφ e

/-- **Tensor products of presentable stable infinity-categories are the universal maps of two
variables** among those to infinity-categories with small colimits, if one factor is stable. -/
theorem isStableTensorProduct_iff_restrictsToEquivalence (hB : HasUniversalBilinearMaps.{w, u})
    (hD : IsStableCategory D.carrier) (hT : IsPresentable.{w} T) :
    IsStableTensorProduct.{w} P ↔ ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} C.carrier D.carrier E) := by
  refine ⟨fun hP => restrictsToEquivalence_of_isEquivalence_factor hB hT hP.2.2.1
    fun T₀ b φ hb hφ e => ?_, fun hu => isStableTensorProduct_of_restrictsToEquivalence
      D.isPresentable hD hT (preservesColimitsInEachVariable_of_restrictsToEquivalence
        (fun _ hK => hT.hasColimitsOfShape hK) hu) hu⟩
  exact (isStableTensorProduct_of_restrictsToEquivalence D.isPresentable hD T₀.isPresentable
    (preservesColimitsInEachVariable_of_restrictsToEquivalence T₀.hasColimitsOfShape hb)
      hb).isEquivalence_of_comp hP hφ e

end InfinityCat

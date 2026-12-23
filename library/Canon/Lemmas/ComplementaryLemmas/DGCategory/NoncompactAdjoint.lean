import Canon.Lemmas.ComplementaryLemmas.DGCategory.RightAdjoints
import Canon.Lemmas.ComplementaryLemmas.DGCategory.SelfAction
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.SectionTStructure

/-!
# A linear functor that does not preserve infinite sums

In a stable presentably symmetric monoidal infinity-category whose unit is compact, the right
adjoint of tensoring with an object that is not compact is exact, accessible and linear for the
action of the dualisable objects, but does not preserve small colimits.  For complexes of vector
spaces and a vector space of infinite dimension it is an infinite product.

See more: Lurie, *Higher topos theory*, Proposition 5.5.7.2.

## Main results

* `ComplementaryLemmas.DGCategory.exists_isAccessibleFunctor_not_preservesSmallColimits`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Operators Cardinal

namespace ComplementaryLemmas.DGCategory

variable {C : SymmetricMonoidalInfinityCategory.{u}}

attribute [local instance] TwoCells.homCategoryQCat in
/-- **Linear functors need not be continuous**: if the unit is compact and some object is not, there
is an exact accessible functor, linear for the dualisable objects, that does not preserve small
colimits. -/
theorem exists_isAccessibleFunctor_not_preservesSmallColimits
    (hC : C.IsPresentablySymmetricMonoidal.{w})
    (tC : SSet.IsStableCategory (underlying C.proj : SSet.{u}))
    (hu : ∀ u, C.IsUnitObject u → SSet.IsCardinalCompact.{w} ℵ₀ u)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : ¬ SSet.IsCardinalCompact.{w} ℵ₀ x) :
    ∃ (G : commutativeModuleRestriction ((dualFamilies (selfModule.toAlgebra C.proj)).ι ≫
          selfModule.toBase C.proj) ⟶
        commutativeModuleRestriction ((dualFamilies (selfModule.toAlgebra C.proj)).ι ≫
          selfModule.toBase C.proj))
      (hG : IsLinearFunctor (associativeMonoidal (dualisables C).proj)
        (dualAction (selfModule.toAlgebra_comp C.proj))
        (dualAction (selfModule.toAlgebra_comp C.proj)) G),
      SSet.IsRightExact hG.underlying ∧ IsAccessibleFunctor.{w} hG.underlying ∧
        ¬ SSet.PreservesSmallColimits.{w} hG.underlying := by
  have hM := FurtherNotions.isCommutativeModule_selfModule C.isSymmetricMonoidal
  obtain ⟨S, u, hS, hSu, h⟩ := exists_isLinearFunctor_selfAction (C := C)
  obtain ⟨E, hE⟩ := hM.exists_isEquivalence_tensoredUnderlying
  obtain ⟨_, hC₁⟩ := hC.1
  obtain ⟨_, -, S', hS', hS''⟩ := id hS
  have pT := hS.isPresentable_iff.2 hC₁
  have hE' := hE.2.1
  have hS₁ : InfinityCat.IsEquivalence S' := ⟨‹_›, ‹_›, S, hS''.symm, hS'.symm⟩
  have tT := isStableCategory_of_isEquivalence hE (isStableCategory_of_isEquivalence hS₁ tC)
  have pT' : ∃ _ : Quasicategory (fibre (selfModule.toBase C.proj) (NMarked.pt 0) : SSet.{u}),
      InfinityCat.IsPresentable.{w} (fibre (selfModule.toBase C.proj) (NMarked.pt 0) : SSet.{u}) :=
    ⟨hE', hE.isPresentable_iff.1 pT⟩
  obtain ⟨F, hF, f, hf⟩ := h (S'.app _ x)
  let X : PresentableObj.{w, u} := ⟨_, _, pT⟩
  obtain ⟨R, ⟨adj⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := X) (Y := X) hF.underlying).1 (preservesSmallColimits_of_selfAction hC hF)
  obtain ⟨G, hG, h₁, h₂, h₃⟩ := exists_isRightExact_isAccessibleFunctor hM hM hF adj.isLeftAdjoint
    tT tT pT' pT'
  refine ⟨G, hG, h₁, h₂, fun h₄ => hx ?_⟩
  have hD := isEquivalence_dualUnderlying hM
  have hR := SatakeTheory.CoarseFunctor.preservesSmallColimits_of_square hD hD h₃.symm h₄
  have key := adj.isCardinalCompact_app (fun K hK p c _ hc => hR K hK p c hc)
    ((hS.isCardinalCompact_iff _ _).1 (hu _ hSu))
  have := (isInvertibleEdge_iff_isIso_class f).1 hf
  exact (hS₁.isCardinalCompact_iff _ _).1 (isCardinalCompact_of_retract
    (asIso (Truncated.HomotopyCategory.homMk f.toTruncated)).symm.retract key)

end ComplementaryLemmas.DGCategory

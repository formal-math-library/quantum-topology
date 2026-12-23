import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndPresentable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndStable
import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallFillers
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallModel
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Ind-completions of essentially small stable infinity-categories

An Ind-completion of a stable infinity-category equivalent to a small one is stable and presentable,
and a functor between two such that preserves small filtered colimits and extends a right exact
functor preserves all small colimits.

See more: Lurie, *Higher algebra*, Proposition 1.1.3.6; *Higher topos theory*, Proposition
5.5.1.9.

## Main results

* `InfinityCat.IsIndCompletion.isStableCategory_isPresentable`: the target.
* `InfinityCat.IsIndCompletion.preservesSmallColimits_of_square`: the functors.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {C D C' D' : SSet.{w + 1}} {j : C ⟶ D} {j' : C' ⟶ D'}

/-- An Ind-completion of a stable infinity-category equivalent to a small one is stable and
presentable. -/
theorem IsIndCompletion.isStableCategory_isPresentable (hj : IsIndCompletion.{w} j)
    {A : SSet.{w + 1}} [∀ n, Small.{w} (A.obj n)] {φ : A ⟶ C} (hφ : IsEquivalence φ)
    (hC : IsStableCategory C) :
    IsStableCategory D ∧ ∃ _ : Quasicategory D, IsPresentable.{w} D := by
  obtain ⟨hA, hCq, G, h₁, h₂⟩ := id hφ
  have : Quasicategory A := hA
  have : Quasicategory C := hCq
  have hG : IsEquivalence G := ⟨hCq, hA, φ, h₂.symm, h₁.symm⟩
  have hAs : IsStableCategory A := isStableCategory_of_isEquivalence hG hC
  obtain ⟨-, F, -, hF, -⟩ := hj.exists_equivalence_indCategory hφ
  obtain ⟨hI, hIp⟩ := exists_isPresentable_indCategory.{w} (hasFiniteColimits_of_stable hAs)
  have : Quasicategory D := hF.2.1
  exact ⟨isStableCategory_of_isEquivalence hF
      (InfinityFoundations.isStableCategory_indCategory hAs),
    inferInstance, hF.isPresentable_iff.1 hIp⟩

/-- An Ind-completion of a stable infinity-category equivalent to a small one has small colimits
and a right exact inclusion. -/
theorem IsIndCompletion.hasColimitsOfShape_isRightExact (hj : IsIndCompletion.{w} j)
    {A : SSet.{w + 1}} [∀ n, Small.{w} (A.obj n)] {φ : A ⟶ C} (hφ : IsEquivalence φ)
    (hC : IsStableCategory C) :
    (∀ K : SSet.{w + 1}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K D) ∧
      SSet.IsRightExact j := by
  obtain ⟨-, hD, hp⟩ := hj.isStableCategory_isPresentable hφ hC
  exact ⟨fun K hK => hp.hasColimitsOfShape hK,
    hj.isRightExact fun N _ => hp.hasColimitsOfShape fun _ => inferInstance⟩

/-- A functor between Ind-completions of essentially small stable infinity-categories that
preserves small filtered colimits and extends a right exact functor preserves small colimits. -/
theorem IsIndCompletion.preservesSmallColimits_of_square (hj : IsIndCompletion.{w} j)
    {A : SSet.{w + 1}} [∀ n, Small.{w} (A.obj n)] {φ : A ⟶ C} (hφ : IsEquivalence φ)
    (hC : IsStableCategory C) (hj' : IsIndCompletion.{w} j')
    {A' : SSet.{w + 1}} [∀ n, Small.{w} (A'.obj n)] {φ' : A' ⟶ C'} (hφ' : IsEquivalence φ')
    (hC' : IsStableCategory C') {g : C ⟶ C'} (hg : SSet.IsRightExact g) {F : D ⟶ D'}
    (hF : PreservesFilteredColimits.{w} F) (e : AreNaturallyEquivalent (g ≫ j') (j ≫ F)) :
    SSet.PreservesSmallColimits.{w} F := by
  obtain ⟨hA, _, G, h₁, h₂⟩ := id hφ
  have : Quasicategory A := hA
  have := hC.quasicategory
  have := hC'.quasicategory
  have hAs : IsStableCategory A :=
    isStableCategory_of_isEquivalence (F := G) ⟨‹_›, hA, φ, h₂.symm, h₁.symm⟩ hC
  obtain ⟨-, hjx⟩ := hj.hasColimitsOfShape_isRightExact hφ hC
  obtain ⟨-, hjx'⟩ := hj'.hasColimitsOfShape_isRightExact hφ' hC'
  obtain ⟨-, hD, -⟩ := hj.isStableCategory_isPresentable hφ hC
  obtain ⟨-, hD', hp'⟩ := hj'.isStableCategory_isPresentable hφ' hC'
  have hjF : SSet.IsRightExact (j ≫ F) :=
    isRightExact_of_areNaturallyEquivalent (hasFiniteColimits_of_isCocomplete hp'.1)
      (isRightExact_comp hg hjx') e
  have hφx : SSet.IsRightExact φ := hφ.isRightExact
  exact (hj.equivalence_comp hφ).preservesSmallColimits_of_isRightExact
    (hasFiniteColimits_of_stable hAs) (isRightExact_comp hφx hjx) (hj.hasSmallFillers hφ)
    (hj'.hasSmallFillers hφ') hF
    (by rw [Category.assoc]; exact isRightExact_comp hφx hjF)

end InfinityCat

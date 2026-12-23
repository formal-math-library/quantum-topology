import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Compact
import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.FilteredClosure
import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.PresentableCriterion
import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Stable
import Canon.Bridge.Proofs.InfinityCat.RightComplete.Derived
import Canon.InfinityCat.DerivedCategory.Proofs.LocalizationClause
import Canon.Lemmas.InfinityCat.DerivedCategory.Proofs.Heart
import Canon.Lemmas.InfinityCat.DerivedCategory.TStructure

/-!
# The derived infinity-category and its t-structure, assembled

For a Grothendieck abelian category the derived infinity-category is the localisation of chain
complexes at quasi-isomorphisms, it is presentable, and homology gives it an accessible, right
complete t-structure with coconnective part closed under filtered colimits and with the abelian
category as heart, as soon as each small family of its objects
is compact for some regular cardinal (Lurie, *Higher algebra*, Proposition 1.3.5.21).

## Main results

* `InfinityCat.derived_localization_and_tStructure_of_isCardinalCompact`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial

noncomputable section

namespace InfinityCat

open DerivedHo

/-- **The derived infinity-category with its t-structure**, from the compactness of small
families of objects for some regular cardinal. -/
theorem derived_localization_and_tStructure_of_isCardinalCompact (A : Type u) [Category.{v} A]
    [Abelian A] [IsGrothendieckAbelian.{w} A]
    (hκ : ∀ {ι : Type w} (a : ι → (derivedInfinityCategory A) _⦋0⦌),
      ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ i, SSet.IsCardinalCompact.{w} κ (a i)) :
    ∃ _ : Quasicategory (derivedInfinityCategory A),
      (∃ L : nerve (ChainComplex A ℤ) ⟶ derivedInfinityCategory A,
        IsLocalization L {e | QuasiIso (e : ComposableArrows (ChainComplex A ℤ) 1).hom} ∧
          AreNaturallyEquivalentOver (stdSimplex.isTerminalObj₀.from (derivedInfinityCategory A))
            (nerveMap (IsFibrantComplex A).ι ≫ L) (derivedOfFibrant A)) ∧
      IsPresentable.{w} (derivedInfinityCategory A) ∧
      IsStableCategory (derivedInfinityCategory A) ∧
      IsTStructure (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) ∧
      IsAccessibleTStructure.{w} (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) ∧
      IsRightComplete (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) ∧
      IsClosedUnderFilteredColimits.{w} (derivedInfinityCategory A) (derivedLE A 0) ∧
      IsEquivalence ((fullSubcomplex (derivedInfinityCategory A)
        (derivedGE A 0 ∩ derivedLE A 0)).ι ≫ derivedHomologyZero A) := by
  obtain ⟨s, i, hi⟩ := exists_generatorReplacements.{w} A
  obtain ⟨κ, hreg, hs⟩ := hκ fun j : ULift.{w} ℤ => s j.down
  have hC := isStableCategory_derivedInfinityCategory A
  have hA := hasConeCofibres_derived A
  let s' : {n : ℤ // n ≤ -0} →
      (fullSubcomplex (derivedInfinityCategory A) (derivedGE A 0) : SSet.{max u v}) _⦋0⦌ :=
    fun n => ⟨s n.1, (vertex_mem_fullSubcomplex_iff _).2
      (have := hi n.1; mem_derivedGE_of_single n.2 (i n.1))⟩
  have hP := isPresentable_derived_of_isCardinalCompact s i hreg (fun n => hs ⟨n⟩)
  have ht := isTStructure_derived.{w} A hC hA
  exact ⟨inferInstance, exists_isLocalization_derivedInfinityCategory.{w} A, hP, hC, ht,
    ⟨⟨inferInstance, hP⟩, ht,
      isPresentableClass_derivedGE_of_isCardinalCompact 0 s' (fun n => i n.1) hreg
        (fun n => isCardinalCompact_derivedGE (s' n) (hs ⟨n.1⟩))⟩,
    isRightComplete_derived.{w} A hC hA, isClosedUnderFilteredColimits_derivedLE A 0,
    isEquivalence_heart_derivedHomologyZero.{w} A⟩

end InfinityCat

end

import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentation
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.UniversalMapFullyFaithful
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.Proofs.FullyFaithfulBaseChange
import Canon.Lemmas.InfinityCat.Proofs.PathsFibreContractible

/-!
# Torsors are the points of the classifying stack when its loops are `G`

When the loops of the classifying stack at the trivial torsor are `G`, its universal map is fully
faithful, so the comparison of torsors with the points over algebras is fully faithful at the
trivial torsors; hence torsors are those points.

## Main results

* `DerivedGeometry.isEquivalenceOver_torsorsToRestriction_of_loops`: the equivalence.
* `DerivedGeometry.exists_isEquivalenceOver_torsorsToRestriction`: with the extension of the
  universal map to torsors.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra ℚ k]
  {Y : Over (animatedAlgebras k)}

/-- **Torsors are the points of the classifying stack over algebras**, its loops at the trivial
torsor being `G`. -/
theorem isEquivalenceOver_torsorsToRestriction_of_loops
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Y)
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    {η : classifyingPoints k H ⟶ Y} (hη : IsUniversalMapTo IsDerivedStack η)
    (hψ : AreNaturallyEquivalentOver Y.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget Y.left) ≫ arrowSource Y.left)
      ((torsorArrows η).app _ (universalPair R))) :
    IsEquivalenceOver (torsorsOver k H).hom (restrictionToAlgebras Y).hom
      (torsorsToRestriction ψ).left := by
  have := animatedAlgebras.quasicategory k
  let r := animatedAlgebras.ofAlgebraFunctor k
  have hY : IsDerivedStack Y := hη.2.1
  have := hY.1.innerFibration
  have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
  let M := restrictionToAlgebras Y
  let T := torsorsOver k H
  let W := pathFibreProduct (𝟙 M) (torsorsToRestriction ψ)
  have hM : leftFibrations M.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback Y.hom r) hY.1
  have hTl : leftFibrations T.hom := ClassicalPrestack.leftFibrations_pointsProjection _
  have hW : leftFibrations W.hom := pathFibreProduct.leftFibrations_hom _ _ hM hTl hM
  have := hM.innerFibration
  have : Quasicategory M.left := quasicategory_of_innerFibration M.hom
  have : Quasicategory (pullback Y.hom r : SSet.{u + 1}) := ‹Quasicategory M.left›
  have := hTl.innerFibration
  have : Quasicategory T.left := quasicategory_of_innerFibration T.hom
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  refine isEquivalenceOver_torsorsToRestriction ψ hT hconerve hη hψ fun R v h₀ h₁ => ?_
  refine leftFibrations.rlp_monomorphisms_pullback_pathsToFibreProduct _
    (pathFibreProduct.leftFibrations_fst _ _ hTl hM) v h₀ h₁ ?_
  -- full faithfulness on trivial torsors
  let cT : nerve (TrivialTorsors k H) ⟶ T.left := nerveMap (torsorClassifyingFunctor k H)
  let ttr := torsorsToRestriction ψ
  have hηf : InfinityCat.IsFullyFaithful η.left :=
    isFullyFaithful_of_hasUniversalLoops η hT hY.1
      (hasUniversalLoops_of_isInitialOver_torsorArrows η hloop)
  have hFf : InfinityCat.IsFullyFaithful (cT ≫ ψ.left) :=
    IsFullyFaithful.of_areNaturallyEquivalent hηf
      (AreNaturallyEquivalent.symm hψ.areNaturallyEquivalent)
  have hlift : ttr.left ≫ pullback.fst Y.hom r = ψ.left := pullback.lift_fst _ _ _
  have hTf : InfinityCat.IsFullyFaithful (cT ≫ ttr.left) := by
    refine isFullyFaithful_of_comp_right
      (isFullyFaithful_pullback_fst hY.1 (isFullyFaithful_ofAlgebraFunctor k)) ?_
    have e : (cT ≫ ttr.left) ≫ pullback.fst Y.hom r = cT ≫ ψ.left := by
      rw [Category.assoc]
      exact congrArg (cT ≫ ·) hlift
    exact e.symm ▸ hFf
  have hcTf : InfinityCat.IsFullyFaithful cT :=
    isFullyFaithful_nerveMap_of_bijective _ fun a b =>
      ((fullyFaithfulClassifyingFunctor k H).homEquiv (X := a) (Y := b)).bijective
  have hc : ttr ≫ 𝟙 M = 𝟙 T ≫ ttr := (Category.comp_id ttr).trans (Category.id_comp ttr).symm
  let c : T ⟶ W := pathFibreProduct.lift ttr (𝟙 T) hc
  obtain ⟨hc₁, hc₂, hc₃⟩ := pathFibreProduct.lift_projections (f := 𝟙 M) (g := ttr) ttr (𝟙 T) hc
  have hcf : InfinityCat.IsFullyFaithful (cT ≫ c.left) := by
    refine isFullyFaithful_of_comp_right (g := (pathFibreProduct.snd (𝟙 M) ttr).left)
      (isEquivalence_of_trivialFibration _ fun _ =>
        pathFibreProduct.trivialFibrations_snd_id _ hM _
          (MorphismProperty.monomorphisms.infer_property _)).isFullyFaithful_mapSpace ?_
    have e : (cT ≫ c.left) ≫ (pathFibreProduct.snd (𝟙 M) ttr).left = cT := by
      rw [Category.assoc, hc₂]
      exact Category.comp_id cT
    exact e.symm ▸ hcTf
  have hfg : InfinityCat.IsFullyFaithful
      ((cT ≫ c.left) ≫ (replacementToRestriction ψ).left) := by
    have e : (cT ≫ c.left) ≫ (replacementToRestriction ψ).left = cT ≫ ttr.left := by
      rw [Category.assoc]
      exact congrArg (cT ≫ ·) hc₁
    exact e.symm ▸ hTf
  -- the trivial torsor, in the path replacement
  let t := trivialPointsFunctor k H
  have hs : (trivialTorsorReplacement ψ).left = nerveMap t ≫ cT ≫ c.left := by
    let s₀ : Over.mk (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ⟶ T :=
      Over.homMk (nerveMap (trivialTorsorsFunctor k H)) rfl
    obtain ⟨hl₁, hl₂, hl₃⟩ := pathFibreProduct.lift_projections (f := 𝟙 M) (g := ttr)
      (s₀ ≫ ttr) s₀ (Category.comp_id _)
    have hs₀ : s₀.left = nerveMap t ≫ cT := rfl
    have e : s₀.left ≫ c.left = (trivialTorsorReplacement ψ).left := by
      refine pathFibreProduct.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hc₁]
        exact hl₁.symm
      · rw [Category.assoc, hc₂]
        exact (Category.comp_id _).trans hl₂.symm
      · rw [comp_whiskerRight_assoc, hc₃]
        refine Eq.trans ?_ hl₃.symm
        simp only [Over.comp_left]
        exact (whiskerRight_fst_assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) (congrArg (s₀.left ≫ ·) (Category.comp_id _)))
    rw [← e, hs₀, Category.assoc]
  rw [hs]
  exact isHomotopyEquivalence_mapSpaceMap_of_comp hcf hfg _ _

/-- **Torsors are the points of the classifying stack over algebras**: some extension of the
universal map to torsors induces an equivalence. -/
theorem exists_isEquivalenceOver_torsorsToRestriction
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    {η : classifyingPoints k H ⟶ Y} (hη : IsUniversalMapTo IsDerivedStack η)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget Y.left) ≫ arrowSource Y.left)
      ((torsorArrows η).app _ (universalPair R))) :
    ∃ ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Y,
      AreNaturallyEquivalentOver Y.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
        IsEquivalenceOver (torsorsOver k H).hom (restrictionToAlgebras Y).hom
          (torsorsToRestriction ψ).left :=
  have ⟨ψ, hψ⟩ := exists_torsorsMap hconerve (animatedAlgebras.quasicategory k) hη.2.1 η
  ⟨ψ, hψ, isEquivalenceOver_torsorsToRestriction_of_loops ψ hT hconerve hη hψ hloop⟩

end DerivedGeometry

end

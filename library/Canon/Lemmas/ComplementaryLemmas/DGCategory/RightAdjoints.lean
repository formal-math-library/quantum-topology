import Canon.Lemmas.ComplementaryLemmas.DGCategory.DualisableAction
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.FunctorModule.Zero
import Canon.Lemmas.InfinityCat.LinearAdjoint.DualisableComparison
import Canon.Lemmas.InfinityCat.LinearAdjoint.RelativeOfMates
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.MappingSpectrum.TensorAdjoint

/-!
# Right adjoints of linear functors

A linear functor between modules over a symmetric monoidal infinity-category that preserves small
colimits may have a right adjoint that does not.  This right adjoint commutes with the action of the
dualisable objects, and between stable presentable modules it is exact and accessible.

See more: Lurie, *Higher algebra*, Remark 7.3.2.9.

## Main results

* `ComplementaryLemmas.DGCategory.exists_isLinearFunctor_of_isLeftAdjoint`
* `ComplementaryLemmas.DGCategory.exists_isRightExact_isAccessibleFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Operators FurtherTheorems.PerfectStacks

namespace ComplementaryLemmas.DGCategory

variable {V : SymmetricMonoidalInfinityCategory.{u}} {M N : SSet.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V.total} {s' : N ⟶ NMarked.{u} Unit} {r' : N ⟶ V.total}
  (hM : IsCommutativeModule V.proj s r) (hN : IsCommutativeModule V.proj s' r')
  {F : commutativeModuleRestriction s ⟶ commutativeModuleRestriction s'}
  (hF : IsLinearFunctor (associativeMonoidal V.proj)
    (commutativeModuleRestrictionToMonoidal V.proj s r hM.comp_eq)
    (commutativeModuleRestrictionToMonoidal V.proj s' r' hN.comp_eq) F)
  {G : (tensoredUnderlying (associativeMonoidal V.proj)
      (commutativeModuleRestrictionToMonoidal V.proj s' r' hN.comp_eq) : SSet.{u}) ⟶
    tensoredUnderlying (associativeMonoidal V.proj)
      (commutativeModuleRestrictionToMonoidal V.proj s r hM.comp_eq)}

include hF

attribute [local instance] TwoCells.homCategoryQCat in
/-- **Right adjoints of linear functors are linear over the dualisable objects.** -/
theorem exists_isLinearFunctor_of_isLeftAdjoint (h : IsLeftAdjoint hF.underlying G) :
    ∃ (G' : commutativeModuleRestriction ((dualFamilies r').ι ≫ s') ⟶
        commutativeModuleRestriction ((dualFamilies r).ι ≫ s))
      (hG' : IsLinearFunctor (associativeMonoidal (dualisables V).proj) (dualAction hN.comp_eq)
        (dualAction hM.comp_eq) G'),
      (∃ L, IsLeftAdjoint L hG'.underlying) ∧
        AreNaturallyEquivalent (hG'.underlying ≫ dualUnderlying hM) (dualUnderlying hN ≫ G) := by
  have lM := isLeftTensored_dualAction hM
  have lN := isLeftTensored_dualAction hN
  have := quasicategory_nDelta_one.{u}
  have := lM.isCoCartesianFibration.1
  have := lN.isCoCartesianFibration.1
  have eM := isEquivalence_dualUnderlying hM
  have eN := isEquivalence_dualUnderlying hN
  obtain ⟨hM₁, hM₀, -⟩ := id eM
  obtain ⟨hN₁, hN₀, -⟩ := id eN
  let M' : SSet.QCat.{u} := ⟨commutativeModuleRestriction ((dualFamilies r).ι ≫ s),
    quasicategory_of_innerFibration (dualAction hM.comp_eq ≫ associativeMonoidal _)⟩
  let N' : SSet.QCat.{u} := ⟨commutativeModuleRestriction ((dualFamilies r').ι ≫ s'),
    quasicategory_of_innerFibration (dualAction hN.comp_eq ≫ associativeMonoidal _)⟩
  obtain ⟨F', hF', e⟩ := exists_isLinearFunctor_dualAction hM hN hF
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (C := ⟨_, hM₀⟩) (D := ⟨_, hN₀⟩)
    (F := ObjectProperty.homMk hF.underlying) (G := ObjectProperty.homMk G) h
  let F₀ : (⟨_, hM₁⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN₁⟩ := ObjectProperty.homMk hF'.underlying
  obtain ⟨G₀, ⟨adj₀⟩, e'⟩ := exists_rightAdjoint_square F₀ adj
    (ΦC := ObjectProperty.homMk (dualUnderlying hM))
    (ΦD := ObjectProperty.homMk (dualUnderlying hN)) eM eN (e ▸ areNaturallyEquivalent_refl _)
  obtain ⟨G', -, -, hG, hGG⟩ := IsLinearFunctor.exists_linear_rightAdjoint_of_mates (M := M')
    (N := N') (F := ObjectProperty.homMk F') lM lN hF' adj₀
    fun _ _ a k => hF'.isIso_rightMate_of_isDualisable lM lN (isDualisable_dualisables V _) a k
  have hGG := areNaturallyEquivalent_iff_natEquiv.2 hGG
  let G₁ : (⟨_, hN₁⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM₁⟩ := ObjectProperty.homMk hG.underlying
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := G₁) (g := G₀) hGG
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj₀⟩
  obtain ⟨a'⟩ := (Adjunction.nonempty_iff_bicategory F₀ G₁).2 (a.nonempty_of_isoRight i.symm)
  exact ⟨G'.hom, hG, ⟨_, a'.isLeftAdjoint⟩, (hGG.comp_right _).trans e'⟩

/-- **Between stable presentable modules these right adjoints are exact and accessible.** -/
theorem exists_isRightExact_isAccessibleFunctor (h : IsLeftAdjoint hF.underlying G)
    (tM : SSet.IsStableCategory (fibre s (NMarked.pt 0) : SSet.{u}))
    (tN : SSet.IsStableCategory (fibre s' (NMarked.pt 0) : SSet.{u}))
    (pM : ∃ _ : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}),
      InfinityCat.IsPresentable.{w} (fibre s (NMarked.pt 0) : SSet.{u}))
    (pN : ∃ _ : Quasicategory (fibre s' (NMarked.pt 0) : SSet.{u}),
      InfinityCat.IsPresentable.{w} (fibre s' (NMarked.pt 0) : SSet.{u})) :
    ∃ (G' : commutativeModuleRestriction ((dualFamilies r').ι ≫ s') ⟶
        commutativeModuleRestriction ((dualFamilies r).ι ≫ s))
      (hG' : IsLinearFunctor (associativeMonoidal (dualisables V).proj) (dualAction hN.comp_eq)
        (dualAction hM.comp_eq) G'),
      SSet.IsRightExact hG'.underlying ∧ IsAccessibleFunctor.{w} hG'.underlying ∧
        AreNaturallyEquivalent (hG'.underlying ≫ dualUnderlying hM) (dualUnderlying hN ≫ G) := by
  obtain ⟨G', hG', ⟨L, hL⟩, e⟩ := exists_isLinearFunctor_of_isLeftAdjoint hM hN hF h
  have key {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V.total}
      (hM : IsCommutativeModule V.proj s r)
      (tM : SSet.IsStableCategory (fibre s (NMarked.pt 0) : SSet.{u}))
      (pM : ∃ _ : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}),
        InfinityCat.IsPresentable.{w} (fibre s (NMarked.pt 0) : SSet.{u})) :
      ∃ _ : Quasicategory (tensoredUnderlying (associativeMonoidal (dualisables V).proj)
          (dualAction hM.comp_eq) : SSet.{u}),
        SSet.IsStableCategory (tensoredUnderlying (associativeMonoidal (dualisables V).proj)
          (dualAction hM.comp_eq) : SSet.{u}) ∧
        InfinityCat.IsPresentable.{w} (tensoredUnderlying
          (associativeMonoidal (dualisables V).proj) (dualAction hM.comp_eq) : SSet.{u}) := by
    obtain ⟨E, hE⟩ := hM.exists_isEquivalence_tensoredUnderlying
    have := (isEquivalence_dualUnderlying hM).2.1
    have hE := (isEquivalence_dualUnderlying hM).comp hE
    obtain ⟨_, _, _, hi, hj⟩ := id hE
    exact ⟨‹_›, isStableCategory_of_isEquivalence ⟨‹_›, ‹_›, _, hj.symm, hi.symm⟩ tM,
      hE.isPresentable_iff.2 pM.2⟩
  obtain ⟨_, tM, pM⟩ := key hM tM pM
  obtain ⟨_, tN, pN⟩ := key hN tN pN
  exact ⟨G', hG', FurtherNotions.MappingSpectrum.isRightExact_of_isLeftAdjoint tM tN hL,
    isAccessibleFunctor_of_isLeftAdjoint pN pM hL, e⟩

end ComplementaryLemmas.DGCategory

import Canon.Bridge.Proofs.InfinityCat.RightComplete.ColimitTower
import Canon.InfinityCat.RightComplete
import Canon.Lemmas.InfinityCat.DerivedCategory.TStructure
import Canon.Lemmas.InfinityCat.RightComplete.CoverFunctor
import Canon.Lemmas.InfinityCat.RightComplete.TruncationEdge
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The derived infinity-category is right complete

An object determines the tower of its covers, as for every t-structure, and forgetting the last term
of such towers is a trivial fibration between quasicategories.

## Main results

* `InfinityCat.isRightComplete_derived`
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory

noncomputable section

namespace InfinityCat

open RightCompleteness

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  (hC : IsStableCategory (derivedInfinityCategory A)) (hA : DerivedHo.HasConeCofibres A)
include hC hA

/-- Forgetting the last term of towers of covers in the derived infinity-category is an equivalence,
when it is stable and cofibres are mapping cones. -/
theorem isEquivalence_forgetLastTerm_derived :
    IsEquivalence (forgetLastTerm (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0)) := by
  obtain ⟨R, hR, h⟩ : ∃ R : (coverTowers (derivedInfinityCategory A) (derivedGE A 0)
      (derivedLE A 0) : SSet) ⟶ (rightCompletion (derivedInfinityCategory A) (derivedGE A 0)
        (derivedLE A 0) : SSet), R ≫ (rightCompletion _ _ _).ι = (coverTowers _ _ _).ι ≫
          (MonoidalClosed.pre integersToTop).app _ ∧ IsEquivalence R := by
    rw [coverTowers_eq hA hC, rightCompletion_eq hA hC]
    have := quasicategory_fullSubcomplex (X := (ihom (nerve Index.{max u v})).obj
      (derivedInfinityCategory A)) {G | IsCoverTower (Cover A) (homOfVertex G)}
    have := quasicategory_fullSubcomplex (X := (ihom (nerve Level.{max u v})).obj
      (derivedInfinityCategory A)) {G | IsLevelTower (Cover A) (homOfVertex G)}
    obtain ⟨R, hR, hlift⟩ := exists_restriction_derived.{w} A
    exact ⟨R, hR, isEquivalence_of_trivialFibration R hlift⟩
  rwa [(cancel_mono (rightCompletion _ _ _).ι).1 (hR.trans (forgetLastTerm_comp_ι _ _ _).symm)] at h

/-- **The t-structure of the derived infinity-category is right complete** (Lurie, *Higher
algebra*, Proposition 1.3.5.21), when it is stable and cofibres are mapping cones. -/
theorem isRightComplete_derived :
    IsRightComplete (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) := by
  have h := isTStructure_derived.{w} A hC hA
  obtain ⟨s, hs, hs'⟩ := exists_section_lastTerm h
  exact ⟨h, _, isCoverFunctor_of_section hs',
    hs.comp (isEquivalence_forgetLastTerm_derived.{w} A hC hA)⟩

end InfinityCat

end

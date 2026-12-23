import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint

/-!
# Pullback to a prestack detected on a map into its points

Let `Z` be a prestack with one point over every animated algebra and `j : K ⟶ dgPoints X` a map
along which restriction is a homotopy equivalence on the sections of left fibrations. Then pullback
along a map `X ⟶ Z` is fully faithful as soon as restriction of coCartesian sections from all dg
algebras to `K` is.

## Main results

* `DerivedGeometry.RanContractible.whiskerLeft_underlyingPullback_family`
* `DerivedGeometry.RanContractible.isFullyFaithful_underlyingPullback_of_restriction`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry.RanContractible

open InfinityCat (sectionsAt NFin)
open Prestack (QCoh dgPoints dgPointsMap underlyingPullback)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Z : Prestack k}

/-- The family of a pulled back sheaf is the restricted family. -/
theorem whiskerLeft_underlyingPullback_family (f : X ⟶ Z) :
    (dgPoints X : SSet.{u + 1}) ◁ underlyingPullback f ≫
        sectionsAt.family (moduleFamilyProj k) (dgPoints.algebra X ▷ NFin.{u + 1}) (NFin.pt 1) =
      dgPointsMap f ▷ _ ≫
        sectionsAt.family (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt 1) := by
  ext d x
  rfl

/-- **Pullback to `X` from a prestack with contractible discrete points is fully faithful** when
restriction from all dg algebras to a detecting map into the points of `X` is. -/
theorem isFullyFaithful_underlyingPullback_of_restriction
    (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k)) (f : X ⟶ Z) [IsIso Z.proj]
    {K : SSet.{u + 1}} (j : K ⟶ dgPoints X)
    (hj : ∀ {V : SSet.{u + 1}} (p : V ⟶ dgPoints X), SSet.leftFibrations p →
      InfinityCat.IsHomotopyEquivalence (InfinityCat.mapOver.restrict j p))
    (hK : ∀ R : (sectionsAt (moduleFamilyProj k) (𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (NFin.pt 1) :
          SSet.{u + 1}) ⟶
        sectionsAt (moduleFamilyProj k) ((j ≫ dgPoints.algebra X) ▷ NFin.{u + 1}) (NFin.pt 1),
      K ◁ R ≫ sectionsAt.family (moduleFamilyProj k) _ (NFin.pt 1) =
          (j ≫ dgPoints.algebra X) ▷ _ ≫ sectionsAt.family (moduleFamilyProj k) _ (NFin.pt 1) →
        InfinityCat.IsFullyFaithful R) :
    InfinityCat.IsFullyFaithful (underlyingPullback f) := by
  have := hq.1
  have : IsIso (dgPoints.algebra Z) := (Prestack.isPullback_dgPoints Z).isIso_snd_of_isIso
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := dgPoints.algebra Z ▷ NFin.{u + 1}) hq.1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := dgPoints.algebra X ▷ NFin.{u + 1}) hq.1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := 𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) hq.1
  have := InfinityCat.innerFibration_familiesProj (q := moduleFamilyProj k)
    (g := (j ≫ dgPoints.algebra X) ▷ NFin.{u + 1}) hq.1
  obtain ⟨T, hT⟩ := sectionsAt.exists_restriction (q := moduleFamilyProj k) (t := NFin.pt 1)
    (j := j) (G' := dgPoints.algebra X ▷ NFin.{u + 1})
    (G := (j ≫ dgPoints.algebra X) ▷ NFin.{u + 1}) (by rw [← comp_whiskerRight])
  obtain ⟨A, hA⟩ := sectionsAt.exists_restriction (q := moduleFamilyProj k) (t := NFin.pt 1)
    (j := dgPoints.algebra Z) (G' := 𝟙 (DGAlgebra k) ▷ NFin.{u + 1})
    (G := dgPoints.algebra Z ▷ NFin.{u + 1}) (by rw [← comp_whiskerRight, Category.comp_id])
  obtain ⟨B, hB⟩ := sectionsAt.exists_restriction (q := moduleFamilyProj k) (t := NFin.pt 1)
    (j := inv (dgPoints.algebra Z)) (G' := dgPoints.algebra Z ▷ NFin.{u + 1})
    (G := 𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (by rw [← comp_whiskerRight, IsIso.inv_hom_id])
  have hBA : B ≫ A = 𝟙 _ := sectionsAt.hom_ext (by
    rw [sectionsAt.whiskerLeft_comp_restriction hB hA, IsIso.hom_inv_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id])
  have : IsIso B := ⟨A, hBA, sectionsAt.hom_ext (by
    rw [sectionsAt.whiskerLeft_comp_restriction hA hB, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
    exact congrArg (· ≫ _) (id_whiskerRight _ _))⟩
  have : Quasicategory (QCoh Z : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre (InfinityCat.coCartesianSectionsProj (moduleFamilyProj k)
      (dgPoints.algebra Z ▷ NFin.{u + 1})) _
  have : Quasicategory (QCoh X : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre (InfinityCat.coCartesianSectionsProj (moduleFamilyProj k)
      (dgPoints.algebra X ▷ NFin.{u + 1})) _
  let F : (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt 1) :
      SSet.{u + 1}) ⟶
        sectionsAt (moduleFamilyProj k) (dgPoints.algebra X ▷ NFin.{u + 1}) (NFin.pt 1) :=
    underlyingPullback f
  have hS := sectionsAt.whiskerLeft_comp_restriction
    (sectionsAt.whiskerLeft_comp_restriction hA (R' := F)
      (whiskerLeft_underlyingPullback_family f)) hT
  rw [Category.assoc, Prestack.dgPointsMap_algebra] at hS
  have hff := hK _ hS
  refine InfinityCat.isFullyFaithful_of_comp_right
    (g := T) (InfinityCat.sectionsAt.isFullyFaithful_of_restriction (by rw [← comp_whiskerRight])
      hT (InfinityCat.isFullyFaithful_fibreMap_coCartesianSectionsRestrict hq hj _ _)) ?_
  have e : F ≫ T = B ≫ ((A ≫ F) ≫ T) := by
    rw [Category.assoc, reassoc_of% hBA]
  change InfinityCat.IsFullyFaithful (F ≫ T)
  rw [e]
  exact InfinityCat.isFullyFaithful_iff.2 fun x y =>
    InfinityCat.isHomotopyEquivalence_mapSpaceMap_comp
    (InfinityCat.isFullyFaithful_iff.1 (InfinityCat.isEquivalence_of_isIso
      B).isFullyFaithful_mapSpace x y) (InfinityCat.isFullyFaithful_iff.1 hff _ _)

end DerivedGeometry.RanContractible

end

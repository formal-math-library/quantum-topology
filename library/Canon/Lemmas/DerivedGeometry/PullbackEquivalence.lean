import Canon.DerivedGeometry.PullbackHomotopy
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CoCartesianSectionsHomotopy
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Pullback along a pointwise equivalence of prestacks

A map of prestacks that is a weak homotopy equivalence on the spaces of points of every animated
algebra has an inverse up to homotopies over animated algebras, which act on quasi-coherent
sheaves.  So pullback along it is an equivalence, also over pointed finite sets.

The module family is assumed to be an inner fibration over a quasicategory.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_pullback_of_fibrewise`
* `DerivedGeometry.Prestack.isEquivalence_underlying_pullback_of_fibrewise`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y Z : Prestack k}

/-- The dg points along the start of a homotopy. -/
theorem ι₀_dgPointsHomotopy (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) {f : Y ⟶ Y} (h₀ : ι₀ ≫ h = Hom.points f) :
    ι₀ ≫ dgPointsHomotopy h hh = dgPointsMap f := by
  rw [← cancel_mono (dgPoints Y).ι, Category.assoc, dgPointsHomotopy, Subcomplex.lift_ι,
    dgPointsMap, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, ι₀_comp_assoc, h₀]
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, ι₀_fst_assoc]

/-- The dg points along the end of a homotopy. -/
theorem ι₁_dgPointsHomotopy (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) {f : Y ⟶ Y} (h₁ : ι₁ ≫ h = Hom.points f) :
    ι₁ ≫ dgPointsHomotopy h hh = dgPointsMap f := by
  rw [← cancel_mono (dgPoints Y).ι, Category.assoc, dgPointsHomotopy, Subcomplex.lift_ι,
    dgPointsMap, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, ι₁_comp_assoc, h₁]
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, ι₁_fst_assoc]

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- Pullback along a map of prestacks that is a weak homotopy equivalence on the points of every
animated algebra is an equivalence, also over pointed finite sets. -/
theorem isEquivalence_pullback_of_fibrewise (f : Y ⟶ Z)
    (hf : ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map Y.proj (SSet.const (X := Δ[0]) A) Z.proj (SSet.const A) (Hom.points f) (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans (Hom.points_proj f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    InfinityCat.IsEquivalence (pullback f) ∧
      InfinityCat.IsEquivalenceOver (qcohProj Z) (qcohProj Y) (pullback f) := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over Y.property Z.property (Hom.points f)
      (Hom.points_proj f) hf
  let g' : Z ⟶ Y := ObjectProperty.homMk (Over.homMk g hg)
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  refine InfinityCat.isEquivalence_of_homotopyEquivalence_over (moduleFamilyProj k)
    (a := dgPointsMap f) (b := dgPointsMap g')
    (by rw [← comp_whiskerRight, dgPointsMap_algebra])
    (dgPointsHomotopy Ψ hΨ) ?_ ?_ ?_ (dgPointsHomotopy Φ hΦ) ?_ ?_ ?_ (pullback f) ?_
  · rw [ι₀_dgPointsHomotopy Ψ hΨ (f := 𝟙 Z) hΨ₀, dgPointsMap_id]
  · rw [ι₁_dgPointsHomotopy Ψ hΨ (f := g' ≫ f) hΨ₁, dgPointsMap_comp]
  · rw [← comp_whiskerRight, dgPointsHomotopy_algebra, comp_whiskerRight]
  · rw [ι₀_dgPointsHomotopy Φ hΦ (f := f ≫ g') hΦ₀, dgPointsMap_comp]
  · rw [ι₁_dgPointsHomotopy Φ hΦ (f := 𝟙 Y) hΦ₁, dgPointsMap_id]
  · rw [← comp_whiskerRight, dgPointsHomotopy_algebra, comp_whiskerRight]
  · simp [pullback, InfinityCat.coCartesianSectionsRestrict]
    rfl

/-- Pullback along a pointwise equivalence is an equivalence of quasi-coherent sheaves. -/
theorem isEquivalence_underlying_pullback_of_fibrewise (f : Y ⟶ Z)
    (hf : ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map Y.proj (SSet.const (X := Δ[0]) A) Z.proj (SSet.const A) (Hom.points f) (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans (Hom.points_proj f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    InfinityCat.IsEquivalence
      (InfinityCat.underlyingMap (pullback f) (pullback_proj f) :
        (QCoh Z : SSet.{u + 1}) ⟶ QCoh Y) := by
  have : InnerFibration (qcohProj Y) :=
    InfinityCat.innerFibration_familiesProj (S := DGAlgebra k ⊗ InfinityCat.NFin.{u + 1})
      inferInstance
  have : InnerFibration (qcohProj Z) :=
    InfinityCat.innerFibration_familiesProj (S := DGAlgebra k ⊗ InfinityCat.NFin.{u + 1})
      inferInstance
  exact (isEquivalence_pullback_of_fibrewise f hf).2.isEquivalence_underlyingMap

end DerivedGeometry.Prestack

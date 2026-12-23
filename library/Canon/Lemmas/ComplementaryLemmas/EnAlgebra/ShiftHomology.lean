import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Suspensions
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects

/-!
# Homology of shifts in the derived infinity-category

Every object of the derived infinity-category of a Grothendieck abelian category has all shifts, and
the homology of a shift is the shifted homology.

## Main results

* `ComplementaryLemmas.FreeComplex.exists_derived_shift`
* `ComplementaryLemmas.FreeComplex.nonempty_homology_iso_of_isShift`
-/

universe w v u

open CategoryTheory Limits Simplicial SSet Opposite InfinityCat InfinityCat.DerivedHo
  FurtherTheory.DerivedInfinityCategory EnrichedDGCategory

noncomputable section

namespace ComplementaryLemmas.FreeComplex

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  {x y : (derivedInfinityCategory A) _⦋0⦌}

/-- Every object of the derived infinity-category has all shifts. -/
theorem exists_derived_shift (x : (derivedInfinityCategory A) _⦋0⦌) (n : ℤ) :
    ∃ y, IsShift (derivedInfinityCategory A) n x y ∧ Nonempty
      (DerivedCategory.Q.obj (complexOf y) ≅ (DerivedCategory.Q.obj (complexOf x))⟦n⟧) := by
  obtain ⟨y, φ, hφ⟩ := exists_obj_quasiIso.{w} ((complexOf x)⟦n⟧)
  let i : DerivedCategory.Q.obj (complexOf y) ≅ (DerivedCategory.Q.obj (complexOf x))⟦n⟧ :=
    (asIso (DerivedCategory.Q.map φ)).symm ≪≫ (DerivedCategory.Q.commShiftIso n).app _
  exact ⟨y, isShift_of_derived_iso i, ⟨i⟩⟩

/-- Homology of a shift in the derived infinity-category. -/
theorem nonempty_homology_iso_of_isShift {i : ℤ}
    (h : IsShift (derivedInfinityCategory A) (-i) x y) :
    Nonempty ((derivedUnderlying A y).homology 0 ≅ (derivedUnderlying A x).homology i) := by
  let H := DerivedCategory.homologyFunctor A 0
  obtain ⟨y', hy', ⟨a⟩⟩ := exists_derived_shift.{w} x (-i)
  obtain ⟨j⟩ := hy'.nonempty_iso (isStableCategory_derivedInfinityCategory A) (Iso.refl _) h
  obtain ⟨l⟩ := nonempty_homology_iso ⟨j⟩ 0
  exact ⟨l.symm ≪≫ (homologyReindexIso _ 0 0 neg_zero).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors A 0).app (complexOf y')).symm ≪≫ H.mapIso a ≪≫
    (H.shiftIso (-i) 0 (-i) (add_zero _)).app _ ≪≫
    (DerivedCategory.homologyFunctorFactors A (-i)).app (complexOf x) ≪≫
    homologyReindexIso _ (-i) i (neg_neg i)⟩

end ComplementaryLemmas.FreeComplex

end

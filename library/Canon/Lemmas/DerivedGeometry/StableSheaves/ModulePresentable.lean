import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.StableSheaves.ModuleStable
import Canon.Lemmas.InfinityCat.LeftClasses.Compact
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.SmallHomotopySubcategory

/-!
# The modules over a semifree algebra are presentable

The shifts of the algebra are compact and detect invertible edges.

## Main results

* `DerivedGeometry.StableSheaves.isCardinalCompact_shift_unit`
* `DerivedGeometry.StableSheaves.isPresentable_moduleCategory`
-/

universe u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat LeftClass
open FurtherTheory.SheafColimits

noncomputable section

namespace DerivedGeometry.StableSheaves

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The modules over a semifree algebra are cocomplete. -/
theorem isCocomplete_moduleCategory : SSet.IsCocomplete.{u} (moduleCategory R) :=
  have := quasicategory_moduleCategory R
  isCocomplete_of_hasColimitsOfShape fun K hK => hasColimitsOfShape_moduleCategory R K hK

/-- **The shifts of the algebra are compact modules.** -/
theorem isCardinalCompact_shift_unit (n : ℤ) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := by
  have := quasicategory_moduleCategory R
  obtain ⟨o, ho⟩ := (isStableCategory_moduleCategory R).exists_zero
  let _ : HasZeroMorphisms ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    (isZero_hoObj ho).hasZeroMorphisms
  exact isCardinalCompact_aleph0_of_meetsFinitely (isStableCategory_moduleCategory R)
    (isCocomplete_moduleCategory R) (meetsFinitely_shift_unit R n) (liftsAlong_shift_unit R n)

omit [Algebra ℚ k] in
/-- Modules have small sets of classes of maps. -/
theorem small_hom_moduleCategory (a b : (moduleCategory R) _⦋0⦌) :
    Small.{u} (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (moduleCategory R)) a ⟶
      Truncated.HomotopyCategory.mk b) := by
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject a
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject b
  exact small_of_surjective (f := fun c : DGModule.homCycles P.toDGModule Q.toDGModule 0 =>
    Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated)
      fun y => exists_homMk_chainMapEdge y

end

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- **The modules over a semifree algebra are presentable.** -/
theorem isPresentable_moduleCategory [Quasicategory (moduleCategory R)] :
    InfinityCat.IsPresentable.{u} (moduleCategory R) :=
  isPresentableCategory_of_detecting (isCocomplete_moduleCategory R)
    (exists_small_homSpace_of_small_hom
      (fun _ => hasColimitsOfShape_moduleCategory R _ fun _ => inferInstance)
      (small_hom_moduleCategory R)) Cardinal.isRegular_aleph0
    (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
    (by rintro _ ⟨n, rfl⟩; exact isCardinalCompact_shift_unit R n)
    (detectsInvertible_unitShifts R)

end DerivedGeometry.StableSheaves

end

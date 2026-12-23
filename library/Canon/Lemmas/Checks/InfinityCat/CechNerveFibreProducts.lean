import Canon.Lemmas.Checks.InfinityCat.ConerveOfPushouts
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# Čech nerves from fibre products

In an infinity-category with fibre products every morphism has an augmented Čech nerve: its opposite
has a conerve in the opposite infinity-category, which has pushouts.

## Main results

* `Checks.CechNerves.exists_isAugmentedCechNerve`: nerves from fibre products.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace Checks.CechNerves

/-- **With fibre products every morphism has an augmented Čech nerve.** -/
theorem exists_isAugmentedCechNerve {D : SSet.{u}} [Quasicategory D]
    (hD : InfinityCat.HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D.op) {c d : D _⦋0⦌}
    (f : SSet.Edge c d) : ∃ X, IsAugmentedCechNerve f X := by
  obtain ⟨C, rfl⟩ : ∃ C : SSet.{u}, D = C.op := ⟨D.op, (LeftExactCone.op_op D).symm⟩
  have : Quasicategory C := LeftExactCone.op_op C ▸ SSet.JoyalHorn.quasicategory_op (S := C.op)
  rw [LeftExactCone.op_op C] at hD
  obtain ⟨e, rfl⟩ := exists_opEdge_eq f
  obtain ⟨X, hX⟩ := ConerveOfPushouts.exists_isAugmentedCechConerve hD e
  exact ⟨_, hX⟩

end Checks.CechNerves

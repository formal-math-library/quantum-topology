import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.InfinityCat.LeftClasses.Compact

/-!
# The unit and its shifts are compact modules

A map out of a shift of the algebra is a homology class, so in the homotopy category of modules
the shifts meet coproducts finitely and lift along maps; the modules being stable and cocomplete,
the shifts, and with them the algebra itself, are compact.

## Main results

* `DerivedGeometry.isCardinalCompact_shift_unit`: the shifts of the algebra are compact.
* `DerivedGeometry.isCardinalCompact_unitObject`: the algebra is compact.
-/

universe u

open CategoryTheory Limits SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- **The shifts of the algebra are compact modules.** -/
theorem isCardinalCompact_shift_unit (n : ℤ) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := by
  have := quasicategory_moduleCategory R
  obtain ⟨o, ho⟩ := (isStableCategory_moduleCategory R).exists_zero
  let _ : HasZeroMorphisms ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    (isZero_hoObj ho).hasZeroMorphisms
  exact isCardinalCompact_aleph0_of_meetsFinitely (isStableCategory_moduleCategory R)
    (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)
    (meetsFinitely_shift_unit R n) (liftsAlong_shift_unit R n)

omit [CharZero k] in
/-- The algebra is its shift by zero. -/
theorem shift_zero_unit (A : DGAlgCat.{u} k) :
    (SemifreeModule.unit A).shift 0 = SemifreeModule.unit A := by
  have h : ∀ i, (SemifreeModule.unit A).shiftDifferential 0 i = 0 := fun i => by
    show ((0 : ℤ).negOnePow : ℤ) • (SemifreeModule.unit A).suspend 0 0 = 0
    rw [map_zero, smul_zero]
  unfold SemifreeModule.shift
  simp only [funext h]
  rfl

/-- **The algebra is a compact module.** -/
theorem isCardinalCompact_unitObject :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (unitObject R) := by
  have h := isCardinalCompact_shift_unit R 0
  rwa [shift_zero_unit] at h

end DerivedGeometry

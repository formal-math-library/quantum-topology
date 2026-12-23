import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable

/-!
# The modules over a semifree algebra are presentable

The shifts of the unit are compact and detect invertible edges, so they generate the modules.

## Main results

* `DerivedGeometry.isPresentable_moduleCategory`.
-/

universe u

open CategoryTheory Simplicial InfinityCat
open SSet (Quasicategory)

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The modules over a semifree algebra are presentable once the shifts of its unit are
compact. -/
theorem isPresentable_moduleCategory_of_compact_unitShifts
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hu : ∀ n : ℤ, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) :
    ∃ h : Quasicategory (moduleCategory R),
      @InfinityCat.IsPresentable.{u} (moduleCategory R) h := by
  have : Small.{u} (Set.range fun n : ℤ =>
      moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :=
    inferInstanceAs (Small.{u} (Set.range _))
  exact isPresentable_moduleCategory_of_detecting R Cardinal.isRegular_aleph0
    (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
    (fun g ⟨n, hn⟩ => hn ▸ hu n) (detectsInvertible_unitShifts R)

/-- The modules over a semifree algebra are presentable. -/
theorem isPresentable_moduleCategory (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ h : SSet.Quasicategory (moduleCategory R),
      @InfinityCat.IsPresentable.{u} (moduleCategory R) h :=
  isPresentable_moduleCategory_of_compact_unitShifts R (isCardinalCompact_shift_unit R)

end DerivedGeometry

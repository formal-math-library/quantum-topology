import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionCorners

/-!
# Exact functors of modules that keep the unit keep its shifts

Suspensions of modules are the shifts, and in a stable infinity-category suspensions determine
and are determined by their sources.  So a functor between the modules over two algebras that
preserves small colimits and sends the unit to the unit sends each shift of the unit to the shift.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.24 and Section 7.2.2.

## Main results

* `DerivedGeometry.nonempty_iso_map_shift_unit`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

open SemifreeModule

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Each shift of the unit is suspended to an object isomorphic to the next. -/
theorem exists_isSuspension_shift_unit (n : ℤ) :
    ∃ y, InfinityCat.IsSuspension (moduleCategory R)
        (moduleObject R ((unit R.1.obj).shift n)) y ∧
      Nonempty (hoObj y ≅ hoObj (moduleObject R ((unit R.1.obj).shift (n + 1)))) := by
  exact ⟨_, isSuspension_shift_one _, nonempty_shift_add_iso (unit R.1.obj) n 1⟩

/-- **A colimit preserving functor that keeps the unit keeps its shifts.** -/
theorem nonempty_iso_map_shift_unit {F : moduleCategory R ⟶ moduleCategory S}
    (hF : SSet.PreservesSmallColimits.{u} F)
    (hu : Nonempty (hoObj (F.app _ (unitObject R)) ≅ hoObj (unitObject S))) (n : ℤ) :
    Nonempty (hoObj (F.app _ (moduleObject R ((unit R.1.obj).shift n))) ≅
      hoObj (moduleObject S ((unit S.1.obj).shift n))) := by
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory S
  have hS := isStableCategory_moduleCategory S
  let V : ℤ → Prop := fun m =>
    Nonempty (hoObj (F.app _ (moduleObject R ((unit R.1.obj).shift m))) ≅
      hoObj (moduleObject S ((unit S.1.obj).shift m)))
  have h0 : V 0 := by
    simp only [V, shift_zero_unit]
    exact hu
  have step : ∀ m, V m ↔ V (m + 1) := fun m => by
    obtain ⟨y, hy, ⟨i⟩⟩ := exists_isSuspension_shift_unit (R := R) m
    obtain ⟨y', hy', ⟨i'⟩⟩ := exists_isSuspension_shift_unit (R := S) m
    have hFy : InfinityCat.IsSuspension (moduleCategory S) (F.app _ _) (F.app _ y) :=
      isSuspension_map ((preservesSmallColimits_iff _).1 hF _ fun _ => inferInstance)
        (fun v hv => isZeroVertex_app_of_preservesSmallColimits hF hS.exists_zero hv) hy
    let j := (hoFunctor.map F).toFunctor.mapIso i
    exact (nonempty_iso_iff_of_isSuspension hS hFy hy').trans
      ⟨fun ⟨e⟩ => ⟨j.symm ≪≫ e ≪≫ i'⟩, fun ⟨e⟩ => ⟨j ≪≫ e ≪≫ i'.symm⟩⟩
  change V n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ m hm => exact (step m).1 hm
  | pred m hm =>
    refine (step (-m - 1)).2 ?_
    rwa [sub_add_cancel]

end DerivedGeometry

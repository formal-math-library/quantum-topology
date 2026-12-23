import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.Homology
import Mathlib.Algebra.DirectSum.Module

/-!
# Graded modules with zero differential

A graded module over the ground ring is a dg module over the ground algebra with zero
differential; its cycles in degree `n` are the elements of degree `n` and it has no boundaries.
-/

noncomputable section

namespace DerivedGeometry.DGModule.ZeroDifferential

open CategoryTheory DirectSum

variable (P : Type) [CommRing P]
  (N : ℤ → Type) [∀ n, AddCommGroup (N n)] [∀ n, Module P (N n)]

/-- A graded module over the ground ring, as a dg module with zero differential. -/
abbrev zeroDiff : DGModule (groundDGAlgCat P) where
  carrier := ⨁ n, N n
  addCommGroup := inferInstance
  module := (inferInstance : Module P (⨁ n, N n))
  deg n := (DirectSum.of N n).range
  isInternal := by
    classical
    let r : (⨁ n, N n) →+ ⨁ n, (DirectSum.of N n).range :=
      DirectSum.map fun n => (DirectSum.of N n).rangeRestrict
    have hr : Function.Surjective r :=
      (DirectSum.map_surjective _).2 fun n => (DirectSum.of N n).rangeRestrict_surjective
    have hid : ∀ x, DirectSum.coeAddMonoidHom (fun n => (DirectSum.of N n).range) (r x) = x :=
      fun x => DFunLike.congr_fun (show (DirectSum.coeAddMonoidHom _).comp r = AddMonoidHom.id _
        from DirectSum.addHom_ext fun n y => by simp [r]) x
    refine ⟨fun x y hxy => ?_, fun x => ⟨r x, hid x⟩⟩
    obtain ⟨a, rfl⟩ := hr x
    obtain ⟨b, rfl⟩ := hr y
    exact congrArg r ((hid a).symm.trans (hxy.trans (hid b)))
  smul_mem {m n a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      obtain ⟨y, rfl⟩ := hx
      rw [zero_add]
      exact ⟨(show P from a) • y, DirectSum.of_smul (R := P) n _ y⟩
    · obtain rfl : a = 0 := eq_zero_of_mem_groundDeg P hm ha
      exact (zero_smul P x).symm ▸ zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_smul x _ := by simp

variable {P N}

/-- The cycles of a graded module with zero differential are the whole degree. -/
theorem cycles_zeroDiff (n : ℤ) : (zeroDiff P N).cycles n = (DirectSum.of N n).range :=
  le_antisymm inf_le_left (le_inf le_rfl fun _ _ => rfl)

/-- A graded module with zero differential has no boundaries. -/
theorem boundaries_zeroDiff (n : ℤ) : (zeroDiff P N).boundaries n = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, -, rfl⟩
  exact rfl

end DerivedGeometry.DGModule.ZeroDifferential

end

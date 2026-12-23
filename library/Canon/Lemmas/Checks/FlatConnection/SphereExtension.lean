/-
The central extension of the surface group in genus zero.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli

/-!
# The central extension of the group of the sphere

The extension of the fundamental group of a closed oriented surface by a central element `J` is
defined for every genus.  For the sphere the one relation says that `J` is the empty product of
commutators, so the extension is trivial.

## Main results

* `Checks.subsingleton_surfaceGroupExtension_zero`: the extension has one element in genus `0`.
-/

open FlatConnection

namespace Checks

/-- In genus zero the central extension of the surface group is trivial. -/
theorem subsingleton_surfaceGroupExtension_zero : Subsingleton (SurfaceGroupExtension 0) := by
  have h : (MonoidHom.id (SurfaceGroupExtension 0)) = 1 := PresentedGroup.ext fun o => by
    rcases o with _ | x
    · have h₀ := PresentedGroup.one_of_mem (Set.mem_insert
        (FreeGroup.map some (FreeGroup.mk (surfaceWord 0)) * (FreeGroup.of none)⁻¹)
        (Set.range fun x => FreeGroup.of none * FreeGroup.of (some x) * (FreeGroup.of none)⁻¹ *
          (FreeGroup.of (some x))⁻¹))
      have h₁ : FreeGroup.map some (FreeGroup.mk (surfaceWord 0)) =
          (1 : FreeGroup (Option (Fin 0 × Fin 2))) := rfl
      rw [h₁, one_mul, map_inv, inv_eq_one] at h₀
      exact h₀
    · exact x.1.elim0
  exact subsingleton_of_forall_eq 1 fun x => DFunLike.congr_fun h x

end Checks

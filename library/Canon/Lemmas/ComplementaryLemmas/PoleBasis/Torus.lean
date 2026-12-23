/-
The holomorphic forms on the square torus.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Torus
import Canon.Lemmas.StatementNotions.EynardOrantin.Torus

/-!
# The holomorphic forms on the square torus

## Main results

* `ComplementaryLemmas.PoleBasis.finrank_holomorphicOneForms_squareTorus`: the holomorphic forms on
  `ℂ / (ℤ + iℤ)` are the multiples of `dz`.
-/

open Manifold RiemannSurface StableMappingClass.Moduli TopologicalRecursion.SquareTorusCurve
open scoped ContDiff

namespace ComplementaryLemmas.PoleBasis

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- The projection of the plane onto the torus. -/
theorem isTorusMap_proj : IsTorusMap Complex.I SquareTorus.proj where
  mdifferentiable := (SquareTorus.isLocalHomeomorph_proj.contMDiff_of_chartedSpaceOfRightInverse
    SquareTorus.proj_lift rfl (SquareTorus.exists_deck ω)).mdifferentiable (by simp)
  isLocalHomeomorph := SquareTorus.isLocalHomeomorph_proj
  surjective q := ⟨_, SquareTorus.proj_lift q⟩
  eq_iff z w := by
    refine ⟨fun h => ?_, fun ⟨m, n, h⟩ => ?_⟩
    · obtain ⟨m, n, rfl⟩ := exists_int_of_proj_eq h
      exact ⟨m, n, add_sub_cancel_left _ _⟩
    · rw [← proj_add_int z m n, ← h, add_sub_cancel]

/-- The holomorphic forms on the torus are the multiples of `dz`. -/
theorem finrank_holomorphicOneForms_squareTorus :
    Module.finrank ℂ (holomorphicOneForms SquareTorus) = 1 := by
  rw [finrank_holomorphicOneForms, isTorusMap_proj.genus_eq_one]

end ComplementaryLemmas.PoleBasis

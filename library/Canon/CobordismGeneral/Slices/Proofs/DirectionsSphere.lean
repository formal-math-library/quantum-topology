import Canon.CobordismGeneral.Slices.Proofs.Setting
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible

/-!
# The directions as a sphere

The unit vectors of `ℝⁿ⁺¹` in coordinates are the unit sphere of Euclidean space.  So with one
of them left out they form a contractible space.

## Main definitions

* `CobordismGeneral.Slices.directionsHomeomorph n`: the identification with the sphere.

## Main results

* `CobordismGeneral.Slices.contractibleSpace_directions_ne`: the directions without one of them.
-/

open Matrix

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

/-- A vector in coordinates is a unit vector exactly when it is on the unit sphere. -/
theorem norm_toLp_eq_one_iff (b : Fin (n + 1) → ℝ) :
    ‖WithLp.toLp 2 b‖ = 1 ↔ b ⬝ᵥ b = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [dotProduct, sq]

/-- The unit vectors of `ℝⁿ⁺¹` in coordinates are the unit sphere. -/
def directionsHomeomorph (n : ℕ) :
    Directions n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun b := ⟨WithLp.toLp 2 b.1, mem_sphere_zero_iff_norm.2 ((norm_toLp_eq_one_iff b.1).2 b.2)⟩
  invFun x := ⟨x.1.ofLp, (norm_toLp_eq_one_iff x.1.ofLp).1 (mem_sphere_zero_iff_norm.1 x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _

/-- **The directions without one of them form a contractible space.** -/
theorem contractibleSpace_directions_ne (b₀ : Directions n) :
    ContractibleSpace {b : Directions n | b ≠ b₀} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let e := stereographic' n (directionsHomeomorph n b₀)
  have hs : ∀ b : Directions n, directionsHomeomorph n b ∈ e.source ↔ b ≠ b₀ := fun b ↦ by
    simp [e]
  let ψ : {b : Directions n | b ≠ b₀} ≃ₜ e.source :=
    (directionsHomeomorph n).subtype fun b ↦ (hs b).symm
  have htarget : e.target = Set.univ := stereographic'_target _
  exact ((ψ.trans e.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr htarget).trans (Homeomorph.Set.univ _))).contractibleSpace

end CobordismGeneral.Slices

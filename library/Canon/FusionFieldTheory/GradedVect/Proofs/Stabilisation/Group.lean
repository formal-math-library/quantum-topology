/-
The stabilisation homomorphisms of orthogonal and rotation groups.
-/
import Canon.CobordismGeneral.Slices.Proofs.Setting
import Canon.Topology.RotationGroup

/-!
# Stabilising rotations

An orthogonal matrix of size `n` is one of size `n + 1` by adding a fixed last direction. This is
a continuous homomorphism; it sends rotations to rotations.

* `FusionFieldTheory.Stabilisation.orthogonalHom n`: `O(n) → O(n + 1)`, `g ↦ diag(g, 1)`.
* `FusionFieldTheory.Stabilisation.rotationHom n`: `SO(n) → SO(n + 1)`, the same map.
-/

open Matrix CobordismGeneral.Slices

namespace FusionFieldTheory.Stabilisation

variable {n : ℕ}

/-- Bordering depends continuously on the matrix. -/
theorem continuous_borderOne :
    Continuous (borderOne : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  refine continuous_matrix fun i j => ?_
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [borderOne_castSucc_castSucc, borderOne_castSucc_last, borderOne_last_castSucc,
      borderOne_last_last] <;>
    first
    | exact continuous_const
    | exact continuous_id.matrix_elem _ _

/-- Bordering does not change the determinant. -/
theorem det_borderOne (g : Matrix (Fin n) (Fin n) ℝ) : (borderOne g).det = g.det := by
  rw [borderOne, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- The inclusion of `O(n)` in `O(n + 1)` fixing the last direction. -/
noncomputable def orthogonalHom (n : ℕ) :
    orthogonalGroup (Fin n) ℝ →ₜ* orthogonalGroup (Fin (n + 1)) ℝ where
  toMonoidHom := borderHom
  continuous_toFun := (continuous_borderOne.comp continuous_subtype_val).subtype_mk _

/-- The stabilisation of a rotation is a rotation. -/
theorem orthogonalHom_mem_rotationGroup (g : rotationGroup n) :
    orthogonalHom n (rotationGroup.inclusion n g) ∈ rotationGroup (n + 1) := by
  change (borderOne g.1.1).det = 1
  rw [det_borderOne]
  exact g.2

/-- The inclusion of `SO(n)` in `SO(n + 1)` fixing the last direction. -/
noncomputable def rotationHom (n : ℕ) : rotationGroup n →ₜ* rotationGroup (n + 1) where
  toFun g := ⟨orthogonalHom n (rotationGroup.inclusion n g), orthogonalHom_mem_rotationGroup g⟩
  map_one' := Subtype.ext (map_one ((orthogonalHom n).comp (rotationGroup.inclusion n)))
  map_mul' g h := Subtype.ext (map_mul ((orthogonalHom n).comp (rotationGroup.inclusion n)) g h)
  continuous_toFun :=
    (((orthogonalHom n).comp (rotationGroup.inclusion n)).continuous_toFun).subtype_mk _

end FusionFieldTheory.Stabilisation

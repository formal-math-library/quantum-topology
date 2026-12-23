/-
The complex of morphisms between two type D structures over the torus algebra.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Corners
import Canon.Lemmas.BorderedFloer.CurvePairing.Homology
import Mathlib.Algebra.Field.ZMod

/-!
# Morphisms of type D structures

The morphisms between two type D structures are the compatible matrices; the differential of `f`
is `δ f + f δ'`.  Its homology is the algebraic pairing of the two structures.

## Main definitions

* `BorderedFloer.CurvePairing.morphisms`: the compatible matrices.
* `BorderedFloer.CurvePairing.morphismDiff`: the differential on them.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
  (N : TypeD G) (N' : TypeD G')

/-- The space of compatible matrices from `N` to `N'`. -/
def morphisms : Submodule (ZMod 2) (Matrix G G' TorusAlgebra) where
  carrier := {f | N.IsCompatible N' f}
  zero_mem' x y := by simp
  add_mem' hf hg := isCompatible_add hf hg
  smul_mem' c f hf x y := by
    rw [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, hf x y]

/-- The differential of morphisms. -/
def morphismDiff : morphisms N N' →ₗ[ZMod 2] morphisms N N' where
  toFun f := ⟨N.δ * f.1 + f.1 * N'.δ,
    isCompatible_add (isCompatible_mul isCompatible_δ f.2) (isCompatible_mul f.2 isCompatible_δ)⟩
  map_add' f g := Subtype.ext (by
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
    abel)
  map_smul' c f := Subtype.ext (by
    simp only [Submodule.coe_smul, RingHom.id_apply, smul_add]
    rw [Matrix.mul_smul, Matrix.smul_mul])

/-- The differential of morphisms squares to zero. -/
theorem morphismDiff_comp_self : (morphismDiff N N').comp (morphismDiff N N') = 0 := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  show N.δ * (N.δ * f.1 + f.1 * N'.δ) + (N.δ * f.1 + f.1 * N'.δ) * N'.δ = 0
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc N.δ N.δ, N.δ_mul_δ, Matrix.zero_mul,
    zero_add, Matrix.mul_assoc f.1, N'.δ_mul_δ, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  exact Matrix.ext fun _ _ => Subtype.ext (Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _)

end BorderedFloer.CurvePairing

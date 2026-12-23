import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Lie.Abelian

/-!
# A Lie bialgebra structure on an abelian Lie algebra

On an abelian Lie algebra `L` every linear cobracket is a 1-cocycle. For a linear functional `ε`
and elements `a`, `b` of `L` with `ε b = 0`, the cobracket `δ x = ε x • (a ⊗ b - b ⊗ a)` satisfies
the co-Jacobi identity, so it is a Lie bialgebra structure on `L`.
-/

open scoped TensorProduct

namespace LieBialgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie bialgebra structure `δ x = ε x • (a ⊗ b - b ⊗ a)` on an abelian Lie algebra, for a
linear functional `ε` and elements `a`, `b` with `ε b = 0`. -/
noncomputable def ofAbelian [IsLieAbelian L] (ε : L →ₗ[R] R) (a b : L) (hb : ε b = 0) :
    LieBialgebra R L where
  cobracket := ε.smulRight (a ⊗ₜ[R] b - b ⊗ₜ[R] a)
  cobracket_mem_span x := by
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, rfl⟩)
  coJacobi := by
    have hδ : ∀ x : L, ε.smulRight (a ⊗ₜ[R] b - b ⊗ₜ[R] a) x = ε x • (a ⊗ₜ[R] b - b ⊗ₜ[R] a) :=
      fun x => LinearMap.smulRight_apply _ _ _
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hδ, map_smul, map_sub,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hb, zero_smul,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, sub_zero, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_sub, TensorProduct.sub_tmul,
      TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, smul_sub,
      smul_zero, zero_sub, map_neg]
    abel
  cocycle := by
    have h : ∀ (z : L) (t : L ⊗[R] L), ⁅z, t⁆ = 0 := fun z t => by
      induction t using TensorProduct.induction_on with
      | zero => exact lie_zero z
      | tmul u v => rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero,
          trivial_lie_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      | add s t hs ht => rw [lie_add, hs, ht, add_zero]
    ext x y
    change ⁅x, _⁆ - ⁅y, _⁆ - ε.smulRight (a ⊗ₜ[R] b - b ⊗ₜ[R] a) ⁅x, y⁆ = 0
    rw [h, h, trivial_lie_zero, map_zero, sub_zero, sub_zero]

/-- The cobracket of `ofAbelian ε a b hb` sends `x` to `ε x • (a ⊗ₜ b - b ⊗ₜ a)`. -/
@[simp]
theorem ofAbelian_cobracket [IsLieAbelian L] (ε : L →ₗ[R] R) (a b : L) (hb : ε b = 0) (x : L) :
    (ofAbelian ε a b hb).cobracket x = ε x • (a ⊗ₜ[R] b - b ⊗ₜ[R] a) := rfl

variable (R L) in
/-- The zero cobracket is a Lie bialgebra structure on every Lie algebra. -/
noncomputable def zero : LieBialgebra R L where
  cobracket := 0
  cobracket_mem_span _ := Submodule.zero_mem _
  coJacobi := by
    simp only [LinearMap.comp_zero, add_zero]
  cocycle := map_zero _

/-- The cobracket of the zero Lie bialgebra structure sends every element to `0`. -/
@[simp]
theorem zero_cobracket (x : L) : (zero R L).cobracket x = 0 := rfl

/-- Two Lie bialgebra structures with the same cobracket are equal. -/
theorem ext_cobracket {B B' : LieBialgebra R L} (h : B.cobracket = B'.cobracket) : B = B' := by
  cases B
  cases B'
  congr

end LieBialgebra

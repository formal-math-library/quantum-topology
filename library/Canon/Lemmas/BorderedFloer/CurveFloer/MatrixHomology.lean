/-
Homology of matrices: blocks, conjugation and tensoring with the identity.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Invariance
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The homology of a matrix

The dimension of cycles modulo boundaries of a square matrix acting on row vectors is unchanged
by conjugation and by renumbering, adds up over blocks and is multiplied by the size of an
identity factor in a Kronecker product.

## Main results

* `BorderedFloer.CurveFloer.finrank_homology_fibers`: blocks.
* `BorderedFloer.CurveFloer.finrank_homology_conj`: conjugation.
* `BorderedFloer.CurveFloer.finrank_homology_kronecker_one`: Kronecker product with the identity.
-/

open Matrix Module
open BorderedFloer.CurvePairing
open scoped Kronecker

namespace BorderedFloer.CurveFloer

variable {K : Type*} [Field K] {X Y m : Type*} [Fintype X] [Fintype Y] [Fintype m]

/-- Renumbering does not change the dimension of the homology. -/
theorem finrank_homology_submatrix (e : Y ≃ X) (M : Matrix X X K) :
    finrank K (homology (M.submatrix e e).vecMulLinear) = finrank K (homology M.vecMulLinear) := by
  refine (finrank_homology_congr (LinearEquiv.funCongrLeft K K e) M.vecMulLinear _
    fun v => funext fun j => ?_).symm
  simp only [vecMulLinear_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  exact (Fintype.sum_equiv e _ _ fun i => rfl).symm

/-- A matrix without entries between different fibres of a map is the sum of its blocks. -/
theorem finrank_homology_fibers {Q : Type*} [Fintype Q] [DecidableEq Q] (p : X → Q)
    (M : Matrix X X K) (hM : ∀ x y, p x ≠ p y → M x y = 0) :
    finrank K (homology M.vecMulLinear) = ∑ q, finrank K
      (homology (M.submatrix (Subtype.val : {x // p x = q} → X) Subtype.val).vecMulLinear) := by
  let e : (X → K) ≃ₗ[K] ∀ q, {x // p x = q} → K :=
    { toFun := fun v q x => v x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w x => w (p x) ⟨x, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun q => funext fun x => by
        obtain ⟨x, rfl⟩ := x
        rfl }
  refine finrank_homology_pi e _ fun v q => funext fun y => ?_
  change ∑ x, v x * M x y.1 = ∑ x : {x // p x = q}, v x.1 * M x.1 y.1
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => p x = q) (by simp)
    (fun x => v x * M x y.1), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · rw [hM x y.1 (by rwa [y.2]), mul_zero]

/-- Conjugation does not change the dimension of the homology. -/
theorem finrank_homology_conj [DecidableEq X] {S T : Matrix X X K} (hST : S * T = 1)
    (M : Matrix X X K) :
    finrank K (homology (T * M * S).vecMulLinear) = finrank K (homology M.vecMulLinear) := by
  have hTS : T * S = 1 := mul_eq_one_comm.1 hST
  let e : (X → K) ≃ₗ[K] (X → K) :=
    LinearEquiv.ofLinearMap T.vecMulLinear S.vecMulLinear
      (LinearMap.ext fun v => by simp [vecMul_vecMul, hST])
      (LinearMap.ext fun v => by simp [vecMul_vecMul, hTS])
  refine finrank_homology_congr e _ _ fun v => ?_
  show v ᵥ* (T * M * S) ᵥ* T = v ᵥ* T ᵥ* M
  rw [vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc _ S, hST, Matrix.mul_one]

/-- An identity factor multiplies the dimension of the homology by its size. -/
theorem finrank_homology_kronecker_one [DecidableEq m] (A : Matrix X X K) :
    finrank K (homology (A ⊗ₖ (1 : Matrix m m K)).vecMulLinear) =
      Fintype.card m * finrank K (homology A.vecMulLinear) := by
  rw [finrank_homology_fibers (fun x : X × m => x.2) _ fun x y h => by
    simp [Matrix.one_apply_ne h]]
  rw [Finset.sum_congr rfl fun q _ => ?_, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let e : X ≃ {x : X × m // x.2 = q} :=
    { toFun := fun x => ⟨(x, q), rfl⟩
      invFun := fun x => x.1.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨x, q'⟩, rfl⟩; rfl }
  rw [← finrank_homology_submatrix e]
  refine congrArg (fun B : Matrix X X K => finrank K (homology B.vecMulLinear)) ?_
  ext x y
  simp [e]

end BorderedFloer.CurveFloer

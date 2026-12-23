import Canon.Bridge.Proofs.Casson.Heegaard.Sign.AdjointMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block

/-!
# Conjugation in each slot by the member of that slot

Velocities of curves of tuples translated to the identity on the left go to those translated on
the right under conjugation of each slot by the member of that slot.

## Main results

* `Casson.HeegaardSign.slotBlock_mulVec`
* `Casson.HeegaardSign.det_slotBlock`
-/

noncomputable section

open Matrix
open Canon.CassonHeegaard (SUTwoTuple)

namespace Casson.HeegaardSign

variable {ι : Type*} [DecidableEq ι]

/-- Conjugation of the tangents of each slot by the member of that slot. -/
def slotBlock (x : SUTwoTuple ι) : Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then adMatrix (x p.1) p.2 q.2 else 0

variable [Fintype ι]

/-- The action of the conjugation of all slots. -/
theorem slotBlock_mulVec (x : SUTwoTuple ι) (v : ι × Fin 3 → ℝ) (i : ι) :
    (fun l => (slotBlock x *ᵥ v) (i, l)) = adMatrix (x i) *ᵥ fun m => v (i, m) := by
  funext l
  simp only [Matrix.mulVec, dotProduct, slotBlock, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
  simp

/-- The conjugation of all slots keeps volume and orientation. -/
theorem det_slotBlock (x : SUTwoTuple ι) : (slotBlock x).det = 1 := by
  have e : slotBlock x = (Matrix.blockDiagonal fun i => adMatrix (x i)).submatrix
      (Equiv.prodComm ι (Fin 3)) (Equiv.prodComm ι (Fin 3)) := by
    ext ⟨i, l⟩ ⟨j, m⟩
    simp [slotBlock, Matrix.blockDiagonal_apply]
  rw [e, det_submatrix_equiv_self, det_blockDiagonal]
  exact Finset.prod_eq_one fun i _ => det_adMatrix (x i)

end Casson.HeegaardSign

end

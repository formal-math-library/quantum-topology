/-
Matrices of weighted grid boundaries and their derivatives in the weight of one cell.
-/
import Canon.Lemmas.Dowlin.WeightedComplex
import Canon.Lemmas.Grid.CountOp
import Mathlib.Data.Matrix.Mul

/-!
# Matrices of weighted grid complexes

The weighted boundary of a toroidal grid as a square matrix on the grid states, with rows indexed
by the source, so that the product of matrices is composition in the order of application.  Its
square is the potential (`Grid.weightedMatrix_mul_self`).  The derivative of the weighted boundary
in the weight of one cell anticommutes with it up to the derivative of the potential in this
weight (`Grid.weightedMatrix_mul_cellDerivative_add`): in a grid complex this derivative is a
null-homotopy of the difference of two products of weights.

## Main declarations

* `Grid.rectMatrix`, `Grid.weightedMatrix`, `Grid.cellDerivative`.
* `Grid.weightedMatrix_mul_self`, `Grid.weightedMatrix_mul_cellDerivative_add`.
-/

open Finset Function

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A] (S : SignAssignment n)

/-- The matrix of a signed count of empty rectangles, rows indexed by the source. -/
noncomputable def rectMatrix (c : EmptyRectB n → A) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) A :=
  Matrix.of fun x y => rectCount S c (Finsupp.single x 1) y

/-- The entries of the matrix of a count. -/
theorem rectMatrix_apply (c : EmptyRectB n → A) (x y : Equiv.Perm (Fin n)) :
    rectMatrix S c x y = ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      if r.tgt = y then (S.sign r : ℤ) • c r else 0 := by
  rw [rectMatrix, Matrix.of_apply, rectCount_single, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply, smul_ite, smul_zero]

/-- The product of two matrices of counts is the matrix of the composite. -/
theorem rectMatrix_mul_apply (c₁ c₂ : EmptyRectB n → A) (x y : Equiv.Perm (Fin n)) :
    (rectMatrix S c₁ * rectMatrix S c₂) x y =
      rectCount S c₂ (rectCount S c₁ (Finsupp.single x 1)) y := by
  conv_rhs => rw [← Finsupp.univ_sum_single (rectCount S c₁ (Finsupp.single x 1))]
  rw [map_sum, Finsupp.finsetSum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [← Finsupp.smul_single_one z, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- A change of rings acts on the matrix of a count entry by entry. -/
theorem rectMatrix_map {B : Type*} [CommRing B] (φ : A →+* B) (c : EmptyRectB n → A) :
    (rectMatrix S c).map φ = rectMatrix S (φ ∘ c) := by
  ext x y
  rw [Matrix.map_apply, rectMatrix_apply, rectMatrix_apply, map_sum]
  exact sum_congr rfl fun r _ => by rw [apply_ite φ, map_zero, map_zsmul]; rfl

/-- The matrix of the weighted boundary. -/
noncomputable def weightedMatrix (w : Fin n × Fin n → A) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) A :=
  rectMatrix S fun r => cellWeight w r.rect.chain

/-- A change of rings commutes with the product of the weights of a 2-chain. -/
theorem map_cellWeight {B : Type*} [CommRing B] (φ : A →+* B) (w : Fin n × Fin n → A)
    (C : Fin n × Fin n → ℤ) : φ (cellWeight w C) = cellWeight (φ ∘ w) C := by
  simp [cellWeight, map_prod, map_pow]

/-- The matrix of the weighted boundary is natural in the ring. -/
theorem weightedMatrix_map {B : Type*} [CommRing B] (φ : A →+* B) (w : Fin n × Fin n → A) :
    (weightedMatrix S w).map φ = weightedMatrix S (φ ∘ w) := by
  rw [weightedMatrix, rectMatrix_map, weightedMatrix]
  congr 1
  funext r
  exact map_cellWeight φ w _

/-- **The square of the weighted matrix** is the potential. -/
theorem weightedMatrix_mul_self (hn : 2 ≤ n) (w : Fin n × Fin n → A) :
    weightedMatrix S w * weightedMatrix S w = potential w • 1 := by
  ext x y
  have h := LinearMap.congr_fun (weightedBoundary_comp_weightedBoundary S hn w)
    (Finsupp.single x 1)
  rw [LinearMap.comp_apply] at h
  rw [weightedMatrix, rectMatrix_mul_apply]
  refine (DFunLike.congr_fun h y).trans ?_
  simp [Finsupp.single_apply, Matrix.one_apply]

/-- The derivative of the weighted boundary in the weight of the cell `v`: the rectangles that
contain `v`, weighted by their other cells. -/
noncomputable def cellDerivative (w : Fin n × Fin n → A) (v : Fin n × Fin n) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) A :=
  rectMatrix S fun r => (r.rect.chain v : A) * cellWeight (update w v 1) r.rect.chain

/-- The weight of a 2-chain, with the cell `v` apart. -/
theorem cellWeight_eq_pow_mul (w : Fin n × Fin n → A) (v : Fin n × Fin n)
    (C : Fin n × Fin n → ℤ) :
    cellWeight w C = w v ^ (C v).toNat * cellWeight (update w v 1) C := by
  unfold cellWeight
  rw [← mul_prod_erase univ _ (mem_univ v), ← mul_prod_erase univ _ (mem_univ v), update_self,
    one_pow, one_mul]
  congr 1
  exact prod_congr rfl fun p hp => by rw [update_of_ne (mem_erase.1 hp).1]

/-- The derivative of the potential in the weight of the cell `v`: the product of the other
weights of its row minus that of the other weights of its column. -/
def potentialDerivative (w : Fin n × Fin n → A) (v : Fin n × Fin n) : A :=
  (∏ c, update w v 1 (c, v.2)) - ∏ c, update w v 1 (v.1, c)

/-- **The derivative homotopy.**  The weighted boundary and its derivative in the weight of one
cell anticommute up to the derivative of the potential. -/
theorem weightedMatrix_mul_cellDerivative_add (hn : 2 ≤ n) (w : Fin n × Fin n → A)
    (v : Fin n × Fin n) :
    weightedMatrix S w * cellDerivative S w v + cellDerivative S w v * weightedMatrix S w =
      potentialDerivative w v • 1 := by
  let a : EmptyRectB n → A := fun r => cellWeight w r.rect.chain
  let b : EmptyRectB n → A := fun r =>
    (r.rect.chain v : A) * cellWeight (update w v 1) r.rect.chain
  let F : (Fin n × Fin n → ℤ) → A := fun C =>
    (C v : A) * w v ^ ((C v).toNat - 1) * cellWeight (update w v 1) C
  have key := sum_rectCount_comp_rectCount S (univ : Finset Bool) (fun i => cond i a b)
    (fun i => cond i b a) F fun r₁ r₂ _ => by
      rw [Fintype.sum_bool]
      simp only [cond_true, cond_false, a, b, F]
      rw [cellWeight_eq_pow_mul w v r₁.rect.chain, cellWeight_eq_pow_mul w v r₂.rect.chain, juxt,
        cellWeight_add _ (RectB.chain_nonneg _) (RectB.chain_nonneg _), Pi.add_apply]
      rcases RectB.chain_eq_zero_or_eq_one r₁.rect v with h₁ | h₁
      · rcases RectB.chain_eq_zero_or_eq_one r₂.rect v with h₂ | h₂ <;> simp [h₁, h₂, mul_comm]
      · rcases RectB.chain_eq_zero_or_eq_one r₂.rect v with h₂ | h₂
        · simp [h₁, h₂, mul_comm]
        · simp [h₁, h₂]
          ring
  have hsum : ∑ i : Fin n, (F (hAnnulus i (finRotate n i)) - F (vAnnulus i (finRotate n i))) =
      potentialDerivative w v := by
    simp only [F, cellWeight_hAnnulus hn, cellWeight_vAnnulus hn,
      hAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hn]
    rw [sum_sub_distrib, Fintype.sum_eq_single v.2 fun i hi => by simp [Ne.symm hi],
      Fintype.sum_eq_single v.1 fun i hi => by simp [Ne.symm hi]]
    simp [potentialDerivative]
  rw [hsum] at key
  ext x y
  have h := DFunLike.congr_fun (LinearMap.congr_fun key (Finsupp.single x 1)) y
  rw [Fintype.sum_bool] at h
  rw [Matrix.add_apply, weightedMatrix, cellDerivative, rectMatrix_mul_apply,
    rectMatrix_mul_apply]
  refine h.trans ?_
  simp [Finsupp.single_apply, Matrix.one_apply]

end Grid

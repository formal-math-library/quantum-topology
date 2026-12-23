/-
Weighted counts of empty rectangles on a toroidal grid and their squares.
-/
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.Juxt
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted grid complexes

Give every cell of the toroidal grid of size `n` a weight in a commutative ring `A`.  On the free
module on the grid states, `Grid.weightedBoundary` counts the empty rectangles, each with its sign
times the product of the weights of its cells.  Its square is multiplication by the scalar
`Grid.potential`, the sum over `i` of the product of the weights in the row `i` minus the product
in the column `i` (`Grid.weightedBoundary_comp_weightedBoundary`): a weighted grid complex is a
matrix factorisation, and a complex when the potential vanishes.

The more general statement `Grid.sum_rectCount_comp_rectCount` is used to compare the terms of
the square cell by cell: if a family of pairs of coefficient functions on rectangles has a sum of
products depending only on the domain, the sum of the composites is scalar.

## Main declarations

* `Grid.rectCount`: the signed count of empty rectangles with given coefficients.
* `Grid.cellWeight`, `Grid.weightedBoundary`, `Grid.potential`.
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A] (S : SignAssignment n)

/-- The signed count of the empty rectangles with coefficients `c`, on the free module on the
grid states: the state `x` goes to the sum over the rectangles `r` from `x` of
`S.sign r * c r` times the final state of `r`. -/
noncomputable def rectCount (c : EmptyRectB n → A) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  Finsupp.linearCombination A fun x =>
    ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      (S.sign r : ℤ) • Finsupp.single r.tgt (c r)

/-- The value of `rectCount` on a state. -/
theorem rectCount_single (c : EmptyRectB n → A) (x : Equiv.Perm (Fin n)) :
    rectCount S c (Finsupp.single x 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        (S.sign r : ℤ) • Finsupp.single r.tgt (c r) := by
  rw [rectCount, Finsupp.linearCombination_single, one_smul]

/-- `rectCount` is additive in the coefficients. -/
theorem rectCount_add (c c' : EmptyRectB n → A) :
    rectCount S (c + c') = rectCount S c + rectCount S c' := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [rectCount_single, Finsupp.single_add, sum_add_distrib]

/-- `rectCount` commutes with scalars in the coefficients. -/
theorem rectCount_smul (a : A) (c : EmptyRectB n → A) :
    rectCount S (a • c) = a • rectCount S c := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lsingle_apply, rectCount_single,
    smul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by simp [Finsupp.smul_single, mul_left_comm]

/-- The count with zero coefficients is zero. -/
theorem rectCount_zero : rectCount S (0 : EmptyRectB n → A) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [rectCount_single]

/-- `rectCount` commutes with finite sums in the coefficients. -/
theorem rectCount_sum {ι : Type*} (t : Finset ι) (c : ι → EmptyRectB n → A) :
    rectCount S (∑ j ∈ t, c j) = ∑ j ∈ t, rectCount S (c j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [rectCount_zero]
  | insert j t hj ih => rw [sum_insert hj, sum_insert hj, rectCount_add, ih]

/-- The composite of two counts on a state, as a sum over juxtapositions. -/
theorem rectCount_rectCount_single (c₁ c₂ : EmptyRectB n → A) (x : Equiv.Perm (Fin n)) :
    rectCount S c₂ (rectCount S c₁ (Finsupp.single x 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) • Finsupp.single r₂.tgt (c₁ r₁ * c₂ r₂) := by
  rw [rectCount_single, map_sum]
  refine sum_congr rfl fun r₁ _ => ?_
  have h : Finsupp.single r₁.tgt (c₁ r₁) = c₁ r₁ • Finsupp.single r₁.tgt (1 : A) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [map_zsmul, h, map_smul, rectCount_single, smul_sum, smul_sum]
  refine sum_congr rfl fun r₂ _ => ?_
  rw [smul_comm (c₁ r₁), Finsupp.smul_single, smul_eq_mul, smul_smul, Units.val_mul]

/-- **Composites of weighted counts.**  If the sum over a family of pairs of coefficient functions
of the products of their values on two rectangles that can be juxtaposed is a function `F` of the
domain, the sum of the composites is the scalar `∑ i, (F (row i) - F (column i))`. -/
theorem sum_rectCount_comp_rectCount {ι : Type*} (t : Finset ι)
    (c₁ c₂ : ι → EmptyRectB n → A) (F : (Fin n × Fin n → ℤ) → A)
    (h : ∀ r₁ r₂ : EmptyRectB n, r₂.src = r₁.tgt →
      ∑ j ∈ t, c₁ j r₁ * c₂ j r₂ = F (juxt r₁ r₂)) :
    ∑ j ∈ t, rectCount S (c₂ j) ∘ₗ rectCount S (c₁ j) =
      (∑ i : Fin n, (F (hAnnulus i (finRotate n i)) - F (vAnnulus i (finRotate n i)))) •
        LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, Finsupp.lsingle_apply,
    LinearMap.smul_apply, LinearMap.id_apply, rectCount_rectCount_single]
  rw [sum_comm]
  have key := S.sum_juxt (fun C z => Finsupp.single z (F C)) x
  simp only [← Finsupp.single_sub, ← Finsupp.single_finsetSum] at key
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← key]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r₂ hr₂ => ?_
  rw [← h r₁ r₂ (mem_filter.1 hr₂).2, Finsupp.single_finsetSum, smul_sum]

/-- The product of the weights of the cells of a 2-chain, with multiplicity. -/
def cellWeight (w : Fin n × Fin n → A) (C : Fin n × Fin n → ℤ) : A :=
  ∏ p, w p ^ (C p).toNat

/-- The weight of a sum of non-negative 2-chains is the product of the weights. -/
theorem cellWeight_add (w : Fin n × Fin n → A) {C D : Fin n × Fin n → ℤ} (hC : ∀ p, 0 ≤ C p)
    (hD : ∀ p, 0 ≤ D p) : cellWeight w (C + D) = cellWeight w C * cellWeight w D := by
  rw [cellWeight, cellWeight, cellWeight, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by rw [Pi.add_apply, Int.toNat_add (hC p) (hD p), pow_add]

/-- The weight of a product of weights is the product of the weights. -/
theorem cellWeight_mul (w w' : Fin n × Fin n → A) (C : Fin n × Fin n → ℤ) :
    cellWeight (w * w') C = cellWeight w C * cellWeight w' C := by
  rw [cellWeight, cellWeight, cellWeight, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by rw [Pi.mul_apply, mul_pow]

/-- The weight of a row is the product of the weights of its cells. -/
theorem cellWeight_hAnnulus (hn : 2 ≤ n) (w : Fin n × Fin n → A) (i : Fin n) :
    cellWeight w (hAnnulus i (finRotate n i)) = ∏ c, w (c, i) := by
  rw [cellWeight, Fintype.prod_prod_type]
  refine prod_congr rfl fun c _ => ?_
  rw [Fintype.prod_eq_single i fun j hj => by rw [hAnnulus_finRotate_apply hn]; simp [hj],
    hAnnulus_finRotate_apply hn]
  simp

/-- The weight of a column is the product of the weights of its cells. -/
theorem cellWeight_vAnnulus (hn : 2 ≤ n) (w : Fin n × Fin n → A) (i : Fin n) :
    cellWeight w (vAnnulus i (finRotate n i)) = ∏ c, w (i, c) := by
  rw [cellWeight, Fintype.prod_prod_type,
    Fintype.prod_eq_single i fun j hj => prod_eq_one fun c _ => by
      rw [vAnnulus_finRotate_apply hn]; simp [hj]]
  refine prod_congr rfl fun c _ => ?_
  rw [vAnnulus_finRotate_apply hn]
  simp

/-- The boundary of the weighted grid complex: every empty rectangle counts with its sign times
the product of the weights of its cells. -/
noncomputable def weightedBoundary (w : Fin n × Fin n → A) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  rectCount S fun r => cellWeight w r.rect.chain

/-- The sum over `i` of the product of the weights in row `i` minus that in column `i`. -/
def potential (w : Fin n × Fin n → A) : A :=
  ∑ i : Fin n, ((∏ c, w (c, i)) - ∏ c, w (i, c))

/-- **The square of a weighted grid boundary** is multiplication by its potential. -/
theorem weightedBoundary_comp_weightedBoundary (hn : 2 ≤ n) (w : Fin n × Fin n → A) :
    weightedBoundary S w ∘ₗ weightedBoundary S w = potential w • LinearMap.id := by
  have h := sum_rectCount_comp_rectCount S (univ : Finset Unit)
    (fun _ r => cellWeight w r.rect.chain) (fun _ r => cellWeight w r.rect.chain) (cellWeight w)
    (fun r₁ r₂ _ => by
      rw [Fintype.sum_unique, juxt, cellWeight_add w (RectB.chain_nonneg _)
        (RectB.chain_nonneg _)])
  simp only [Fintype.sum_unique, cellWeight_hAnnulus hn, cellWeight_vAnnulus hn] at h
  exact h

end Grid

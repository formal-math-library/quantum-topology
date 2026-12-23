/-
Signs and products of three elements in a graded commutative algebra with weights.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Basic

/-!
# Products of three elements

## Main results

* `BVTheory.WeightedAlgebra.tripleConst_swap`, `BVTheory.WeightedAlgebra.tripleConst_rotate`:
  products of three basis elements in another order.
-/

noncomputable section

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The Koszul sign of passing two components of fields past one another. -/
def passSign (b c : Fin A.size) : ℝ := (-1) ^ ((A.degree b - 1) * (A.degree c - 1))

/-- The coefficient of `e` in the product of `b`, `c` and `d`. -/
def tripleConst (b c d e : Fin A.size) : ℝ := ∑ f, A.mul b c f * A.mul f d e

/-- The multiplication with `e_i` has degree one. -/
theorem degree_of_linearConst {i : Fin n} {b a : Fin A.size} (h : A.linearConst i b a ≠ 0) :
    A.degree b + 1 = A.degree a := by
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← A.degree_mul g b a (right_ne_zero_of_mul hg), A.degree_gen i g (left_ne_zero_of_mul hg),
    add_comm]

/-- The multiplication with `e_i` keeps the weights. -/
theorem weight_of_linearConst {i : Fin n} {b a : Fin A.size} (h : A.linearConst i b a ≠ 0) :
    A.weight a = A.weight b := by
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← A.weight_mul g b a (right_ne_zero_of_mul hg), A.weight_gen i g (left_ne_zero_of_mul hg)]
  ring

theorem parity_mul_parity (b : Fin A.size) : A.parity b * A.parity b = 1 := by
  rw [parity, neg_one_zpow_mul, Even.neg_one_zpow ⟨_, rfl⟩]

/-- The sign of a factor and of the product. -/
theorem parity_mul {b c a : Fin A.size} (h : A.mul b c a ≠ 0) :
    A.parity a * A.parity b = A.parity c := by
  rw [parity, parity, parity, neg_one_zpow_mul, ← A.degree_mul b c a h]
  exact neg_one_zpow_congr (by
    push_cast
    generalize (A.degree b : ZMod 2) = b
    generalize (A.degree c : ZMod 2) = c
    revert b c
    decide)

/-- The signs of passing an element as a field and as an element of the algebra. -/
theorem passSign_mul_parity (b c : Fin A.size) :
    A.passSign b c * A.parity c * (-1) ^ (A.degree b * A.degree c) = -A.parity b := by
  rw [passSign, parity, parity, neg_one_zpow_mul, neg_one_zpow_mul,
    show -(-1 : ℝ) ^ A.degree b = (-1) ^ (1 + A.degree b) by
      rw [zpow_add₀ (by norm_num), zpow_one, neg_one_mul]]
  exact neg_one_zpow_congr (by
    push_cast
    generalize (A.degree b : ZMod 2) = b
    generalize (A.degree c : ZMod 2) = c
    revert b c
    decide)

theorem tripleConst_swap (b c d e : Fin A.size) :
    A.passSign c d * A.parity d * A.tripleConst b d c e =
      -(A.parity c * A.tripleConst b c d e) := by
  have h : A.tripleConst b d c e =
      (-1) ^ (A.degree c * A.degree d) * A.tripleConst b c d e := by
    rw [tripleConst, tripleConst, A.mul_assoc, A.mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [A.mul_swap c d f, _root_.mul_assoc]
  rw [h, ← _root_.mul_assoc, A.passSign_mul_parity, neg_mul]

theorem tripleConst_rotate (b c d e : Fin A.size) :
    A.passSign b c * A.passSign b d * A.parity d * A.tripleConst c d b e =
      A.parity c * A.tripleConst b c d e := by
  have h : A.tripleConst c d b e =
      (-1) ^ (A.degree b * (A.degree c + A.degree d)) * A.tripleConst b c d e := by
    rw [tripleConst, tripleConst, A.mul_assoc b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : A.mul c d f = 0
    · simp [hf]
    · rw [A.mul_swap b f e, A.degree_mul c d f hf]
      ring
  have hs : A.passSign b c * A.passSign b d * A.parity d *
      (-1) ^ (A.degree b * (A.degree c + A.degree d)) = A.parity c := by
    rw [passSign, passSign, parity, parity, neg_one_zpow_mul, neg_one_zpow_mul, neg_one_zpow_mul]
    exact neg_one_zpow_congr (by
      push_cast
      generalize (A.degree b : ZMod 2) = b
      generalize (A.degree c : ZMod 2) = c
      generalize (A.degree d : ZMod 2) = d
      revert b c d
      decide)
  rw [h, ← _root_.mul_assoc, hs]

end BVTheory.WeightedAlgebra

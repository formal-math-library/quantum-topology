/-
The braid relations of involutions are the relations of a Coxeter group.
-/
import Canon.Coxeter.BraidRelation

/-!
# Braid relations of involutions

## Main results

* `CoxeterMatrix.braidRelationHolds_iff_pow`: for involutions `s`, `r` the braid relation with `m`
  factors is `(s * r) ^ m = 1`.
* `CoxeterMatrix.isLiftable_iff_involutions`: a Coxeter group is presented by involutions that
  satisfy the braid relations.
-/

namespace CoxeterMatrix

variable {B G : Type*} [Group G] {f : B → G}

/-- The alternating products with an even and with an odd number of factors. -/
private theorem prod_alternatingWordFrom (i i' : B) (k : ℕ) :
    ((alternatingWordFrom i i' (2 * k)).map f).prod = (f i * f i') ^ k ∧
      ((alternatingWordFrom i i' (2 * k + 1)).map f).prod = (f i * f i') ^ k * f i := by
  induction k with
  | zero => simp [alternatingWordFrom]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ', mul_assoc (f i * f i'), ← ih.2, ← ih.1]
    simp [alternatingWordFrom, mul_assoc]

/-- **The braid relation of two involutions** `s` and `r` with `m` factors says that
`(s * r) ^ m = 1`. -/
theorem braidRelationHolds_iff_pow (M : CoxeterMatrix B) {i i' : B} (hi : f i * f i = 1)
    (hi' : f i' * f i' = 1) : M.BraidRelationHolds f i i' ↔ (f i * f i') ^ M i i' = 1 := by
  have h : f i' * f i = (f i * f i')⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hi, inv_eq_of_mul_eq_one_left hi']
  rcases Nat.even_or_odd' (M i i') with ⟨k, hk | hk⟩ <;> rw [BraidRelationHolds, hk]
  · rw [(prod_alternatingWordFrom i i' k).1, (prod_alternatingWordFrom i' i k).1, h, inv_pow,
      eq_inv_iff_mul_eq_one, ← pow_add, two_mul]
  · rw [(prod_alternatingWordFrom i i' k).2, (prod_alternatingWordFrom i' i k).2, h, inv_pow,
      eq_inv_mul_iff_mul_eq, ← mul_inv_eq_one, inv_eq_of_mul_eq_one_left hi', ← mul_assoc,
      ← pow_add, ← two_mul, mul_assoc, ← pow_succ]

/-- **A Coxeter group is presented by involutions that satisfy the braid relations.** -/
theorem isLiftable_iff_involutions (M : CoxeterMatrix B) :
    M.IsLiftable f ↔ (∀ i, f i * f i = 1) ∧ ∀ i i', M.BraidRelationHolds f i i' := by
  refine ⟨fun h => ?_, fun h i i' => (M.braidRelationHolds_iff_pow (h.1 i) (h.1 i')).1 (h.2 i i')⟩
  have h1 (i : B) : f i * f i = 1 := by simpa using h i i
  exact ⟨h1, fun i i' => (M.braidRelationHolds_iff_pow (h1 i) (h1 i')).2 (h i i')⟩

end CoxeterMatrix

/-
Spaces of forms with an invariant pairing.
-/
import Canon.Lemmas.FieldTheory.FormTheory.Operators

/-!
# Spaces of forms with an invariant pairing

The fields of a free topological theory on `ℝⁿ` are forms with values in a graded vector space, with
a pairing of degree `-1`.  Forms together with the dual space always make such a theory, that of
the action `∫ B dA`.

## Main definitions

* `BVTheory.PairedForms`: such spaces of forms.
* `BVTheory.FormOperators.cotangent`: forms together with the dual space.
-/

open Matrix

noncomputable section

namespace BVTheory

/-- A graded space of forms with a nondegenerate pairing of degree `-1` for which the exterior
multiplications and the contractions are skew, in the graded sense. -/
structure PairedForms (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] extends
    FormOperators n κ where
  /-- The degree of a basis element as a field. -/
  degree : κ → ℤ
  /-- The pairing. -/
  pairing : Matrix κ κ ℝ
  degree_wedge : ∀ i a b, wedge i a b ≠ 0 → degree a = degree b + 1
  degree_contract : ∀ i a b, contract i a b ≠ 0 → degree b = degree a + 1
  degree_pairing : ∀ a b, pairing a b ≠ 0 → degree a + degree b = 1
  transpose_pairing : pairingᵀ = -pairing
  transpose_mul_pairing : pairingᵀ * pairing = 1
  weight_pairing : ∀ a b, pairing a b ≠ 0 → weight a + weight b = n
  wedge_pairing : ∀ i,
    (wedge i)ᵀ * pairing = diagonal (fun a => (-1) ^ degree a) * pairing * wedge i
  contract_pairing : ∀ i,
    (contract i)ᵀ * pairing = -(diagonal (fun a => (-1) ^ degree a) * pairing * contract i)

namespace FormOperators

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (X : FormOperators n ι)

/-- The sign of a basis element of odd degree. -/
def parity : Matrix ι ι ℝ := diagonal fun a => (-1) ^ X.weight a

theorem parity_mul_self : X.parity * X.parity = 1 := by
  simp [parity, ← mul_pow]

theorem transpose_wedge_mul_parity (i : Fin n) :
    X.parity * (X.wedge i)ᵀ = -((X.wedge i)ᵀ * X.parity) := by
  ext a b
  simp only [parity, diagonal_mul, mul_diagonal, transpose_apply, Matrix.neg_apply]
  by_cases h : X.wedge i b a = 0
  · simp [h]
  · rw [X.weight_wedge i b a h, pow_succ]
    ring

theorem transpose_contract_mul_parity (i : Fin n) :
    X.parity * (X.contract i)ᵀ = -((X.contract i)ᵀ * X.parity) := by
  ext a b
  simp only [parity, diagonal_mul, mul_diagonal, transpose_apply, Matrix.neg_apply]
  by_cases h : X.contract i b a = 0
  · simp [h]
  · rw [X.weight_contract i b a h, pow_succ]
    ring

theorem sum_contract_wedge :
    ∑ i, X.contract i * X.wedge i = diagonal fun a => ((n - X.weight a : ℕ) : ℝ) := by
  have h (i : Fin n) : X.contract i * X.wedge i = 1 - X.wedge i * X.contract i :=
    eq_sub_of_add_eq' ((X.wedge_contract i i).trans (if_pos rfl))
  have h' (a b : ι) := congrFun (congrFun X.sum_wedge_contract a) b
  ext a b
  simp only [Matrix.sum_apply] at h' ⊢
  simp only [h, Matrix.sub_apply, Finset.sum_sub_distrib, h']
  by_cases hab : a = b
  · subst hab
    simp [Nat.cast_sub (X.weight_le a)]
  · simp [hab]

/-- A product of two odd operators on the dual space. -/
theorem transpose_mul_parity_mul {A B : Matrix ι ι ℝ} (h : X.parity * Bᵀ = -(Bᵀ * X.parity)) :
    Aᵀ * X.parity * (Bᵀ * X.parity) = -(B * A)ᵀ := by
  rw [mul_assoc, ← mul_assoc X.parity, h, neg_mul, mul_assoc, parity_mul_self, mul_one, mul_neg,
    transpose_mul]

/-- The signs of the degrees of the forms and of the elements of the dual space. -/
theorem diagonal_degree_cotangent : (diagonal fun a => (-1 : ℝ) ^ (Sum.elim
    (fun a => (X.weight a - 1 : ℤ)) (fun a => 2 - X.weight a) a : ℤ)) =
      fromBlocks (-X.parity) 0 0 X.parity := by
  rw [parity, diagonal_neg, fromBlocks_diagonal]
  refine congrArg _ (funext ?_)
  rintro (a | a)
  · simp [zpow_sub₀, div_neg]
  · simp [zpow_sub₀, ← inv_pow]

/-- **Forms together with the dual space**: the fields of the theory `∫ B dA`. -/
def cotangent : PairedForms n (ι ⊕ ι) where
  weight := Sum.elim X.weight fun a => n - X.weight a
  wedge i := fromBlocks (X.wedge i) 0 0 ((X.wedge i)ᵀ * X.parity)
  contract i := fromBlocks (X.contract i) 0 0 (-((X.contract i)ᵀ * X.parity))
  weight_le := by
    rintro (a | a)
    · exact X.weight_le a
    · exact Nat.sub_le _ _
  weight_wedge i := by
    rintro (a | a) (b | b) h
    · exact X.weight_wedge i a b h
    · simp at h
    · simp at h
    · have h' : X.wedge i b a ≠ 0 := fun h0 => h (by simp [parity, h0])
      have := X.weight_wedge i b a h'
      have := X.weight_le b
      simp only [Sum.elim_inr]
      omega
  weight_contract i := by
    rintro (a | a) (b | b) h
    · exact X.weight_contract i a b h
    · simp at h
    · simp at h
    · have h' : X.contract i b a ≠ 0 := fun h0 => h (by simp [parity, h0])
      have := X.weight_contract i b a h'
      have := X.weight_le a
      simp only [Sum.elim_inr]
      omega
  wedge_anticomm i j := by
    simp only [fromBlocks_multiply, fromBlocks_add, mul_zero, zero_mul, add_zero, zero_add,
      X.transpose_mul_parity_mul (X.transpose_wedge_mul_parity _)]
    rw [← neg_add, ← transpose_add, X.wedge_anticomm, X.wedge_anticomm, transpose_zero, neg_zero,
      fromBlocks_zero]
  contract_anticomm i j := by
    simp only [fromBlocks_multiply, fromBlocks_add, mul_zero, zero_mul, add_zero, zero_add,
      neg_mul_neg, X.transpose_mul_parity_mul (X.transpose_contract_mul_parity _)]
    rw [← neg_add, ← transpose_add, X.contract_anticomm, X.contract_anticomm, transpose_zero,
      neg_zero, fromBlocks_zero]
  wedge_contract i j := by
    simp only [fromBlocks_multiply, fromBlocks_add, mul_zero, zero_mul, add_zero, zero_add,
      mul_neg, neg_mul, neg_neg, neg_zero,
      X.transpose_mul_parity_mul (X.transpose_wedge_mul_parity _),
      X.transpose_mul_parity_mul (X.transpose_contract_mul_parity _)]
    rw [← transpose_add, add_comm (X.contract j * _), X.wedge_contract]
    split_ifs <;> simp
  sum_wedge_contract := by
    have h (a b : ι) := congrFun (congrFun X.sum_wedge_contract a) b
    have h' (a b : ι) := congrFun (congrFun X.sum_contract_wedge a) b
    simp only [Matrix.sum_apply] at h h'
    simp only [fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_neg,
      X.transpose_mul_parity_mul (X.transpose_contract_mul_parity _)]
    ext (a | a) (b | b)
    · simp [Matrix.sum_apply, h, diagonal_apply]
    · simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply]
    · simp only [Matrix.sum_apply, fromBlocks_apply₂₂, transpose_apply, h', diagonal_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, Ne.symm hab]
  degree := Sum.elim (fun a => X.weight a - 1) fun a => 2 - X.weight a
  pairing := fromBlocks 0 1 (-1) 0
  degree_wedge i := by
    rintro (a | a) (b | b) h
    · have := X.weight_wedge i a b h
      simp only [Sum.elim_inl]
      omega
    · simp at h
    · simp at h
    · have := X.weight_wedge i b a fun h0 => h (by simp [parity, h0])
      simp only [Sum.elim_inr]
      omega
  degree_contract i := by
    rintro (a | a) (b | b) h
    · have := X.weight_contract i a b h
      simp only [Sum.elim_inl]
      omega
    · simp at h
    · simp at h
    · have := X.weight_contract i b a fun h0 => h (by simp [parity, h0])
      simp only [Sum.elim_inr]
      omega
  degree_pairing := by
    rintro (a | a) (b | b) h
    · simp at h
    · obtain rfl : a = b := by simpa [Matrix.one_apply] using h
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · obtain rfl : a = b := by simpa [Matrix.one_apply] using h
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · simp at h
  transpose_pairing := by
    simp [fromBlocks_transpose, fromBlocks_neg]
  transpose_mul_pairing := by
    simp [fromBlocks_transpose, fromBlocks_multiply]
  weight_pairing := by
    rintro (a | a) (b | b) h
    · simp at h
    · obtain rfl : a = b := by simpa [Matrix.one_apply] using h
      exact Nat.add_sub_cancel' (X.weight_le a)
    · obtain rfl : a = b := by simpa [Matrix.one_apply] using h
      exact Nat.sub_add_cancel (X.weight_le a)
    · simp at h
  wedge_pairing i := by
    have hS : X.parityᵀ = X.parity := diagonal_transpose _
    have h1 : X.parity * ((X.wedge i)ᵀ * X.parity) = -(X.wedge i)ᵀ := by
      rw [← mul_assoc, X.transpose_wedge_mul_parity, neg_mul, mul_assoc, parity_mul_self, mul_one]
    rw [X.diagonal_degree_cotangent, fromBlocks_transpose]
    simp [fromBlocks_multiply, transpose_mul, hS, h1]
  contract_pairing i := by
    have hS : X.parityᵀ = X.parity := diagonal_transpose _
    have h1 : X.parity * ((X.contract i)ᵀ * X.parity) = -(X.contract i)ᵀ := by
      rw [← mul_assoc, X.transpose_contract_mul_parity, neg_mul, mul_assoc, parity_mul_self,
        mul_one]
    rw [X.diagonal_degree_cotangent, fromBlocks_transpose]
    simp [fromBlocks_multiply, fromBlocks_neg, transpose_mul, hS, h1]

end FormOperators

/-- The same space of forms with another index set of the basis. -/
def PairedForms.reindex {n : ℕ} {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (X : PairedForms n κ) (e : κ' ≃ κ) : PairedForms n κ' where
  weight := X.weight ∘ e
  wedge i := (X.wedge i).submatrix e e
  contract i := (X.contract i).submatrix e e
  weight_le a := X.weight_le _
  weight_wedge i a b := X.weight_wedge i _ _
  weight_contract i a b := X.weight_contract i _ _
  wedge_anticomm i j := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    exact congrArg (submatrix · e e) (X.wedge_anticomm i j)
  contract_anticomm i j := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    exact congrArg (submatrix · e e) (X.contract_anticomm i j)
  wedge_contract i j := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    refine (congrArg (submatrix · e e) (X.wedge_contract i j)).trans ?_
    split_ifs <;> simp
  sum_wedge_contract := by
    simp only [submatrix_mul_equiv]
    refine Eq.trans ?_ ((congrArg (submatrix · e e) X.sum_wedge_contract).trans
      (submatrix_diagonal_equiv _ e))
    ext a b
    simp [Matrix.sum_apply]
  degree := X.degree ∘ e
  pairing := X.pairing.submatrix e e
  degree_wedge i a b := X.degree_wedge i _ _
  degree_contract i a b := X.degree_contract i _ _
  degree_pairing a b := X.degree_pairing _ _
  transpose_pairing := congrArg (submatrix · e e) X.transpose_pairing
  transpose_mul_pairing := by
    rw [transpose_submatrix, submatrix_mul_equiv, X.transpose_mul_pairing, submatrix_one_equiv]
  weight_pairing a b := X.weight_pairing _ _
  wedge_pairing i := by
    rw [transpose_submatrix, submatrix_mul_equiv, X.wedge_pairing, ← submatrix_mul_equiv _ _ _ e,
      ← submatrix_mul_equiv _ _ _ e, submatrix_diagonal_equiv]
    rfl
  contract_pairing i := by
    have h : (diagonal (fun a => (-1 : ℝ) ^ X.degree a) * X.pairing * X.contract i).submatrix e e =
        diagonal (fun a => (-1) ^ X.degree (e a)) * X.pairing.submatrix e e *
          (X.contract i).submatrix e e := by
      rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e, submatrix_diagonal_equiv]
      rfl
    rw [transpose_submatrix, submatrix_mul_equiv, X.contract_pairing]
    exact congrArg Neg.neg h

end BVTheory

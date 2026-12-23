import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic

/-!
# Weighted coordinates and characters

Coordinates of a differential frame are given integral weights. The coordinates of positive weight
parametrise the locus where the others vanish, and those of weight one carry a character. The
twisted de Rham complex of the restriction of a module to this locus is the Koszul complex of the
operators `∂ᵢ - cᵢ`, for positive weights, and `xᵢ`, for the others.

## Main definitions

* `DifferentialFrame.WeightedCoordinates`: the coordinates, their weights and the character.
* `WeightedCoordinates.operator`, `WeightedCoordinates.partner`: the operators and their partners,
  which satisfy the relations of the Weyl algebra.
* `WeightedCoordinates.euler`: the Euler operator.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ}

/-- Coordinates of a frame with integral weights and a character of those of weight one. The
functions on the locus where all coordinates of weight at most zero vanish are the polynomials in
the other coordinates. -/
structure WeightedCoordinates (A : Type*) [CommRing A] [Algebra A R] [Algebra A D]
    (Φ : DifferentialFrame R D n) where
  /-- The coordinates. -/
  coord : Fin n → R
  /-- The weights of the coordinates. -/
  weight : Fin n → ℤ
  /-- The values of the character. -/
  value : Fin n → A
  coeff_algebraMap : ∀ a, Φ.coeff (algebraMap A R a) = algebraMap A D a
  der_coord : ∀ i j, Φ.der i (coord j) = if i = j then 1 else 0
  value_eq_zero : ∀ i, weight i ≠ 1 → value i = 0
  exists_sub_mem : ∀ f : R, ∃ g ∈ Algebra.adjoin A (coord '' {i | 0 < weight i}),
    f - g ∈ Ideal.span (coord '' {i | weight i ≤ 0})

namespace WeightedCoordinates

variable {A : Type*} [CommRing A] [Algebra A R] [Algebra A D] {Φ : DifferentialFrame R D n}
  (W : Φ.WeightedCoordinates A)

/-- The Euler operator. -/
def euler : D := ∑ i, W.weight i • (Φ.coeff (W.coord i) * Φ.op i)

/-- The operators of the Koszul complex. -/
def operator (i : Fin n) : D :=
  if 0 < W.weight i then Φ.op i - algebraMap A D (W.value i) else Φ.coeff (W.coord i)

/-- The partners of the operators. -/
def partner (i : Fin n) : D := if 0 < W.weight i then Φ.coeff (W.coord i) else -Φ.op i

/-- The symbols of the operators. -/
def symbol (i : Fin n) : MvPolynomial (Fin n) R :=
  if 0 < W.weight i then X i - C (algebraMap A R (W.value i)) else C (W.coord i)

/-- The symbols of the partners, up to the sign. -/
def partnerSymbol (i : Fin n) : MvPolynomial (Fin n) R :=
  if 0 < W.weight i then C (W.coord i) else X i

theorem op_mul_coord (i j : Fin n) : Φ.op i * Φ.coeff (W.coord j) =
    Φ.coeff (W.coord j) * Φ.op i + if i = j then 1 else 0 := by
  rw [Φ.op_coeff, W.der_coord]
  split_ifs <;> simp

theorem euler_mul_coord (i : Fin n) : W.euler * Φ.coeff (W.coord i) =
    Φ.coeff (W.coord i) * W.euler + W.weight i • Φ.coeff (W.coord i) := by
  have h1 (j : Fin n) : W.weight j • (Φ.coeff (W.coord j) * Φ.op j) * Φ.coeff (W.coord i) =
      Φ.coeff (W.coord i) * (W.weight j • (Φ.coeff (W.coord j) * Φ.op j)) +
        if j = i then W.weight i • Φ.coeff (W.coord i) else 0 := by
    rw [smul_mul_assoc, mul_assoc, W.op_mul_coord, mul_add, ← mul_assoc, ← map_mul, mul_comm,
      map_mul, smul_add, mul_smul_comm, mul_assoc]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero, smul_zero]
  rw [euler, Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun j _ => h1 j,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

theorem euler_mul_op (i : Fin n) :
    W.euler * Φ.op i = Φ.op i * W.euler - W.weight i • Φ.op i := by
  have h1 (j : Fin n) : W.weight j • (Φ.coeff (W.coord j) * Φ.op j) * Φ.op i =
      Φ.op i * (W.weight j • (Φ.coeff (W.coord j) * Φ.op j)) -
        if j = i then W.weight i • Φ.op i else 0 := by
    rw [smul_mul_assoc, mul_assoc, mul_smul_comm, ← mul_assoc (Φ.op i), W.op_mul_coord, add_mul,
      smul_add, mul_assoc, (Φ.op_commute i j).eq]
    by_cases h : j = i
    · rw [if_pos h, if_pos h.symm, h, one_mul, add_sub_cancel_right]
    · rw [if_neg h, if_neg (Ne.symm h), zero_mul, smul_zero, add_zero, sub_zero]
  rw [euler, Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun j _ => h1 j,
    Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

theorem operator_of_pos {i : Fin n} (hi : 0 < W.weight i) :
    W.operator i = Φ.op i - algebraMap A D (W.value i) := if_pos hi

theorem operator_of_nonpos {i : Fin n} (hi : ¬0 < W.weight i) :
    W.operator i = Φ.coeff (W.coord i) := if_neg hi

theorem partner_of_pos {i : Fin n} (hi : 0 < W.weight i) :
    W.partner i = Φ.coeff (W.coord i) := if_pos hi

theorem partner_of_nonpos {i : Fin n} (hi : ¬0 < W.weight i) : W.partner i = -Φ.op i := if_neg hi

/-- The operators commute. -/
theorem commute_operator (i j : Fin n) : Commute (W.operator i) (W.operator j) := by
  have h1 {i j : Fin n} (hi : 0 < W.weight i) (hj : ¬0 < W.weight j) :
      Commute (Φ.op i - algebraMap A D (W.value i)) (Φ.coeff (W.coord j)) := by
    refine Commute.sub_left ?_ (Algebra.commutes _ _)
    rw [Commute, SemiconjBy, W.op_mul_coord, if_neg (by rintro rfl; exact hj hi), add_zero]
  by_cases hi : 0 < W.weight i <;> by_cases hj : 0 < W.weight j
  · rw [W.operator_of_pos hi, W.operator_of_pos hj]
    exact ((Φ.op_commute i j).sub_right (Algebra.commutes _ _).symm).sub_left
      (Algebra.commutes _ _)
  · rw [W.operator_of_pos hi, W.operator_of_nonpos hj]
    exact h1 hi hj
  · rw [W.operator_of_nonpos hi, W.operator_of_pos hj]
    exact (h1 hj hi).symm
  · rw [W.operator_of_nonpos hi, W.operator_of_nonpos hj]
    exact (Commute.all _ _).map Φ.coeff

/-- The relations of the Weyl algebra. -/
theorem operator_mul_partner (i j : Fin n) : W.operator i * W.partner j =
    W.partner j * W.operator i + if i = j then 1 else 0 := by
  by_cases hi : 0 < W.weight i <;> by_cases hj : 0 < W.weight j
  · rw [W.operator_of_pos hi, W.partner_of_pos hj, sub_mul, mul_sub, W.op_mul_coord,
      Algebra.commutes]
    abel
  · rw [W.operator_of_pos hi, W.partner_of_nonpos hj, if_neg (by rintro rfl; exact hj hi), add_zero,
      sub_mul, mul_sub, mul_neg, neg_mul, (Φ.op_commute i j).eq, Algebra.commutes]
  · rw [W.operator_of_nonpos hi, W.partner_of_pos hj, if_neg (by rintro rfl; exact hi hj), add_zero,
      ← map_mul, mul_comm, map_mul]
  · rw [W.operator_of_nonpos hi, W.partner_of_nonpos hj, neg_mul, W.op_mul_coord, mul_neg]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]

end WeightedCoordinates

end DifferentialFrame

end

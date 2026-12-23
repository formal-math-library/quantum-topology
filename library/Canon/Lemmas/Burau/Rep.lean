import Canon.Burau.Alexander
import Canon.Lemmas.Burau.Laurent

/-!
# The Burau representations through the two-parameter Burau matrices

The Burau representation `Burau.burau` is the family `Burau.rep x y` of
`Canon.Lemmas.Burau.Basic` at `x = t`, `y = 1` over the integral Laurent polynomials. The
quotient `Burau.alexanderQuotient β` of the determinant of `ρ̄(β) - 1`, for the reduced Burau
matrix `ρ̄(β)` of a braid `β` on `m` strands, by `1 + t + ⋯ + t ^ (m - 1)` is `(-1) ^ (m - 1)`
times the Alexander determinant `Burau.alex t 1 β`, and the normalised Alexander polynomial
`Burau.alexander β` is `t ^ ((m - 1 - e) / 2)` times the Alexander determinant, where `e` is
the exponent sum of `β`.

## Main statements

* `Burau.burau_eq_rep`: `burau m = rep tUnit 1 m`.
* `Burau.sum_range_T_mul_alexanderQuotient`: the equation that defines the quotient.
* `Burau.alexanderQuotient_eq`: `alexanderQuotient β = (-1) ^ (m - 1) * alex tUnit 1 β`.
* `Burau.alexander_eq`: `alexander β = T k * alex tUnit 1 β`.
* `Burau.eval₂_alexander`: the value of the Alexander polynomial at a unit of a ring.
* `Burau.eval₂_one_alexander_of_isCycleOn`: the value at `t = 1` is `1` when the permutation of
  the braid is one cycle through all strands.
* `Burau.rep_mk`: the Burau matrix of the braid of a word is the product of the matrices of
  the letters.
-/

open LaurentPolynomial

namespace Burau

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] {n m : ℕ}

/-- The Burau matrix of a generator, as an invertible matrix. -/
theorem burau_σ (i : Fin (m - 1)) :
    burau m (Braid.BraidGroup.σ i) = (isUnit_generatorMatrix m i).unit :=
  Braid.BraidGroup.lift_σ _ _ _ i

/-- The Burau matrix of a generator. -/
theorem burau_σ_val (i : Fin (m - 1)) :
    (burau m (Braid.BraidGroup.σ i) : Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) =
      generatorMatrix m i := by
  rw [burau_σ]
  rfl

/-- The Burau representation is the two-parameter family of Burau matrices at the parameters
`t` and `1`. -/
theorem burau_eq_rep (m : ℕ) : burau m = rep tUnit 1 m := by
  apply hom_eq_rep
  intro i
  rw [burau_σ_val, generatorMatrix_eq_blockMat, tUnit_val, Units.val_one]

/-- The reduced Burau matrix of a generator, as an invertible matrix. -/
theorem reducedBurau_σ (i : Fin (m - 1)) :
    reducedBurau m (Braid.BraidGroup.σ i) = (isUnit_reducedGeneratorMatrix m i).unit :=
  Braid.BraidGroup.lift_σ _ _ _ i

/-- The reduced Burau matrix of a generator. -/
theorem reducedBurau_σ_val (i : Fin (m - 1)) :
    (reducedBurau m (Braid.BraidGroup.σ i) :
      Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) =
      reducedGeneratorMatrix m i := by
  rw [reducedBurau_σ]
  rfl

/-- The determinant of `ρ̄(β) - 1`, for the reduced Burau matrix `ρ̄(β)` of a braid `β` on
`m ≥ 1` strands, is the product of `1 + t + ⋯ + t ^ (m - 1)` and `(-1) ^ (m - 1)` times the
Alexander determinant of `β`. -/
theorem sum_range_T_mul_alex (hm : 0 < m) (β : Braid.BraidGroup m) :
    (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) *
        ((-1) ^ (m - 1) * alex tUnit 1 β) =
      Matrix.det ((reducedBurau m β :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact sum_range_T_mul_eq_det_sub_one (reducedBurau (n + 1))
    (fun i => reducedBurau_σ_val (m := n + 1) i) β

/-- The equation that defines the Alexander quotient of a braid `β` on `m ≥ 1` strands: its
product with `1 + t + ⋯ + t ^ (m - 1)` is the determinant of `ρ̄(β) - 1` for the reduced Burau
matrix `ρ̄(β)`. -/
theorem sum_range_T_mul_alexanderQuotient (hm : 0 < m) (β : Braid.BraidGroup m) :
    (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) * alexanderQuotient β =
      Matrix.det ((reducedBurau m β :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1) := by
  rw [alexanderQuotient, dif_neg hm.ne']
  exact (Exists.choose_spec (existsUnique_sum_range_T_mul_eq_det hm.ne' β)).1

/-- The quotient of the determinant of `ρ̄(β) - 1` by `1 + t + ⋯ + t ^ (m - 1)` is
`(-1) ^ (m - 1)` times the Alexander determinant of the Burau matrices with parameters `t`
and `1`. -/
theorem alexanderQuotient_eq (β : Braid.BraidGroup m) :
    alexanderQuotient β = (-1) ^ (m - 1) * alex tUnit 1 β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
    rw [alexanderQuotient, dif_pos rfl, alex, Matrix.det_isEmpty, Nat.zero_sub, pow_zero,
      one_mul]
  · exact mul_left_cancel₀ (sum_range_T_ne_zero hm)
      ((sum_range_T_mul_alexanderQuotient hm β).trans (sum_range_T_mul_alex hm β).symm)

/-- The Alexander polynomial of a braid is a power of `t` times the Alexander determinant of
the Burau matrices with parameters `t` and `1`. -/
theorem alexander_eq (β : Braid.BraidGroup m) :
    alexander β =
      T ((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) / 2) *
        alex tUnit 1 β := by
  rw [alexander]
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h.choose_spec.1
    exact eq_T_mul_alex_of_normalized β (alexanderQuotient_eq β ▸ h1) h2 h3
  · have h2 : ((-1 : LaurentPolynomial ℤ) ^ (m - 1)) * (-1) ^ (m - 1) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [alexanderQuotient_eq]
    linear_combination (T ((((m - 1 : ℕ) : ℤ) -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) / 2) * alex tUnit 1 β) * h2

/-- The value of the Alexander polynomial of a braid at a unit `t` of a commutative ring: a
power of `t` times the Alexander determinant of the Burau matrices with parameters `t` and
`1` over that ring. -/
theorem eval₂_alexander (f : ℤ →+* R) (t : Rˣ) (β : Braid.BraidGroup m) :
    LaurentPolynomial.eval₂ f t (alexander β) =
      ((t ^ ((((m - 1 : ℕ) : ℤ) -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) / 2) : Rˣ) : R) *
        alex t 1 β := by
  have h1 : Units.map ((LaurentPolynomial.eval₂ f t : LaurentPolynomial ℤ →+* R) :
      LaurentPolynomial ℤ →* R) tUnit = t := by
    apply Units.ext
    rw [Units.coe_map]
    change LaurentPolynomial.eval₂ f t (T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  rw [alexander_eq, map_mul, LaurentPolynomial.eval₂_T, alex_map, h1, map_one]

/-- The Alexander polynomial of a braid whose permutation is one cycle through all strands, so
that its closure is a knot, takes the value `1` at `t = 1`. -/
theorem eval₂_one_alexander_of_isCycleOn (β : Braid.BraidGroup m)
    (h : (Braid.BraidGroup.toPerm m β).IsCycleOn Set.univ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (alexander β) = 1 := by
  have h1 := eval₂_alexander (RingHom.id ℤ) 1 β
  rw [alex_one_one_of_isCycleOn β h, one_zpow, Units.val_one, mul_one] at h1
  exact h1

/-- The Burau matrix of the braid of a word given by its list of letters is the product, in
the order of the word, of the matrices of the letters: the matrix of a generator for a letter
with flag `true`, its inverse for a letter with flag `false`. -/
theorem rep_mk (x y : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    rep x y n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      (w.map fun p => cond p.2 (gen x y p.1) (gen x y p.1)⁻¹).prod := by
  rw [rep, Braid.BraidGroup.lift_mk, FreeGroup.lift_mk]

end Burau

import Canon.Lemmas.Burau.Mirror
import Canon.Lemmas.Burau.Reduced
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Burau matrices over the integral Laurent polynomials

The variable `t` of the ring of integral Laurent polynomials as a unit, and a criterion that
identifies a homomorphism from the braid group to invertible matrices with the two-parameter
family `Burau.rep x y` of `Canon.Lemmas.Burau.Basic`. For the Alexander determinant
`Burau.alex t 1 β` of a braid `β` on `m` strands over this ring: the determinant of `ρ̄ β - 1`,
for the reduced Burau matrix `ρ̄ β`, is `(-1) ^ (m - 1) (1 + t + ⋯ + t ^ (m - 1))` times it; the
substitution of `t⁻¹` for `t` multiplies it by `(-t) ^ (m - 1 - e)`, where `e` is the exponent
sum; its value at `t = 1` is `1` or `0`; and the only Laurent polynomial that differs from it
by a factor `± t ^ k`, is symmetric and takes the value `1` at `t = 1` is its product with
`t ^ ((m - 1 - e) / 2)`.

## Main statements

* `Burau.hom_eq_rep`: a homomorphism with the Burau blocks on the generators is `rep x y`.
* `Burau.sum_range_T_mul_eq_det_sub_one`: the determinant of `ρ̄ β - 1`.
* `Burau.invert_alex`: the Alexander determinant under the substitution of `t⁻¹` for `t`.
* `Burau.eval₂_one_alex`: the value of the Alexander determinant at `t = 1`.
* `Burau.eq_T_mul_alex_of_normalized`: the normalised multiple of the Alexander determinant.
-/

open LaurentPolynomial

namespace Burau

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The variable `t` as a unit of the ring of integral Laurent polynomials. -/
noncomputable def tUnit : (LaurentPolynomial ℤ)ˣ := (isUnit_T (R := ℤ) 1).unit

/-- The unit `tUnit` is the variable `t`. -/
theorem tUnit_val : (tUnit : LaurentPolynomial ℤ) = T 1 := rfl

/-- The inverse of the unit `tUnit` is `t⁻¹`. -/
theorem tUnit_inv_val : ((tUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-1) := by
  rw [Units.inv_eq_of_mul_eq_one_right (u := tUnit) (a := T (-1))]
  rw [tUnit_val, ← T_add]
  simp

/-- The integral powers of the unit `tUnit` are the monomials `t ^ j`. -/
theorem tUnit_zpow_val (j : ℤ) :
    ((tUnit ^ j : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, tUnit_val, ← LaurentPolynomial.T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, tUnit_inv_val, ← LaurentPolynomial.T_add]
    rfl

/-- A homomorphism from the braid group to the invertible matrices that sends every generator
to the Burau block matrix with parameters `x`, `y` is the family `rep x y`. -/
theorem hom_eq_rep (ρ : Braid.BraidGroup n →* (Matrix (Fin n) (Fin n) R)ˣ) (x y : Rˣ)
    (h : ∀ i : Fin (n - 1), ((ρ (Braid.BraidGroup.σ i) : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) = blockMat (block (x : R) (y : R)) i) :
    ρ = rep x y n := by
  apply Braid.BraidGroup.hom_ext
  intro i
  apply Units.ext
  rw [h, rep_σ, gen_val]

/-- The value of an integral Laurent polynomial at `t = 2`, as a ring homomorphism to the
rational numbers. It separates the Laurent polynomials that occur in the tests of
`Canon.Burau.Basic` and of `Canon.Burau.Alexander`. -/
noncomputable def evalTwo : LaurentPolynomial ℤ →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)

/-- The value of `t ^ k` at `t = 2`. -/
theorem evalTwo_T (k : ℤ) : evalTwo (T k) = (2 : ℚ) ^ k := by
  rw [evalTwo, LaurentPolynomial.eval₂_T]
  simp

/-! ### The determinant of the reduced Burau matrix minus the identity -/

/-- The sum `1 + t + ⋯ + t ^ (m - 1)` of integral Laurent polynomials is not zero for
`m ≥ 1`. -/
theorem sum_range_T_ne_zero {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) ≠ 0 := by
  intro h
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  rw [map_sum, map_zero] at h1
  simp only [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at h1
  omega

/-- The formula of Birman and Brendle for the Alexander polynomial of a closed braid: for a
homomorphism `ρ` from the braid group on `n + 1` strands to invertible matrices of size `n`
over the integral Laurent polynomials that sends every generator to its reduced Burau
matrix, the determinant of `ρ β - 1` is the product of `1 + t + ⋯ + t ^ n` and `(-1) ^ n`
times the Alexander determinant of `β`. -/
theorem sum_range_T_mul_eq_det_sub_one
    (ρ : Braid.BraidGroup (n + 1) →* (Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ))ˣ)
    (hρ : ∀ i : Fin n, (ρ (Braid.BraidGroup.σ (n := n + 1) i)).val = reducedMat (T 1) i)
    (β : Braid.BraidGroup (n + 1)) :
    (∑ j ∈ Finset.range (n + 1), (T (j : ℤ) : LaurentPolynomial ℤ)) *
        ((-1) ^ n * alex tUnit 1 β) = ((ρ β).val - 1).det := by
  have h1 := det_one_sub_reduced tUnit ρ hρ β
  have h2 : (ρ β).val - 1 = -(1 - (ρ β).val) := by rw [neg_sub]
  have h3 : ∑ k : Fin (n + 1), ((tUnit : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ k.val =
      ∑ j ∈ Finset.range (n + 1), (T (j : ℤ) : LaurentPolynomial ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((tUnit : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) ^ j) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tUnit_val, T_pow, mul_one]
  rw [h2, Matrix.det_neg, Fintype.card_fin, h1, h3]
  ring

/-! ### The normalised multiple of the Alexander determinant -/

/-- The evaluation of integral Laurent polynomials at `t = 1` sends the unit `tUnit` to
`1`. -/
theorem map_eval₂_one_tUnit :
    Units.map ((LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ) :
      LaurentPolynomial ℤ →* ℤ) tUnit = 1 := by
  apply Units.ext
  rw [Units.coe_map]
  change LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (T 1) = _
  rw [LaurentPolynomial.eval₂_T, zpow_one]

/-- The value at `t = 1` of the Alexander determinant with parameters `t` and `1` is the
Alexander determinant with parameters `1` and `1` over the integers. -/
theorem eval₂_one_alex {m : ℕ} (β : Braid.BraidGroup m) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (alex tUnit 1 β) = alex (1 : ℤˣ) 1 β := by
  rw [alex_map, map_eval₂_one_tUnit, map_one]

/-- The value at `t = 1` of the Alexander determinant with parameters `t` and `1` is `1` for
a braid whose permutation is one cycle through all strands and `0` for any other braid. -/
theorem eval₂_one_alex_eq_one_or_zero {m : ℕ} (β : Braid.BraidGroup m) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (alex tUnit 1 β) = 1 ∨
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (alex tUnit 1 β) = 0 := by
  rw [eval₂_one_alex]
  by_cases h : (Braid.BraidGroup.toPerm m β).IsCycleOn Set.univ
  · exact Or.inl (alex_one_one_of_isCycleOn β h)
  · exact Or.inr (alex_one_one_of_not_isCycleOn β h)

/-- The Alexander determinant with parameters `t` and `1` of a braid on `m` strands with
exponent sum `e` under the substitution of `t⁻¹` for `t`: it is multiplied by
`(-t) ^ (m - 1 - e)`. -/
theorem invert_alex {m : ℕ} (β : Braid.BraidGroup m) :
    LaurentPolynomial.invert (alex tUnit 1 β) =
      (((-tUnit) ^ (((m - 1 : ℕ) : ℤ) -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) : (LaurentPolynomial ℤ)ˣ) :
          LaurentPolynomial ℤ) * alex tUnit 1 β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Subsingleton (Braid.BraidGroup 0) :=
      Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
    rw [Subsingleton.elim β 1, alex, Matrix.det_isEmpty]
    simp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : LaurentPolynomial.invert (alex tUnit 1 β) = alex tUnit⁻¹ 1 β := by
    have h := alex_map ((LaurentPolynomial.invert : LaurentPolynomial ℤ ≃ₐ[ℤ] _) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) tUnit 1 β
    have hinv : Units.map (((LaurentPolynomial.invert : LaurentPolynomial ℤ ≃ₐ[ℤ] _) :
        LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) : LaurentPolynomial ℤ →* _) tUnit =
        tUnit⁻¹ := by
      apply Units.ext
      rw [Units.coe_map, tUnit_inv_val]
      exact LaurentPolynomial.invert_T 1
    rw [hinv, map_one] at h
    exact h
  have h2 := alex_eq_zpow_mul_alex_inv_inv tUnit⁻¹ 1 β
  rw [mul_one, inv_one, inv_inv] at h2
  have h3 : ((-tUnit⁻¹) ^ (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β) -
      (n : ℤ)) : (LaurentPolynomial ℤ)ˣ) =
      (-tUnit) ^ (((n + 1 - 1 : ℕ) : ℤ) -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β)) := by
    rw [← inv_neg, inv_zpow, ← zpow_neg, neg_sub, Nat.add_sub_cancel]
  rw [h1, h2, h3]

/-- A Laurent polynomial that differs from the Alexander determinant with parameters `t`, `1`
of a braid on `m` strands by a factor `± t ^ k`, is fixed by the substitution of `t⁻¹` for
`t` and takes the value `1` at `t = 1` is the product of the Alexander determinant and
`t ^ ((m - 1 - e) / 2)`, where `e` is the exponent sum of the braid. -/
theorem eq_T_mul_alex_of_normalized {m : ℕ} (β : Braid.BraidGroup m)
    {Δ : LaurentPolynomial ℤ} (h : Associated Δ ((-1) ^ (m - 1) * alex tUnit 1 β))
    (hinv : LaurentPolynomial.invert Δ = Δ)
    (h1 : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1) :
    Δ = T ((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) / 2) *
      alex tUnit 1 β := by
  have hS := invert_alex β
  have hA01 := eval₂_one_alex_eq_one_or_zero β
  generalize ((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β) = z
    at hS ⊢
  generalize alex tUnit 1 β = A at h hS hA01 ⊢
  obtain ⟨c, i, hc, rfl⟩ : ∃ (c : LaurentPolynomial ℤ) (i : ℤ),
      (c = 1 ∨ c = -1) ∧ Δ = c * T i * A := by
    obtain ⟨w, hw⟩ := h
    have hΔ : Δ = (-1) ^ (m - 1) * A *
        ((w⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
      rw [← hw, Units.mul_inv_cancel_right]
    obtain ⟨i, hi⟩ := LaurentPolynomial.int_isUnit_iff.mp (w⁻¹).isUnit
    rcases neg_one_pow_eq_or (LaurentPolynomial ℤ) (m - 1) with hs | hs <;>
      rcases hi with hi | hi
    · exact ⟨1, i, Or.inl rfl, by rw [hΔ, hs, hi]; ring⟩
    · exact ⟨-1, i, Or.inr rfl, by rw [hΔ, hs, hi]; ring⟩
    · exact ⟨-1, i, Or.inr rfl, by rw [hΔ, hs, hi]; ring⟩
    · exact ⟨1, i, Or.inl rfl, by rw [hΔ, hs, hi]; ring⟩
  have hT : ∀ j : ℤ, LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (T j) = 1 := by
    intro j
    rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
  rw [map_mul, map_mul, hT, mul_one] at h1
  have hA1 : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 A = 1 := by
    rcases hA01 with h0 | h0
    · exact h0
    · rw [h0, mul_zero] at h1
      exact absurd h1 zero_ne_one
  rw [hA1, mul_one] at h1
  obtain rfl : c = 1 := by
    rcases hc with rfl | rfl
    · rfl
    · rw [map_neg, map_one] at h1
      norm_num at h1
  have hA : A ≠ 0 := by
    rintro rfl
    rw [map_zero] at hA1
    exact zero_ne_one hA1
  have hev : Even z := by
    have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) hS
    rw [LaurentPolynomial.eval₂_invert, inv_one, map_mul, hA1, mul_one] at h2
    rcases Int.even_or_odd z with he | ho
    · exact he
    · exfalso
      rw [ho.neg_zpow, Units.val_neg, map_neg, tUnit_zpow_val, hT] at h2
      norm_num at h2
  rw [hev.neg_zpow, tUnit_zpow_val] at hS
  rw [one_mul, map_mul, LaurentPolynomial.invert_T, hS, ← mul_assoc, ← T_add] at hinv
  have h3 := LaurentPolynomial.T_injective (mul_right_cancel₀ hA hinv)
  have h4 : z / 2 = i := by omega
  rw [h4, one_mul]

end Burau

/-
The real idempotents of a cyclic group of roots of unity in its group algebra.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.Complex.Circle

/-!
# Real idempotents of a finite cyclic group

For a finite group `G` embedded in the circle by `χ`, the real part of the power `χ ^ j` gives an
even idempotent of the real group algebra, and these idempotents, without repetition, split `1`.
An even element of the algebra acts on each of them by a scalar, its Fourier value.

## Main definitions

* `MonoidAlgebra.eigenIdempotent χ j`: the idempotent of the characters `χ ^ j` and `χ ^ (-j)`.
* `MonoidAlgebra.eigenMultiplicity χ j`: the number of these characters.
* `MonoidAlgebra.fourierValue χ w j`: the value of an even weight on the idempotent.

## Main results

* `MonoidAlgebra.mul_eigenIdempotent`, `MonoidAlgebra.eigenIdempotent_mul_of_ne`.
* `MonoidAlgebra.sum_image_eigenIdempotent`: the idempotents split `1`.
-/

open Finset ComplexConjugate

noncomputable section

namespace MonoidAlgebra

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle)

/-- The number of the characters `χ ^ j` and `χ ^ (-j)`: one if they agree. -/
def eigenMultiplicity (j : ℕ) : ℕ :=
  open scoped Classical in if ∀ g, (χ g : ℂ) ^ (2 * j) = 1 then 1 else 2

/-- The multiplicity is positive. -/
theorem eigenMultiplicity_pos (j : ℕ) : 0 < eigenMultiplicity χ j := by
  unfold eigenMultiplicity
  split_ifs <;> norm_num

/-- The trivial character stands alone. -/
theorem eigenMultiplicity_zero : eigenMultiplicity χ 0 = 1 :=
  if_pos fun g => by rw [mul_zero, pow_zero]

/-- The idempotent of the characters `χ ^ j` and `χ ^ (-j)`. -/
def eigenIdempotent (j : ℕ) : ℝ[G] :=
  ∑ g, single g ((eigenMultiplicity χ j : ℝ) * (((χ g : ℂ) ^ j).re / Fintype.card G))

/-- The value of a weight at the character `χ ^ j`. -/
def fourierValue (w : ℝ[G]) (j : ℕ) : ℝ := ∑ g, w.coeff g * ((χ g : ℂ) ^ j).re

/-- The coefficients of the idempotent. -/
theorem coeff_eigenIdempotent (j : ℕ) (g : G) :
    (eigenIdempotent χ j).coeff g =
      (eigenMultiplicity χ j : ℝ) * (((χ g : ℂ) ^ j).re / Fintype.card G) := by
  classical
  simp [eigenIdempotent, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [Fintype G] in
/-- The powers of the inverse are the conjugates. -/
theorem pow_inv_eq_conj (g : G) (j : ℕ) : (χ g⁻¹ : ℂ) ^ j = conj ((χ g : ℂ) ^ j) := by
  rw [map_inv, Circle.coe_inv_eq_conj, map_pow]

/-- The idempotent is even. -/
theorem mapDomain_inv_eigenIdempotent (j : ℕ) :
    (eigenIdempotent χ j).mapDomain (·⁻¹) = eigenIdempotent χ j := by
  ext g
  show Finsupp.mapDomain (·⁻¹) (eigenIdempotent χ j).coeff g = _
  conv_lhs => rw [← inv_inv g]
  rw [Finsupp.mapDomain_apply inv_injective, coeff_eigenIdempotent, coeff_eigenIdempotent,
    pow_inv_eq_conj, Complex.conj_re]

/-- The imaginary parts cancel against an even weight. -/
theorem sum_coeff_mul_im {w : ℝ[G]} (hw : w.mapDomain (·⁻¹) = w) (j : ℕ) :
    ∑ g, w.coeff g * ((χ g : ℂ) ^ j).im = 0 := by
  have he : ∀ g, w.coeff g⁻¹ = w.coeff g := fun g => by
    conv_lhs => rw [← hw]
    exact Finsupp.mapDomain_apply inv_injective w.coeff g
  have h : ∑ g, w.coeff g * ((χ g : ℂ) ^ j).im = ∑ g, -(w.coeff g * ((χ g : ℂ) ^ j).im) := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    rw [Equiv.inv_apply, he, pow_inv_eq_conj, Complex.conj_im]
    ring
  rw [sum_neg_distrib] at h
  linarith

/-- The coefficients of a product. -/
theorem coeff_mul_eq_sum (x y : ℝ[G]) (h : G) :
    (x * y).coeff h = ∑ g, x.coeff g * y.coeff (g⁻¹ * h) := by
  classical
  rw [coeff_mul, Finsupp.sum_fintype _ _ (by simp)]
  refine sum_congr rfl fun g _ => ?_
  rw [Finsupp.sum_fintype _ _ (by simp), Finset.sum_eq_single (g⁻¹ * h)]
  · simp
  · intro b _ hb
    rw [if_neg fun e => hb (by rw [← e, inv_mul_cancel_left])]
  · simp

/-- An even weight acts on an idempotent by its Fourier value. -/
theorem mul_eigenIdempotent {w : ℝ[G]} (hw : w.mapDomain (·⁻¹) = w) (j : ℕ) :
    w * eigenIdempotent χ j = fourierValue χ w j • eigenIdempotent χ j := by
  ext h
  rw [coeff_mul_eq_sum, coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [coeff_eigenIdempotent, map_mul, Circle.coe_mul, mul_pow, pow_inv_eq_conj,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, fourierValue, Finset.sum_mul]
  set a : ℝ := (eigenMultiplicity χ j : ℝ) / Fintype.card G
  have hi := sum_coeff_mul_im χ hw j
  calc _ = ∑ g, (w.coeff g * ((χ g : ℂ) ^ j).re * (a * ((χ h : ℂ) ^ j).re) +
        w.coeff g * ((χ g : ℂ) ^ j).im * (a * ((χ h : ℂ) ^ j).im)) :=
        sum_congr rfl fun g _ => by simp only [a]; ring
    _ = _ := by
        rw [sum_add_distrib, ← Finset.sum_mul univ _ (a * ((χ h : ℂ) ^ j).im), hi, zero_mul,
          add_zero]
        exact sum_congr rfl fun g _ => by simp only [a]; ring

/-- A nontrivial character sums to zero. -/
theorem sum_pow_eq_zero {k : ℕ} (h : ¬∀ g, (χ g : ℂ) ^ k = 1) : ∑ g, (χ g : ℂ) ^ k = 0 := by
  obtain ⟨a, ha⟩ := not_forall.1 h
  have he : (χ a : ℂ) ^ k * ∑ g, (χ g : ℂ) ^ k = ∑ g, (χ g : ℂ) ^ k := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => by
      rw [Equiv.coe_mulLeft, map_mul, Circle.coe_mul, mul_pow]
  refine (mul_eq_zero.1 (?_ : ((χ a : ℂ) ^ k - 1) * _ = 0)).resolve_left (sub_ne_zero.2 ha)
  rw [sub_mul, one_mul, he, sub_self]

/-- The mean square of the real part of a character is the inverse of its multiplicity. -/
theorem sum_re_sq (j : ℕ) :
    ∑ g, ((χ g : ℂ) ^ j).re * ((χ g : ℂ) ^ j).re =
      (Fintype.card G : ℝ) / eigenMultiplicity χ j := by
  have hsq : ∀ g, ((χ g : ℂ) ^ j).re * ((χ g : ℂ) ^ j).re =
      (1 + ((χ g : ℂ) ^ (2 * j)).re) / 2 := fun g => by
    have hn : Complex.normSq ((χ g : ℂ) ^ j) = 1 := by
      rw [map_pow, Circle.normSq_coe, one_pow]
    rw [Complex.normSq_apply] at hn
    rw [two_mul, pow_add, Complex.mul_re]
    linarith
  simp only [hsq, ← Finset.sum_div, sum_add_distrib, sum_const, card_univ, nsmul_one, ← Complex.re_sum]
  unfold eigenMultiplicity
  split_ifs with h
  · simp [Finset.sum_congr rfl fun g _ => h g]
  · simp [sum_pow_eq_zero χ h]

/-- The elements are idempotent. -/
theorem eigenIdempotent_mul_self (j : ℕ) :
    eigenIdempotent χ j * eigenIdempotent χ j = eigenIdempotent χ j := by
  rw [mul_eigenIdempotent χ (mapDomain_inv_eigenIdempotent χ j)]
  suffices h : fourierValue χ (eigenIdempotent χ j) j = 1 by rw [h, one_smul]
  have hm : (eigenMultiplicity χ j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (eigenMultiplicity_pos χ j).ne'
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc fourierValue χ (eigenIdempotent χ j) j =
      (eigenMultiplicity χ j : ℝ) / Fintype.card G *
        ∑ g, ((χ g : ℂ) ^ j).re * ((χ g : ℂ) ^ j).re := by
        rw [Finset.mul_sum, fourierValue]
        exact sum_congr rfl fun g _ => by rw [coeff_eigenIdempotent]; ring
    _ = 1 := by rw [sum_re_sq]; field_simp

/-- The idempotents are not zero. -/
theorem eigenIdempotent_ne_zero (j : ℕ) : eigenIdempotent χ j ≠ 0 := fun h => by
  have h1 := coeff_eigenIdempotent χ j 1
  simp only [h, map_one, Circle.coe_one, one_pow, Complex.one_re, coeff_zero, Finsupp.zero_apply] at h1
  have hm : (eigenMultiplicity χ j : ℝ) * (1 / Fintype.card G) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (eigenMultiplicity_pos χ j).ne')
      (one_div_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  exact hm h1.symm

/-- Different idempotents multiply to zero. -/
theorem eigenIdempotent_mul_of_ne {i j : ℕ} (h : eigenIdempotent χ i ≠ eigenIdempotent χ j) :
    eigenIdempotent χ i * eigenIdempotent χ j = 0 := by
  set P := eigenIdempotent χ i
  set Q := eigenIdempotent χ j
  set b := fourierValue χ P j
  set a := fourierValue χ Q i
  have hb : P * Q = b • Q := mul_eigenIdempotent χ (mapDomain_inv_eigenIdempotent χ i) j
  have ha : P * Q = a • P := by
    rw [mul_comm]
    exact mul_eigenIdempotent χ (mapDomain_inv_eigenIdempotent χ j) i
  by_contra hne
  have hb1 : b = 1 := by
    refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : (b - 1) • (P * Q) = 0)).resolve_right hne)
    rw [sub_smul, one_smul, ← mul_smul_comm, ← hb, ← mul_assoc, eigenIdempotent_mul_self, sub_self]
  have ha1 : a = 1 := by
    refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : (a - 1) • (P * Q) = 0)).resolve_right hne)
    rw [sub_smul, one_smul, ← smul_mul_assoc, ← ha, mul_assoc, eigenIdempotent_mul_self, sub_self]
  refine h ?_
  rw [← one_smul ℝ P, ← ha1, ← ha, hb, hb1, one_smul]

/-- The weighted idempotents of all powers sum to `1`. -/
theorem sum_range_eigenIdempotent (hχ : Function.Injective χ) :
    ∑ j ∈ range (Fintype.card G), ((eigenMultiplicity χ j : ℝ)⁻¹) • eigenIdempotent χ j = 1 := by
  classical
  ext g
  rw [coeff_sum, Finsupp.finsetSum_apply, one_def, coeff_single, Finsupp.single_apply]
  have hm : ∀ j, (eigenMultiplicity χ j : ℝ) ≠ 0 := fun j =>
    Nat.cast_ne_zero.2 (eigenMultiplicity_pos χ j).ne'
  simp only [coeff_smul, Finsupp.smul_apply, coeff_eigenIdempotent, smul_eq_mul,
    inv_mul_cancel_left₀ (hm _), ← Finset.sum_div, ← Complex.re_sum]
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_cases hg : 1 = g
  · subst hg
    simp [hn]
  · have h1 : (χ g : ℂ) ≠ 1 := fun h => hg (hχ (Subtype.ext (by rw [map_one, h]; rfl)))
    rw [if_neg hg, geom_sum_eq h1, ← Circle.coe_pow, ← map_pow, pow_card_eq_one, map_one,
      Circle.coe_one, sub_self, zero_div, Complex.zero_re, zero_div]

/-- The different idempotents sum to `1`. -/
theorem sum_image_eigenIdempotent (hχ : Function.Injective χ) :
    ∑ P ∈ ((Set.finite_Iio (Fintype.card G)).image (eigenIdempotent χ)).toFinset, P = 1 := by
  classical
  set S := ((Set.finite_Iio (Fintype.card G)).image (eigenIdempotent χ)).toFinset
  have key : ∀ j ∈ range (Fintype.card G),
      (∑ P ∈ S, P) * eigenIdempotent χ j = eigenIdempotent χ j := fun j hj => by
    rw [sum_mul, sum_eq_single (eigenIdempotent χ j)]
    · exact eigenIdempotent_mul_self χ j
    · intro P hP hne
      obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hP
      exact eigenIdempotent_mul_of_ne χ hne
    · exact fun h => absurd ((Set.Finite.mem_toFinset _).2 (Set.mem_image_of_mem (eigenIdempotent χ) (Set.mem_Iio.2 (Finset.mem_range.1 hj)))) h
  calc ∑ P ∈ S, P = (∑ P ∈ S, P) * 1 := (mul_one _).symm
    _ = _ := by
        rw [← sum_range_eigenIdempotent χ hχ, mul_sum]
        exact sum_congr rfl fun j hj => by rw [mul_smul_comm, key j hj]

end MonoidAlgebra

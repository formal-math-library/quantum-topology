import Canon.Lemmas.CyclicExpansion.CoeffInf
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The ring `ℝ[A]/(φ_{2p}(A))`

Facts about `AdjoinRoot (cyclotomic (2 * p) ℝ)`, the real form of the cyclotomic field of
`2p`-th roots of unity, and its generator `A = AdjoinRoot.root _`: `A ^ p = -1`, powers of `A`
as a unit, representations by polynomials of degree at most `p`, an evaluation at a complex
root of unity, and the coefficient functionals when `p` is a power of two.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- In `ℚ[A]/(φ_{2p}(A))`, `p ≠ 0`, the generator is a primitive `2p`-th root of unity. -/
theorem isPrimitiveRoot_root_rat (p : ℕ) (hp : p ≠ 0) :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) (2 * p) := by
  have hirr : Irreducible (cyclotomic (2 * p) ℚ) := cyclotomic.irreducible_rat (by omega)
  have : Fact (Irreducible (cyclotomic (2 * p) ℚ)) := ⟨hirr⟩
  have hroot : (cyclotomic (2 * p) (AdjoinRoot (cyclotomic (2 * p) ℚ))).IsRoot
      (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) := by
    have := AdjoinRoot.isRoot_root (cyclotomic (2 * p) ℚ)
    rwa [map_cyclotomic] at this
  have : NeZero ((2 * p : ℕ) : AdjoinRoot (cyclotomic (2 * p) ℚ)) := by
    refine ⟨?_⟩
    have : (2 * p : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  exact isRoot_cyclotomic_iff.mp hroot

/-- In `ℚ[A]/(φ_{2p}(A))`, `p ≠ 0`, the generator satisfies `A ^ p = -1`. -/
theorem root_pow_eq_neg_one_rat (p : ℕ) (hp : p ≠ 0) :
    AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ p = -1 := by
  have hirr : Irreducible (cyclotomic (2 * p) ℚ) := cyclotomic.irreducible_rat (by omega)
  have : Fact (Irreducible (cyclotomic (2 * p) ℚ)) := ⟨hirr⟩
  have h2 := (isPrimitiveRoot_root_rat p hp).pow_of_dvd hp (Dvd.intro_left 2 rfl)
  rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp)] at h2
  exact h2.eq_neg_one_of_two_right

/-- In `ℚ[A]/(φ_{2p}(A))` the inverse of the square of a unit `A` with underlying element the
generator is `A ^ (2p - 2)`. -/
theorem coe_inv_sq_of_coe_eq_root (p : ℕ) (hp : p ≠ 0) (A : (AdjoinRoot (cyclotomic (2 * p) ℚ))ˣ)
    (hA : (A : AdjoinRoot (cyclotomic (2 * p) ℚ)) = AdjoinRoot.root _) :
    (((A ^ 2)⁻¹ : (AdjoinRoot (cyclotomic (2 * p) ℚ))ˣ) : AdjoinRoot (cyclotomic (2 * p) ℚ)) =
      AdjoinRoot.root _ ^ (2 * p - 2) := by
  have h1 : (A ^ 2)⁻¹ = A ^ (2 * p - 2) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hA, Units.val_one,
      show 2 + (2 * p - 2) = p * 2 by omega, pow_mul, root_pow_eq_neg_one_rat p hp]
    norm_num
  rw [h1, Units.val_pow_eq_pow_val, hA]

/-- In `ℝ[A]/(φ_{2p}(A))`, `p ≠ 0`, the generator satisfies `A ^ p = -1`. -/
theorem root_pow_eq_neg_one (p : ℕ) (hp : p ≠ 0) :
    AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ p = -1 := by
  have h := congrArg (AdjoinRoot.map (algebraMap ℚ ℝ) (cyclotomic (2 * p) ℚ)
    (cyclotomic (2 * p) ℝ) (map_cyclotomic _ _).symm.dvd) (root_pow_eq_neg_one_rat p hp)
  simpa [AdjoinRoot.map] using h

/-- `ℝ[A]/(φ_0(A))` is the zero ring, as `φ_0 = 1`. -/
theorem subsingleton_adjoinRoot_cyclotomic_zero :
    Subsingleton (AdjoinRoot (cyclotomic (2 * 0) ℝ)) := by
  rw [Nat.mul_zero, cyclotomic_zero]
  refine subsingleton_of_zero_eq_one ?_
  have h := AdjoinRoot.mk_self (f := (1 : ℝ[X]))
  rw [map_one] at h
  exact h.symm

/-- In `ℝ[A]/(φ_{2p}(A))` the generator `A` has the inverse `-A ^ (p - 1)` (for `p = 0` the
ring is zero). -/
theorem root_mul_neg_root_pow (p : ℕ) :
    AdjoinRoot.root (cyclotomic (2 * p) ℝ) * -AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (p - 1)
      = 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := subsingleton_adjoinRoot_cyclotomic_zero
    exact Subsingleton.elim _ _
  · rw [mul_neg, ← pow_succ', Nat.sub_add_cancel hp, root_pow_eq_neg_one p (by omega), neg_neg]

/-- Every element of `ℝ[A]/(φ_{2p}(A))`, `p ≠ 0`, is `∑_{n ≤ p} c_n A ^ n` for some real
coefficients (those of index `p` may be taken zero). -/
theorem exists_repr (p : ℕ) (hp : p ≠ 0) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    ∃ c : Fin (p + 1) → ℝ, ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
  have hmonic : (X ^ p + 1 : ℝ[X]).Monic := monic_X_pow_add_C 1 hp
  have hzero : AdjoinRoot.mk (cyclotomic (2 * p) ℝ) (X ^ p + 1) = 0 := by
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one, root_pow_eq_neg_one p hp, neg_add_cancel]
  have hq : AdjoinRoot.mk (cyclotomic (2 * p) ℝ) q =
      AdjoinRoot.mk (cyclotomic (2 * p) ℝ) (q %ₘ (X ^ p + 1)) := by
    conv_lhs => rw [← modByMonic_add_div q (X ^ p + 1)]
    rw [map_add, map_mul, hzero, zero_mul, add_zero]
  have hdeg : (q %ₘ (X ^ p + 1)).natDegree < p + 1 := by
    have h1 := natDegree_modByMonic_le q hmonic
    have h2 : (X ^ p + 1 : ℝ[X]).natDegree = p := natDegree_X_pow_add_C
    omega
  refine ⟨fun n => (q %ₘ (X ^ p + 1)).coeff n, ?_⟩
  rw [hq]
  conv_rhs => rw [as_sum_range' (q %ₘ (X ^ p + 1)) (p + 1) hdeg]
  rw [map_sum, Fin.sum_univ_eq_sum_range
    (fun n => (q %ₘ (X ^ p + 1)).coeff n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ n) (p + 1)]
  refine sum_congr rfl fun n _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    Algebra.smul_def]
  rfl

/-- Powers of a unit `u` of `ℝ[A]/(φ_{2p}(A))` with underlying element `A`: for an integer `e`,
`u ^ e = (-1) ^ |e / p| • A ^ (e % p)`, with floor division and remainder in `[0, p)`. -/
theorem coe_zpow_of_coe_eq_root (p : ℕ) (hp : p ≠ 0) (u : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : (u : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _) (e : ℤ) :
    ((u ^ e : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) : AdjoinRoot (cyclotomic (2 * p) ℝ)) =
      (-1 : ℝ) ^ (e / (p : ℤ)).natAbs •
        AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (e % (p : ℤ)).toNat := by
  have hup : u ^ (p : ℤ) = -1 := by
    apply Units.ext
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hu, root_pow_eq_neg_one p hp]
    simp
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hnn : 0 ≤ e % (p : ℤ) := Int.emod_nonneg _ hp'
  have he : e = (p : ℤ) * (e / (p : ℤ)) + ((e % (p : ℤ)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hnn, Int.mul_ediv_add_emod]
  conv_lhs => rw [he, zpow_add, zpow_mul, hup, zpow_natCast]
  rcases Int.even_or_odd (e / (p : ℤ)) with h | h
  · rw [h.neg_one_zpow, one_mul, (Int.natAbs_even.mpr h).neg_one_pow, one_smul,
      Units.val_pow_eq_pow_val, hu]
  · rw [h.neg_one_zpow, (Int.natAbs_odd.mpr h).neg_one_pow, neg_one_smul, neg_one_mul,
      Units.val_neg, Units.val_pow_eq_pow_val, hu]

/-- The value of a Laurent polynomial with integer coefficients at a unit `u` of a commutative
ring is the sum of its coefficients times the corresponding powers of `u`. -/
theorem laurent_eval₂_eq_sum {R : Type*} [CommRing R] (u : Rˣ) (P : LaurentPolynomial ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) u P =
      P.coeff.sum fun e a => (a : R) * ((u ^ e : Rˣ) : R) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  rw [Finsupp.sum, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
  rfl

end CyclicExpansion

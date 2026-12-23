import Canon.Lemmas.CyclicExpansion.Root
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Bounds for the coefficient norm on `ℝ[A]/(φ_{2p}(A))`

Tools for the least sup-norm of a representation `y = ∑_{n ≤ p} c_n A ^ n` in
`AdjoinRoot (cyclotomic (2 * p) ℝ)`: an evaluation at a complex root of unity (any `p ≠ 0`), the
coordinate functionals of the basis `1, A, …, A ^ (p - 1)` when `p` is a power of two, which
bound it from below; the effect of multiplying by `A` and by its inverse; and the resulting
vanishing criterion for (Laurent) polynomials with integer coefficients.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- For `p ≠ 0` there is an `ℝ`-algebra map `ℝ[A]/(φ_{2p}(A)) → ℂ` sending `A` to a complex
number of modulus one (a primitive `2p`-th root of unity). -/
theorem exists_algHom_complex (p : ℕ) (hp : p ≠ 0) :
    ∃ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
      ‖φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ))‖ = 1 := by
  have h2p : 2 * p ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp (2 * p) h2p
  have hroot : (cyclotomic (2 * p) ℝ).eval₂ (Algebra.ofId ℝ ℂ : ℝ →+* ℂ)
      (Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ))) = 0 := by
    have h := hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero h2p)
    rw [← map_cyclotomic (2 * p) (algebraMap ℝ ℂ), IsRoot, eval_map] at h
    exact h
  refine ⟨AdjoinRoot.liftAlgHom (cyclotomic (2 * p) ℝ) (Algebra.ofId ℝ ℂ) _ hroot, ?_⟩
  rw [AdjoinRoot.liftAlgHom_root]
  exact hζ.norm'_eq_one h2p

/-- The image of a unit power `u ^ e` under an algebra map `φ` with `‖φ u‖ = 1` has modulus
one. -/
theorem norm_algHom_zpow {R : Type*} [CommRing R] [Algebra ℝ R] (φ : R →ₐ[ℝ] ℂ) (u : Rˣ)
    (hφ : ‖φ (u : R)‖ = 1) (e : ℤ) : ‖φ ((u ^ e : Rˣ) : R)‖ = 1 := by
  have h : φ ((u ^ e : Rˣ) : R) = ((Units.map (φ : R →* ℂ) u ^ e : ℂˣ) : ℂ) := by
    rw [← map_zpow]; rfl
  rw [h, Units.val_zpow_eq_zpow_val, norm_zpow]
  have : ‖((Units.map (φ : R →* ℂ) u : ℂˣ) : ℂ)‖ = 1 := hφ
  rw [this, one_zpow]

/-- An algebra map `φ` to `ℂ` with `‖φ u‖ = 1` sends the value at `u` of a Laurent polynomial
`P` with integer coefficients to a number of modulus at most the sum of the absolute values of
the coefficients of `P`. -/
theorem norm_algHom_laurent_eval₂_le {R : Type*} [CommRing R] [Algebra ℝ R] (φ : R →ₐ[ℝ] ℂ)
    (u : Rˣ) (hφ : ‖φ (u : R)‖ = 1) (P : LaurentPolynomial ℤ) :
    ‖φ (LaurentPolynomial.eval₂ (Int.castRingHom R) u P)‖ ≤
      ∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)| := by
  rw [laurent_eval₂_eq_sum, Finsupp.sum, map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [map_mul, norm_mul, norm_algHom_zpow φ u hφ, mul_one, map_intCast, Complex.norm_intCast]

/-- The cyclotomic polynomial of order `2 · 2 ^ k` is `X ^ (2 ^ k) + 1`. -/
theorem cyclotomic_two_mul_two_pow (k : ℕ) : cyclotomic (2 * 2 ^ k) ℝ = X ^ 2 ^ k + 1 := by
  rw [← pow_succ', cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

/-- For `p = 2 ^ k` and `m < p` there is a linear functional on `ℝ[A]/(φ_{2p}(A))` taking the
value `1` at `A ^ m` and `0` at the other `A ^ n`, `n < p` (the `m`-th coordinate in the basis
`1, A, …, A ^ (p - 1)`); it is bounded by twice the least sup-norm of a representation
`y = ∑_{n ≤ p} c_n A ^ n`. -/
theorem exists_coeffFunctional (k m : ℕ) (hm : m < 2 ^ k) :
    ∃ L : AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ) →ₗ[ℝ] ℝ,
      (∀ n : ℕ, n < 2 ^ k →
        L (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ n) = if n = m then 1 else 0) ∧
      ∀ y : AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ),
        |L y| ≤ 2 * sInf ((fun c : Fin (2 ^ k + 1) → ℝ => ⨆ n, |c n|) ''
          {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ (n : ℕ) = y}) := by
  have hp : 2 ^ k ≠ 0 := by positivity
  have hmon : (cyclotomic (2 * 2 ^ k) ℝ).Monic := cyclotomic.monic _ ℝ
  have hdeg : (cyclotomic (2 * 2 ^ k) ℝ).degree = (2 ^ k : ℕ) := by
    rw [cyclotomic_two_mul_two_pow, ← C_1, degree_X_pow_add_C (by positivity)]
  let L : AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ) →ₗ[ℝ] ℝ :=
    (lcoeff ℝ m).comp (AdjoinRoot.modByMonicHom hmon)
  have hL : ∀ n : ℕ, n < 2 ^ k →
      L (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ n) = if n = m then 1 else 0 := by
    intro n hn
    have h1 : AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ n =
        AdjoinRoot.mk (cyclotomic (2 * 2 ^ k) ℝ) (X ^ n) := by
      rw [map_pow, AdjoinRoot.mk_X]
    have h2 : (X ^ n : ℝ[X]) %ₘ cyclotomic (2 * 2 ^ k) ℝ = X ^ n := by
      rw [modByMonic_eq_self_iff hmon, hdeg, degree_X_pow]
      exact_mod_cast hn
    simp only [L, LinearMap.comp_apply, h1, AdjoinRoot.modByMonicHom_mk, h2, lcoeff_apply,
      coeff_X_pow]
    simp only [eq_comm]
  refine ⟨L, hL, fun y => ?_⟩
  have h := norm_map_le_sum_mul_sInf_iSup_abs
    (fun n : Fin (2 ^ k + 1) => AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ (n : ℕ)) L
    (exists_repr (2 ^ k) hp y)
  have hsum : ∑ n : Fin (2 ^ k + 1), ‖L (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ (n : ℕ))‖
      ≤ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ i : Fin (2 ^ k),
        ‖L (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ ((Fin.castSucc i : Fin (2 ^ k + 1)) : ℕ))‖
        = 1 := by
      have : ∀ i : Fin (2 ^ k),
          ‖L (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^
            ((Fin.castSucc i : Fin (2 ^ k + 1)) : ℕ))‖
          = if i = ⟨m, hm⟩ then 1 else 0 := by
        intro i
        rw [Fin.val_castSucc, hL i i.2]
        by_cases h : (i : ℕ) = m
        · have : i = ⟨m, hm⟩ := Fin.ext h
          simp [this]
        · have : i ≠ ⟨m, hm⟩ := fun h' => h (congrArg Fin.val h')
          simp [h, this]
      rw [sum_congr rfl fun i _ => this i]
      simp
    have hlast : ‖L (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^
        ((Fin.last (2 ^ k) : Fin (2 ^ k + 1)) : ℕ))‖
        ≤ 1 := by
      rw [Fin.val_last, root_pow_eq_neg_one (2 ^ k) hp]
      have h0 := hL 0 (by positivity)
      rw [pow_zero] at h0
      rw [map_neg, norm_neg, h0]
      split_ifs <;> simp
    linarith
  calc |L y| = ‖L y‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sInf_iSup_abs_nonneg _ _)

/-- Multiplication by the generator `A` of `ℝ[A]/(φ_{2p}(A))`, `p ≠ 0`, at most doubles the
least sup-norm of a representation `y = ∑_{n ≤ p} c_n A ^ n`. -/
theorem sInf_root_mul_le (p : ℕ) (hp : p ≠ 0) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y}) ≤
      2 * sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y}) := by
  have hp1 : 1 < p + 1 := by omega
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine le_sInf_iSup_abs _ (exists_repr p hp y) fun c hc => ?_
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  let r : Fin (p + 1) → Fin (p + 1) := fun n =>
    if h : (n : ℕ) < p then ⟨n + 1, by omega⟩ else ⟨1, hp1⟩
  let g : Fin (p + 1) → ℝ := fun n => if (n : ℕ) < p then c n else -c n
  have hy : AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y =
      ∑ n ∈ (univ : Finset (Fin (p + 1))),
        g n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ ((r n : Fin (p + 1)) : ℕ) := by
    rw [← hc, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : (n : ℕ) < p
    · simp only [g, r, h, dif_pos, if_pos, mul_smul_comm, pow_succ']
    · have hn : (n : ℕ) = p := by have := n.2; omega
      simp only [g, r, h, dif_neg, if_neg, not_false_eq_true, mul_smul_comm, pow_one, neg_smul]
      rw [hn, ← pow_succ', pow_succ, root_pow_eq_neg_one p hp, neg_one_mul, smul_neg]
  rw [hy]
  have hbound := sInf_iSup_abs_sum_le
    (fun n : Fin (p + 1) => AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ))
    (univ : Finset (Fin (p + 1))) g r (K := 2) (B := ⨆ n, |c n|) (iSup_abs_nonneg c)
    (fun n _ => by
      by_cases h : (n : ℕ) < p
      · simp only [g, h, if_pos]; exact abs_le_iSup_abs c n
      · simp only [g, h, if_neg, not_false_eq_true, abs_neg]; exact abs_le_iSup_abs c n)
    (fun i => by
      have hsub : (univ.filter fun n : Fin (p + 1) => r n = i) ⊆
          {Fin.last p, ⟨(i : ℕ) - 1, by have := i.2; omega⟩} := by
        intro n hn
        rw [mem_filter] at hn
        rw [mem_insert, mem_singleton]
        by_cases h : (n : ℕ) < p
        · right
          have h2 := hn.2
          simp only [r, h, dif_pos] at h2
          have h3 := congrArg Fin.val h2
          simp only at h3
          exact Fin.ext (by simp only; omega)
        · left
          exact Fin.ext (by have := n.2; simp only [Fin.val_last]; omega)
      exact (card_le_card hsub).trans (card_insert_le _ _))
  exact_mod_cast hbound

/-- Multiplication by `A ^ n` in `ℝ[A]/(φ_{2p}(A))`, `p ≠ 0`, multiplies the least sup-norm of
a representation `y = ∑_{n ≤ p} c_n A ^ n` by at most `2 ^ n`. -/
theorem sInf_root_pow_mul_le (p : ℕ) (hp : p ≠ 0) (n : ℕ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ n * y}) ≤
      2 ^ n * sInf ((fun c : Fin (p + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    refine (sInf_root_mul_le p hp _).trans ?_
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

/-- A polynomial `Q` with integer coefficients vanishes if, for all large `k` and `p = 2 ^ k`,
its value at the generator `A` of `ℝ[A]/(φ_{2p}(A))` has a representation `∑_{n ≤ p} c_n A ^ n`
with all `|c_n| ≤ C / p`. -/
theorem polynomial_eq_zero_of_sInf_le (Q : ℤ[X]) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → sInf ((fun c : Fin (2 ^ k + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ (n : ℕ) =
          Polynomial.eval₂ (Int.castRingHom (AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ)))
            (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ)) Q}) ≤ C / 2 ^ k) :
    Q = 0 := by
  ext m
  rw [coeff_zero]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  set k := k₀ + Q.natDegree + m + N + 1 with hk
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  have hm : m < 2 ^ k := by omega
  have hdeg : Q.natDegree < 2 ^ k := by omega
  have hNk : (N : ℝ) < 2 ^ k := by
    have : N < 2 ^ k := by omega
    exact_mod_cast this
  obtain ⟨L, hL, hLb⟩ := exists_coeffFunctional k m hm
  have hval : L (Polynomial.eval₂ (Int.castRingHom (AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ)))
      (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ)) Q) = (Q.coeff m : ℝ) := by
    rw [eval₂_eq_sum_range, map_sum]
    have hterm : ∀ i ∈ range (Q.natDegree + 1),
        L (Int.castRingHom (AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ)) (Q.coeff i) *
          AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ i) =
          if i = m then (Q.coeff m : ℝ) else 0 := by
      intro i hi
      have hi' : i < 2 ^ k := by have := mem_range.mp hi; omega
      rw [eq_intCast, ← zsmul_eq_mul, map_zsmul, hL i hi']
      split_ifs with him
      · rw [him]; simp
      · simp
    rw [sum_congr rfl hterm, sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have : Q.natDegree < m := by
        rw [mem_range] at hmem; omega
      rw [coeff_eq_zero_of_natDegree_lt this, Int.cast_zero]
  have hbound := (hLb _).trans (mul_le_mul_of_nonneg_left (h k (by omega)) (by norm_num))
  rw [hval] at hbound
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hlt : |(Q.coeff m : ℝ)| < 1 := by
    refine lt_of_le_of_lt hbound ?_
    rw [← mul_div_assoc, div_lt_one hpos]
    linarith
  have : |Q.coeff m| < 1 := by exact_mod_cast hlt
  exact Int.abs_lt_one_iff.mp this

/-- A Laurent polynomial `D` with integer coefficients vanishes if, for all large `k` and
`p = 2 ^ k`, its value at the generator `A` of `ℝ[A]/(φ_{2p}(A))` (as a unit `u`) has a
representation `∑_{n ≤ p} c_n A ^ n` with all `|c_n| ≤ C / p`. -/
theorem laurent_eq_zero_of_sInf_le (D : LaurentPolynomial ℤ) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → ∃ u : (AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ))ˣ,
      (u : AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ)) = AdjoinRoot.root _ ∧
      sInf ((fun c : Fin (2 ^ k + 1) → ℝ => ⨆ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ (n : ℕ) =
          LaurentPolynomial.eval₂ (Int.castRingHom (AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ))) u D})
        ≤ C / 2 ^ k) :
    D = 0 := by
  obtain ⟨n, Q, hQ⟩ := D.exists_T_pow
  have hQ0 : Q = 0 := by
    refine polynomial_eq_zero_of_sInf_le Q (2 ^ n * C) k₀ fun k hk => ?_
    obtain ⟨u, hu, hb⟩ := h k hk
    have heq : Polynomial.eval₂ (Int.castRingHom (AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ)))
        (AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ)) Q =
        AdjoinRoot.root (cyclotomic (2 * 2 ^ k) ℝ) ^ n *
          LaurentPolynomial.eval₂ (Int.castRingHom (AdjoinRoot (cyclotomic (2 * 2 ^ k) ℝ))) u
            D := by
      rw [← hu, ← LaurentPolynomial.eval₂_toLaurent, hQ, map_mul, LaurentPolynomial.eval₂_T_n]
      exact mul_comm _ _
    rw [heq, mul_div_assoc]
    exact (sInf_root_pow_mul_le (2 ^ k) (by positivity) n _).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [hQ0, map_zero] at hQ
  have := congrArg (· * LaurentPolynomial.T (-(n : ℤ))) hQ
  simp only [zero_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, mul_one] at this
  exact this.symm

end CyclicExpansion

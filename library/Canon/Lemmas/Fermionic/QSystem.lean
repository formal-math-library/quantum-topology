/-
Fermionic expressions for the solutions of a normalised Q-system with bounded coefficients.
-/
import Canon.Lemmas.Fermionic.Inversion
import Canon.Lemmas.Fermionic.Jacobian
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Normalised Q-systems

Let `Q i k` be polynomials of constant term one in variables `y j` with `Q i 0 = 1`,
`Q i k ^ 2 = Q i (k+1) Q i (k-1) + y i ^ k ∏ …`, and coefficients bounded in `k` at each degree.
Then each coefficient stabilises in `k`, and the coefficients of a product of the `Q i k` times
the determinant of the logarithmic derivatives of the `Q i 1` are fermionic sums.

## Main statements

* `Fermionic.QSystem.coeff_succ_eq`: the coefficients stabilise.
* `Fermionic.QSystem.sum_binomial_eq_coeff`: the fermionic sums.
-/

open Finset MvPolynomial

namespace Fermionic

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coupling of the levels `(i, k)` and `(j, l)`. -/
def coupling (a : Matrix I I ℤ) (i : I) (k : ℕ) (j : I) (l : ℕ) : ℤ :=
  if j = i then -2 * min (k : ℤ) l else min (-a j i * k) (-a i j * l)

/-- The pairing of the level `(i, k)` with the level `(j, l)` in a product of solutions. -/
def levelPairing (i : I) (k : ℕ) (j : I) (l : ℕ) : ℤ :=
  if j = i then min (k : ℤ) l else 0

/-- The derivation multiplying the monomial of exponents `d` by `-(a d) j`. -/
noncomputable def weightDerivation (a : Matrix I I ℤ) (j : I) :
    Derivation ℚ (MvPolynomial I ℚ) (MvPolynomial I ℚ) :=
  mkDerivation ℚ fun l => C (-(a j l : ℚ)) * X l

/-- The coefficients of a derivative. -/
theorem coeff_weightDerivation (a : Matrix I I ℤ) (j : I) (p : MvPolynomial I ℚ) (d : I →₀ ℕ) :
    coeff d (weightDerivation a j p) = (-∑ l, (a j l : ℚ) * d l) * coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial s r =>
    have h : weightDerivation a j (monomial s r) =
        monomial s ((-∑ l, (a j l : ℚ) * s l) * r) := by
      rw [weightDerivation, mkDerivation_monomial, Finsupp.sum_fintype _ _ fun _ => by simp]
      have e : ∀ l, monomial (s - Finsupp.single l 1) (s l : ℚ) •
          (C (-(a j l : ℚ)) * X l : MvPolynomial I ℚ) = monomial s (-(a j l : ℚ) * s l) := by
        intro l
        rw [smul_eq_mul, X, C_mul_monomial, mul_one, monomial_mul]
        by_cases hl : s l = 0
        · simp [hl]
        · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hl)),
            mul_comm]
      simp only [e, Finset.smul_sum, smul_monomial]
      rw [← map_sum]
      congr 1
      simp [Finset.mul_sum, mul_comm]
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hs
    · subst hs; rfl
    · rw [mul_zero]

/-- A solution of the normalised Q-system of `a` with bounded coefficients. -/
structure QSystem (a : Matrix I I ℤ) (Q : I → ℕ → MvPolynomial I ℚ) : Prop where
  /-- The zeroth members are one. -/
  zero : ∀ i, Q i 0 = 1
  /-- The constant terms are one. -/
  coeff_zero : ∀ i k, coeff 0 (Q i k) = 1
  /-- The recursion. -/
  recursion : ∀ i k, Q i (k + 1) ^ 2 = Q i (k + 2) * Q i k + X i ^ (k + 1) *
    ∏ j ∈ univ.filter (fun j => a i j < 0), ∏ t ∈ range (-a i j).toNat,
      Q j (((-a j i).toNat * (k + 1) + t) / (-a i j).toNat)
  /-- The coefficient at each exponent is bounded in `k`. -/
  bounded : ∀ i d, ∃ B : ℚ, ∀ k, |coeff d (Q i k)| ≤ B

namespace QSystem

variable {a : Matrix I I ℤ} {Q : I → ℕ → MvPolynomial I ℚ} (hQ : QSystem a Q)
include hQ

/-- The coefficients stabilise. -/
theorem coeff_succ_eq (i : I) : ∀ (d : I →₀ ℕ) (k : ℕ), Finsupp.degree d ≤ k →
    coeff d (Q i (k + 1)) = coeff d (Q i k) := by
  intro d
  generalize hD : Finsupp.degree d = D
  induction D using Nat.strong_induction_on generalizing d with
  | h D ih =>
    subst hD
    intro k hk
    set e : ℕ → ℚ := fun k => coeff d (Q i (k + 1) - Q i k) with he
    -- the difference at `d` does not depend on `k`
    have hstep : ∀ k, Finsupp.degree d ≤ k → e (k + 1) = e k := by
      intro k hk
      have hmul : ∀ m, Finsupp.degree d ≤ m → ∀ f : MvPolynomial I ℚ,
          coeff d ((Q i (m + 1) - Q i m) * f) = e m * coeff 0 f := by
        intro m hm f
        rw [coeff_mul, sum_eq_single (d, 0)]
        · rintro ⟨p, r⟩ hpr hne
          rw [HasAntidiagonal.mem_antidiagonal] at hpr
          simp only at hpr ⊢
          have hlt : Finsupp.degree p < Finsupp.degree d := by
            rcases eq_or_ne r 0 with rfl | hr
            · exact absurd (by rw [add_zero] at hpr; rw [hpr]) hne
            · have h1 := congrArg Finsupp.degree hpr
              have h2 : Finsupp.degree r ≠ 0 := mt (Finsupp.degree_eq_zero_iff r).1 hr
              rw [map_add] at h1
              omega
          rw [coeff_sub, ih _ hlt p rfl m (by omega), sub_self, zero_mul]
        · simp [HasAntidiagonal.mem_antidiagonal]
      have hid : (Q i (k + 2) - Q i (k + 1)) * Q i k = (Q i (k + 1) - Q i k) * Q i (k + 1) -
          X i ^ (k + 1) * ∏ j ∈ univ.filter (fun j => a i j < 0), ∏ t ∈ range (-a i j).toNat,
            Q j (((-a j i).toNat * (k + 1) + t) / (-a i j).toNat) := by
        linear_combination -hQ.recursion i k
      have h := congrArg (coeff d) hid
      rw [hmul (k + 1) (by omega), coeff_sub, hmul k hk, hQ.coeff_zero, hQ.coeff_zero, mul_one,
        mul_one, X_pow_eq_monomial, coeff_monomial_mul', if_neg, sub_zero] at h
      · exact h
      · intro hle
        have := Finsupp.degree_mono hle
        rw [Finsupp.degree_single] at this
        omega
    set D := Finsupp.degree d
    have hconst : ∀ m, e (D + m) = e D := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => rw [← add_assoc, hstep _ (Nat.le_add_right _ _), ihm]
    have hlin : ∀ m : ℕ, coeff d (Q i (D + m)) = coeff d (Q i D) + m * e D := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        have h1 := hconst m
        simp only [he, coeff_sub] at h1 ihm ⊢
        rw [← add_assoc]
        push_cast
        linear_combination h1 + ihm
    suffices h0 : e D = 0 by
      have h1 := hconst (k - D)
      rw [Nat.add_sub_cancel' hk, h0] at h1
      simp only [he, coeff_sub, sub_eq_zero] at h1
      exact h1
    by_contra hne
    obtain ⟨B, hB⟩ := hQ.bounded i d
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * B / |e D|)
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hm
    have h1 : |(m : ℚ) * e D| ≤ 2 * B := by
      rw [show (m : ℚ) * e D = coeff d (Q i (D + m)) - coeff d (Q i D) by rw [hlin]; ring]
      calc _ ≤ |coeff d (Q i (D + m))| + |coeff d (Q i D)| := abs_sub _ _
        _ ≤ 2 * B := by rw [two_mul]; exact add_le_add (hB _) (hB _)
    rw [abs_mul, Nat.abs_cast] at h1
    exact absurd hm (not_lt.2 h1)

/-- A consequence of the stabilisation, in truncated polynomials. -/
theorem mk_succ_eq (i : I) {n k : ℕ} (hk : n ≤ k + 1) :
    Ideal.Quotient.mk (idealOfVars I ℚ ^ n) (Q i (k + 1)) =
      Ideal.Quotient.mk (idealOfVars I ℚ ^ n) (Q i k) := by
  rw [Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
  intro d hd
  rw [coeff_sub, hQ.coeff_succ_eq i d k (by omega), sub_self]

omit [DecidableEq I] in
/-- A polynomial of constant term one is a unit in truncated polynomials. -/
theorem isUnit_mk (i : I) (k n : ℕ) :
    IsUnit (Ideal.Quotient.mk (idealOfVars I ℚ ^ n) (Q i k)) := by
  have h : IsNilpotent (Ideal.Quotient.mk (idealOfVars I ℚ ^ n) (1 - Q i k)) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.pow_mem_pow ?_ n
    rw [← pow_one (idealOfVars I ℚ), mem_pow_idealOfVars_iff']
    intro d hd
    rw [(Finsupp.degree_eq_zero_iff d).1 (by omega), coeff_sub, MvPolynomial.coeff_zero_one,
      hQ.coeff_zero, sub_self]
  simpa using IsNilpotent.isUnit_one_sub h

end QSystem

/-- Sums of floors over a full period. -/
theorem sum_range_add_div (A m : ℕ) (hA : 0 < A) : ∑ t ∈ range A, (m + t) / A = m := by
  induction m with
  | zero => exact sum_eq_zero fun t ht => Nat.div_eq_of_lt (by simpa using ht)
  | succ m ih =>
    have h : ∑ t ∈ range (A + 1), (m + t) / A = m + (m + A) / A := by rw [sum_range_succ, ih]
    rw [sum_range_succ'] at h
    rw [sum_congr rfl fun t _ => by rw [show m + 1 + t = m + (t + 1) by omega]]
    rw [Nat.add_div_right _ hA, add_zero] at h
    omega

/-- Sums of truncated floors over a full period. -/
theorem sum_range_min_add_div (A m l : ℕ) (hA : 0 < A) :
    ∑ t ∈ range A, min ((m + t) / A) l = min m (A * l) := by
  rcases le_or_gt m (A * l) with h | h
  · rw [min_eq_left h]
    refine Eq.trans (sum_congr rfl fun t ht => min_eq_left ?_) (sum_range_add_div A m hA)
    rw [Nat.div_le_iff_le_mul_add_pred hA]
    have := mem_range.1 ht
    omega
  · rw [min_eq_right h.le]
    refine Eq.trans (sum_congr rfl fun t _ => min_eq_right ?_) (by simp)
    rw [Nat.le_div_iff_mul_le hA, mul_comm]
    omega

/-- A product of powers of a family, by exponents. -/
theorem prod_prod_zpow {M ι κ : Type*} [CommGroup M] [Fintype κ] (t : Finset ι) (u : κ → M)
    (e : ι → κ → ℤ) : ∏ j ∈ t, ∏ c, u c ^ e j c = ∏ c, u c ^ ∑ j ∈ t, e j c := by
  rw [prod_comm]
  refine prod_congr rfl fun c _ => ?_
  apply Additive.ofMul.injective
  simp [ofMul_prod, ofMul_zpow, Finset.sum_smul]

/-- A sequence of units with the second differences of the level pairing is a product of units
indexed by the levels. -/
theorem eq_prod_zpow_of_recursion {M : Type*} [CommGroup M] {n : ℕ} (q : ℕ → M) (h0 : q 0 = 1)
    (hn : ∀ k, n ≤ k → q (k + 1) = q k) (u : Fin n → M)
    (hu : ∀ l : Fin n, u l = q ((l : ℕ) + 2) * q l / q ((l : ℕ) + 1) ^ 2) (k : ℕ) :
    q k = ∏ l : Fin n, u l ^ (-(min (k : ℤ) ((l : ℕ) + 1))) := by
  set w : ℕ → M := fun k => ∏ l : Fin n, u l ^ (-(min (k : ℤ) ((l : ℕ) + 1))) with hw
  set s : ℕ → M := fun m => (q (m + 1) / w (m + 1)) / (q m / w m) with hs
  have hwrec : ∀ l : Fin n, w ((l : ℕ) + 2) * w l / w ((l : ℕ) + 1) ^ 2 = u l := by
    intro l
    simp only [hw, sq, div_eq_mul_inv, ← prod_mul_distrib, ← prod_inv_distrib, ← zpow_neg,
      ← zpow_add]
    rw [prod_eq_single l]
    · refine (congrArg (u l ^ ·) (?_ : _ = (1 : ℤ))).trans (zpow_one _)
      push_cast
      omega
    · intro b _ hb
      have : (b : ℕ) ≠ l := fun e => hb (Fin.ext e)
      refine (congrArg (u b ^ ·) (?_ : _ = (0 : ℤ))).trans (zpow_zero _)
      push_cast
      omega
    · simp
  have hlast : ∀ m, n ≤ m → s m = 1 := by
    intro m hm
    have : w (m + 1) = w m := prod_congr rfl fun l _ => by
      congr 2
      have := l.2
      push_cast
      omega
    simp only [hs, hn m hm, this, div_self']
  have hsm : ∀ l : Fin n, s ((l : ℕ) + 1) = s l := by
    intro l
    have h1 : q ((l : ℕ) + 2) * q l / q ((l : ℕ) + 1) ^ 2 =
        w ((l : ℕ) + 2) * w l / w ((l : ℕ) + 1) ^ 2 := by rw [hwrec, ← hu]
    simp only [hs]
    rw [div_eq_div_iff_mul_eq_mul] at h1 ⊢
    simp only [div_mul_div_comm]
    rw [div_eq_div_iff_mul_eq_mul]
    simp only [pow_two] at h1
    calc _ = (q ((l : ℕ) + 1 + 1) * q l * (w ((l : ℕ) + 1) * w ((l : ℕ) + 1))) := by ac_rfl
      _ = (w ((l : ℕ) + 1 + 1) * w l * (q ((l : ℕ) + 1) * q ((l : ℕ) + 1))) := h1
      _ = _ := by ac_rfl
  have hs1 : ∀ m, s m = 1 := by
    suffices h : ∀ j m, n ≤ m + j → s m = 1 from fun m => h n m (Nat.le_add_left _ _)
    intro j
    induction j with
    | zero => exact hlast
    | succ j ih =>
      intro m hm
      by_cases hmn : m < n
      · rw [← hsm ⟨m, hmn⟩]
        exact ih (m + 1) (by omega)
      · exact hlast m (by omega)
  have hz : ∀ m, q m / w m = 1 := by
    intro m
    induction m with
    | zero =>
      have hw0 : w 0 = 1 := prod_eq_one fun l _ => by
        rw [show -(min ((0 : ℕ) : ℤ) ((l : ℕ) + 1)) = 0 by omega, zpow_zero]
      rw [h0, hw0, div_one]
    | succ m ih =>
      have := hs1 m
      simp only [hs, ih, div_one] at this
      exact this
  exact div_eq_one.1 (hz k)

namespace QSystem

variable {a : Matrix I I ℤ} {Q : I → ℕ → MvPolynomial I ℚ}

/-- **The fermionic sums of a normalised Q-system.** -/
theorem sum_binomial_eq_coeff (hQ : QSystem a Q) (ha : ∀ i, a i i = 2)
    (ha' : ∀ i j, i ≠ j → a i j ≤ 0) (haz : ∀ i j, a i j = 0 → a j i = 0)
    (sym : I → ℕ) (hsym : ∀ i j, (sym i : ℤ) * a i j = sym j * a j i) (hsym0 : ∀ i, 0 < sym i)
    {n : ℕ} (ν : (I × ℕ) →₀ ℕ) (β : I →₀ ℕ) (hβ : Finsupp.degree β < n) :
    ∑ N ∈ (Fintype.piFinset fun _ : I × Fin n => range n).filter
        (fun N => ∀ i, ∑ l : Fin n, N (i, l) * ((l : ℕ) + 1) = β i),
      ∏ b, Ring.choose ((((ν.sum fun w m => (m : ℤ) * levelPairing w.1 w.2 b.1 ((b.2 : ℕ) + 1)) +
        ∑ c : I × Fin n, (N c : ℤ) * coupling a c.1 ((c.2 : ℕ) + 1) b.1 ((b.2 : ℕ) + 1) + N b :
          ℤ)) : ℚ) (N b) =
      coeff β ((ν.prod fun w m => Q w.1 w.2 ^ m) *
        Matrix.det (Matrix.of fun i j =>
          (if i = j then Q i 1 else 0) + weightDerivation a j (Q i 1))) := by
  classical
  set J := idealOfVars I ℚ ^ n with hJ
  set π := Ideal.Quotient.mk J with hπ
  choose qU hqU using fun i k => hQ.isUnit_mk i k n
  have hqπ : ∀ i k, π (Q i k) = qU i k := fun i k => (hqU i k).symm
  set u : I × Fin n → (MvPolynomial I ℚ ⧸ J)ˣ := fun b =>
    qU b.1 ((b.2 : ℕ) + 2) * qU b.1 b.2 / qU b.1 ((b.2 : ℕ) + 1) ^ 2 with hu_def
  set x : I × Fin n → MvPolynomial I ℚ ⧸ J := fun b => 1 - u b with hx_def
  -- the solutions are products of the `u`
  have hprod : ∀ i k, qU i k = ∏ b, u b ^ (-levelPairing i k b.1 ((b.2 : ℕ) + 1)) := by
    intro i k
    have h := eq_prod_zpow_of_recursion (qU i)
      (Units.ext (by rw [hqU, hQ.zero, map_one, Units.val_one]))
      (fun m hm => Units.ext (by rw [hqU, hqU]; exact hQ.mk_succ_eq i (by omega)))
      (fun l => u (i, l)) (fun l => rfl) k
    rw [h, Fintype.prod_prod_type, prod_eq_single i]
    · refine prod_congr rfl fun l _ => ?_
      simp [levelPairing]
    · intro j _ hj
      exact prod_eq_one fun l _ => by simp [levelPairing, hj]
    · simp
  -- the exponent identity behind the recursion
  have hexp : ∀ b c : I × Fin n,
      -2 * levelPairing b.1 ((b.2 : ℕ) + 1) c.1 ((c.2 : ℕ) + 1) +
        ∑ j ∈ univ.filter (fun j => a b.1 j < 0), ∑ t ∈ range (-a b.1 j).toNat,
          levelPairing j (((-a j b.1).toNat * ((b.2 : ℕ) + 1) + t) / (-a b.1 j).toNat) c.1
            ((c.2 : ℕ) + 1) =
      coupling a b.1 ((b.2 : ℕ) + 1) c.1 ((c.2 : ℕ) + 1) := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    simp only [levelPairing, coupling]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl, sum_eq_zero, add_zero]
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      have : j ≠ t := fun e => by subst e; rw [ha] at ht; omega
      simp [this]
    rw [if_neg hji, if_neg hji, mul_zero, zero_add]
    rcases lt_or_eq_of_le (ha' i j (Ne.symm hji)) with hlt | heq
    · rw [sum_eq_single j]
      · simp only [if_true]
        have hA : 0 < (-a i j).toNat := by omega
        have h := sum_range_min_add_div (-a i j).toNat ((-a j i).toNat * ((k : ℕ) + 1))
          ((l : ℕ) + 1) hA
        rw [← Int.natCast_inj] at h
        push_cast at h
        rw [Int.toNat_of_nonneg (by linarith [ha' j i hji]),
          Int.toNat_of_nonneg (by omega)] at h
        push_cast
        rw [Int.toNat_of_nonneg (by linarith [ha' j i hji]), Int.toNat_of_nonneg (by omega)]
        exact h
      · intro t _ ht
        simp [Ne.symm ht]
      · simp [hlt]
    · rw [haz i j heq, heq, sum_eq_zero]
      · simp
      · intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht
        have : j ≠ t := fun e => by subst e; omega
        simp [this]
  -- the variables in terms of the `u`
  have hxy : ∀ b : I × Fin n,
      x b * ((∏ c, u c ^ coupling a b.1 ((b.2 : ℕ) + 1) c.1 ((c.2 : ℕ) + 1) :
        (MvPolynomial I ℚ ⧸ J)ˣ) : MvPolynomial I ℚ ⧸ J) = π (X b.1) ^ ((b.2 : ℕ) + 1) := by
    intro b
    obtain ⟨i, k⟩ := b
    set P : (MvPolynomial I ℚ ⧸ J)ˣ := ∏ j ∈ univ.filter (fun j => a i j < 0),
      ∏ t ∈ range (-a i j).toNat,
        qU j (((-a j i).toNat * ((k : ℕ) + 1) + t) / (-a i j).toNat) with hP
    have hg : ∏ c, u c ^ coupling a i ((k : ℕ) + 1) c.1 ((c.2 : ℕ) + 1) =
        qU i ((k : ℕ) + 1) ^ 2 / P := by
      have hP' : P = ∏ c, u c ^ ∑ j ∈ univ.filter (fun j => a i j < 0),
          ∑ t ∈ range (-a i j).toNat,
            -levelPairing j (((-a j i).toNat * ((k : ℕ) + 1) + t) / (-a i j).toNat) c.1
              ((c.2 : ℕ) + 1) := by
        rw [hP]
        exact (prod_congr rfl fun j _ => (prod_congr rfl fun t _ => hprod j _).trans
          (prod_prod_zpow _ _ _)).trans (prod_prod_zpow _ _ _)
      rw [hP', hprod i ((k : ℕ) + 1)]
      rw [sq, ← prod_mul_distrib, eq_div_iff_mul_eq']
      refine prod_mul_distrib.symm.trans (prod_congr rfl fun c _ => ?_)
      rw [← zpow_add, ← zpow_add, ← hexp (i, k) c]
      simp only [sum_neg_distrib]
      refine congrArg (u c ^ ·) ?_
      ring
    have hrec := congrArg π (hQ.recursion i k)
    simp only [map_pow, map_mul, map_add, map_prod, hqπ, ← Units.coe_prod] at hrec
    rw [hg, hx_def, hu_def]
    simp only [div_eq_mul_inv, Units.val_mul, ← hP] at hrec ⊢
    have h1 := (qU i ((k : ℕ) + 1) ^ 2).inv_mul
    have h2 := P.mul_inv
    simp only [Units.val_pow_eq_pow_val] at h1 hrec ⊢
    linear_combination (P⁻¹ : (MvPolynomial I ℚ ⧸ J)ˣ).val * hrec +
      π (X i) ^ ((k : ℕ) + 1) * h2 -
      (qU i ((k : ℕ) + 2) : MvPolynomial I ℚ ⧸ J) * qU i k *
        (P⁻¹ : (MvPolynomial I ℚ ⧸ J)ˣ).val * h1
  -- nilpotency
  have hXn : ∀ b : I × Fin n, (π (X b.1) ^ ((b.2 : ℕ) + 1)) ^ n = 0 := fun b => by
    rw [← pow_mul, ← map_pow, hπ, Ideal.Quotient.eq_zero_iff_mem, hJ, X_pow_eq_monomial,
      monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, Finsupp.degree_single]
    nlinarith
  have hxn : ∀ b, x b ^ n = 0 := fun b => by
    have h := hXn b
    rw [← hxy b, mul_pow] at h
    exact (((∏ c, u c ^ coupling a b.1 ((b.2 : ℕ) + 1) c.1 ((c.2 : ℕ) + 1))).isUnit.pow n
      ).mul_left_eq_zero.1 h
  have hu : ∀ b, (u b : MvPolynomial I ℚ ⧸ J) = 1 - x b := fun b => by simp [x]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hβ
  set g : Matrix (I × Fin n) (I × Fin n) ℤ := Matrix.of fun b c =>
    coupling a b.1 ((b.2 : ℕ) + 1) c.1 ((c.2 : ℕ) + 1) with hg
  set p : I × Fin n → ℤ := fun b =>
    ν.sum fun w m => (m : ℤ) * levelPairing w.1 w.2 b.1 ((b.2 : ℕ) + 1) with hp
  have hinv := sum_binomial_mul_det hn hxn u hu g p
  -- the derivations
  have hDJ : ∀ j f, π f = 0 → π (weightDerivation a j f) = 0 := fun j f hf => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, hJ, mem_pow_idealOfVars_iff'] at hf ⊢
    intro d hd
    rw [coeff_weightDerivation, hf d hd, mul_zero]
  set D : I → Derivation ℚ (MvPolynomial I ℚ ⧸ J) (MvPolynomial I ℚ ⧸ J) := fun j =>
    Derivation.liftOfSurjective (f := Ideal.Quotient.mkₐ ℚ J) Ideal.Quotient.mk_surjective
      (d := weightDerivation a j) (hDJ j) with hD
  have hDπ : ∀ j f, D j (π f) = π (weightDerivation a j f) := fun j f =>
    Derivation.liftOfSurjective_apply (f := Ideal.Quotient.mkₐ ℚ J) Ideal.Quotient.mk_surjective
      (hDJ j) f
  set cM : Matrix (I × Fin n) I ℤ := Matrix.of fun b j => -(((b.2 : ℕ) + 1 : ℤ) * a j b.1) with hc
  have hy : ∀ b j, D j (x b * ((∏ c, u c ^ g b c : (MvPolynomial I ℚ ⧸ J)ˣ) :
      MvPolynomial I ℚ ⧸ J)) = cM b j • (x b * ((∏ c, u c ^ g b c :
      (MvPolynomial I ℚ ⧸ J)ˣ) : MvPolynomial I ℚ ⧸ J)) := fun b j => by
    simp only [hg, Matrix.of_apply, hxy, ← map_pow, hDπ, ← map_zsmul]
    congr 1
    ext d
    rw [coeff_weightDerivation, coeff_smul, X_pow_eq_monomial, coeff_monomial]
    split_ifs with hd
    · subst hd
      rw [sum_eq_single b.1 (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
      simp [hc, Matrix.of_apply]
      ring
    · simp
  set h : I × Fin n → ℕ := fun b => ((b.2 : ℕ) + 1) * sym b.1 with hh
  have htri : ∀ b c, h b ≤ h c → g b c = cM b c.1 := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hle
    simp only [hg, hc, Matrix.of_apply, coupling, hh] at hle ⊢
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, ha]
      have := Nat.le_of_mul_le_mul_right hle (hsym0 j)
      push_cast
      omega
    · rw [if_neg hji, min_eq_left]
      · push_cast; ring
      have h1 := hsym i j
      have h2 := ha' i j (Ne.symm hji)
      have h3 : ((((k : ℕ) + 1) * sym i : ℕ) : ℤ) ≤ (((l : ℕ) + 1) * sym j : ℕ) := by
        exact_mod_cast hle
      have h4 : (0 : ℤ) < sym j := by exact_mod_cast hsym0 j
      push_cast at h3 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h3 (neg_nonneg.2 h2)]
  have hQ1 : ∀ i, π (Q i 1) = ((∏ b ∈ univ.filter (fun b : I × Fin n => b.1 = i), (u b)⁻¹ :
      (MvPolynomial I ℚ ⧸ J)ˣ) : MvPolynomial I ℚ ⧸ J) := fun i => by
    rw [hqπ, hprod, prod_filter]
    refine congrArg Units.val (prod_congr rfl fun b _ => ?_)
    by_cases hb : b.1 = i
    · rw [if_pos hb, levelPairing, if_pos hb,
        show -min ((1 : ℕ) : ℤ) (((b.2 : ℕ) + 1 : ℕ) : ℤ) = -1 by push_cast; omega, zpow_neg_one]
    · simp [hb, levelPairing]
  have hjac := det_derivation_mul_det x (fun b => ⟨n, hxn b⟩) u hu g cM D hy Prod.fst h htri
    (fun i => π (Q i 1)) hQ1
  -- combine
  set Z : Matrix (I × Fin n) (I × Fin n) (MvPolynomial I ℚ ⧸ J) :=
    Matrix.diagonal fun b => x b * ((u b)⁻¹ : (MvPolynomial I ℚ ⧸ J)ˣ) with hZ
  have hsplit : Matrix.det (1 - Matrix.diagonal x * (g.transpose + 1).map
        fun z : ℤ => (z : MvPolynomial I ℚ ⧸ J)) =
      (∏ b, (u b : MvPolynomial I ℚ ⧸ J)) *
        Matrix.det (1 - g.map (fun z : ℤ => (z : MvPolynomial I ℚ ⧸ J)) * Z) := by
    have e : 1 - Matrix.diagonal x * (g.transpose + 1).map
          (fun z : ℤ => (z : MvPolynomial I ℚ ⧸ J)) =
        Matrix.diagonal (fun b => (u b : MvPolynomial I ℚ ⧸ J)) *
          (1 - g.map (fun z : ℤ => (z : MvPolynomial I ℚ ⧸ J)) * Z).transpose := by
      ext b c
      simp only [hZ, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.diagonal_transpose, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.map_apply,
        Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply]
      have hvu := (u b).mul_inv
      split_ifs with hbc
      · subst hbc
        push_cast
        linear_combination (x b * (g b b : MvPolynomial I ℚ ⧸ J)) * hvu - hu b
      · push_cast
        linear_combination (x b * (g c b : MvPolynomial I ℚ ⧸ J)) * hvu
    rw [e, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  have hall : (∏ b, (u b : MvPolynomial I ℚ ⧸ J)) * ∏ i, π (Q i 1) = 1 := by
    simp only [hQ1, ← Units.coe_prod]
    rw [prod_fiberwise, ← Units.val_mul, ← prod_mul_distrib]
    simp
  have hνp : π (ν.prod fun w m => Q w.1 w.2 ^ m) * ((∏ b, u b ^ p b :
      (MvPolynomial I ℚ ⧸ J)ˣ) : MvPolynomial I ℚ ⧸ J) = 1 := by
    simp only [Finsupp.prod, map_prod, map_pow, hqπ, ← Units.val_pow_eq_pow_val,
      ← Units.coe_prod, ← Units.val_mul]
    rw [← Units.val_one]
    congr 1
    simp only [hprod, hp, Finsupp.sum, ← prod_pow]
    rw [prod_comm, ← prod_mul_distrib]
    refine prod_eq_one fun b _ => ofMul_eq_zero.1 ?_
    simp only [ofMul_mul, ofMul_prod, ofMul_pow, ofMul_zpow, Finset.sum_smul, ← sum_add_distrib]
    refine sum_eq_zero fun w _ => ?_
    rw [← natCast_zsmul, ← mul_smul, ← add_smul,
      show ((ν w : ℤ) * -levelPairing w.1 w.2 b.1 ((b.2 : ℕ) + 1) +
        (ν w : ℤ) * levelPairing w.1 w.2 b.1 ((b.2 : ℕ) + 1)) = 0 by ring, zero_smul]
  set F : MvPolynomial I ℚ ⧸ J := ∑ N ∈ Fintype.piFinset fun _ : I × Fin n => range n,
    (∏ b, algebraMap ℚ _ (Ring.choose (((p b + ∑ c, (N c : ℤ) * g c b + N b : ℤ)) : ℚ) (N b))) *
      ∏ c, (x c * ((∏ b, u b ^ g c b : (MvPolynomial I ℚ ⧸ J)ˣ) : MvPolynomial I ℚ ⧸ J)) ^ N c
    with hF
  have hFeq : F = π ((ν.prod fun w m => Q w.1 w.2 ^ m) * Matrix.det (Matrix.of fun i j =>
      (if i = j then Q i 1 else 0) + weightDerivation a j (Q i 1))) := by
    rw [map_mul, RingHom.map_det]
    have hm : π.mapMatrix (Matrix.of fun i j =>
          (if i = j then Q i 1 else 0) + weightDerivation a j (Q i 1)) =
        Matrix.of fun i j => (if i = j then π (Q i 1) else 0) + D j (π (Q i 1)) := by
      ext i j
      simp [hDπ, apply_ite π]
    rw [hm]
    set M := Matrix.det (Matrix.of fun i j => (if i = j then π (Q i 1) else 0) + D j (π (Q i 1)))
    set A := Matrix.det (1 - g.map (fun z : ℤ => (z : MvPolynomial I ℚ ⧸ J)) * Z)
    rw [hsplit] at hinv
    have hinv' : F * _ * _ = 1 := hinv
    linear_combination π (ν.prod fun w m => Q w.1 w.2 ^ m) * M * hinv' -
      F * hall - F * (∏ b, (u b : MvPolynomial I ℚ ⧸ J)) *
        π (ν.prod fun w m => Q w.1 w.2 ^ m) * ((∏ b, u b ^ p b :
          (MvPolynomial I ℚ ⧸ J)ˣ) : MvPolynomial I ℚ ⧸ J) * hjac -
      F * (∏ b, (u b : MvPolynomial I ℚ ⧸ J)) * (∏ i, π (Q i 1)) * hνp
  -- read off the coefficient
  have hterm : ∀ N : I × Fin n → ℕ,
      ∏ c, (x c * ((∏ b, u b ^ g c b : (MvPolynomial I ℚ ⧸ J)ˣ) : MvPolynomial I ℚ ⧸ J)) ^ N c =
        π (monomial (Finsupp.equivFunOnFinite.symm fun i => ∑ l : Fin n, N (i, l) * ((l : ℕ) + 1))
          1) := by
    intro N
    simp only [hg, Matrix.of_apply, hxy, ← map_pow, ← map_prod, ← pow_mul]
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      Fintype.prod_prod_type]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only
    rw [prod_pow_eq_pow_sum]
    simp [mul_comm]
  simp only [hterm] at hF
  have hcoef := hFeq
  rw [hF] at hcoef
  simp only [← AlgHom.commutes (Ideal.Quotient.mkₐ ℚ J), ← map_prod, ← map_mul, ← map_sum,
    hπ, ← Ideal.Quotient.mkₐ_eq_mk ℚ J] at hcoef
  simp only [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, hJ, mem_pow_idealOfVars_iff'] at hcoef
  have h0 := hcoef β hβ
  rw [coeff_sub, sub_eq_zero] at h0
  rw [← h0, coeff_sum, sum_filter]
  refine sum_congr rfl fun N _ => ?_
  simp only [MvPolynomial.algebraMap_eq, C_mul_monomial, mul_one, coeff_monomial]
  refine if_congr ⟨fun hN => Finsupp.ext hN, fun hN i => by rw [← hN]; rfl⟩ ?_ rfl
  refine prod_congr rfl fun b _ => ?_
  simp [hp, hg]

end QSystem

end Fermionic

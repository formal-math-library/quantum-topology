/-
Multivariate inversion of fermionic sums.
-/
import Canon.Lemmas.Matrix.MacMahon
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Inversion of fermionic sums

Let `x` be nilpotent elements of a `ℚ`-algebra, `u b = 1 - x b`, `g` an integer matrix and
`y a = x a ∏ b, u b ^ g a b`.  The fermionic series
`∑ N, ∏ b, C(P b + N b, N b) ∏ a, y a ^ N a` with `P b = p b + ∑ a, N a g a b` times `∏ b, u b ^ p b`
does not depend on `p`: it is the inverse of `det (1 - diag x (1 + gᵀ))`.

The coefficient of `x ^ M` of the product is a finite difference of order `M` of a polynomial of
degree `|M|`, so it only sees the top homogeneous part, which gives the coefficients of MacMahon's
master theorem.

## Main statement

* `Fermionic.sum_binomial_mul_det`.
-/

open Finset

namespace Fermionic

section Binomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The partial sums of the binomial series of exponents `P` and `P + 1`. -/
theorem sum_choose_succ (x : R) (P : ℚ) (m : ℕ) :
    ∑ k ∈ range (m + 1), algebraMap ℚ R ((-1) ^ k * Ring.choose (P + 1) k) * x ^ k =
      (1 - x) * ∑ k ∈ range (m + 1), algebraMap ℚ R ((-1) ^ k * Ring.choose P k) * x ^ k +
        algebraMap ℚ R ((-1) ^ m * Ring.choose P m) * x ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (m + 1), Ring.choose_succ_succ]
    simp only [map_mul, map_pow, map_neg, map_one, map_add]
    ring

/-- The binomial series of a nilpotent element. -/
theorem unit_zpow_eq_sum {x : R} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 0) (u : Rˣ)
    (hu : (u : R) = 1 - x) (P : ℤ) :
    ((u ^ P : Rˣ) : R) =
      ∑ k ∈ range n, algebraMap ℚ R ((-1) ^ k * Ring.choose (P : ℚ) k) * x ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have key : ∀ Q : ℚ,
      ∑ k ∈ range (m + 1), algebraMap ℚ R ((-1) ^ k * Ring.choose (Q + 1) k) * x ^ k =
        (u : R) * ∑ k ∈ range (m + 1), algebraMap ℚ R ((-1) ^ k * Ring.choose Q k) * x ^ k :=
    fun Q => by rw [sum_choose_succ, hx, mul_zero, add_zero, hu]
  induction P using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [Ring.choose_zero_ite, hk]
    · simp
  | succ P ih =>
    rw [Int.cast_add, Int.cast_one, key, ← ih, zpow_add_one, Units.val_mul, mul_comm]
  | pred P ih =>
    have h := key ((-(P : ℤ) - 1 : ℤ) : ℚ)
    rw [show (((-(P : ℤ) - 1 : ℤ) : ℚ) + 1) = ((-(P : ℤ) : ℤ) : ℚ) by push_cast; ring, ← ih] at h
    rw [zpow_sub_one, Units.val_mul, h, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

end Binomial

section Difference

/-- The finite difference of order `m` at `0` of `t ↦ t ^ e`, for `e ≤ m`. -/
theorem sum_neg_one_pow_mul_choose_mul_pow {m e : ℕ} (he : e ≤ m) :
    ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * m.choose k * (k : ℚ) ^ e =
      if e = m then (m.factorial : ℚ) else 0 := by
  have h := fwdDiff_iter_eq_sum_shift (h := (1 : ℚ)) (fun r : ℚ => r ^ e) m 0
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul] at h
  push_cast at h
  rw [← h]
  split_ifs with hem
  · rw [hem, fwdDiff_iter_eq_factorial]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne he hem)]
    rfl

variable {S : Type*} [Fintype S] [DecidableEq S]

open MvPolynomial in
/-- The finite difference of order `M` at `0` of a polynomial of degree `≤ |M|` is `M!` times its
coefficient at `M`. -/
theorem sum_difference_eval (M : S →₀ ℕ) (φ : MvPolynomial S ℚ)
    (hφ : φ.totalDegree ≤ Finsupp.degree M) :
    ∑ N ∈ Fintype.piFinset (fun b => range (M b + 1)),
        (∏ b, (-1 : ℚ) ^ (M b - N b) * (M b).choose (N b)) * eval (fun b => (N b : ℚ)) φ =
      coeff M φ * ∏ b, ((M b).factorial : ℚ) := by
  simp only [eval_eq', mul_sum]
  rw [sum_comm]
  have key : ∀ d ∈ φ.support, (∑ N ∈ Fintype.piFinset (fun b => range (M b + 1)),
      (∏ b, (-1 : ℚ) ^ (M b - N b) * (M b).choose (N b)) *
        (coeff d φ * ∏ b, (N b : ℚ) ^ d b)) =
      if d = M then coeff M φ * ∏ b, ((M b).factorial : ℚ) else 0 := by
    intro d hd
    have hfac : (∑ N ∈ Fintype.piFinset (fun b => range (M b + 1)),
        (∏ b, (-1 : ℚ) ^ (M b - N b) * (M b).choose (N b)) *
          (coeff d φ * ∏ b, (N b : ℚ) ^ d b)) =
        coeff d φ *
          ∏ b, ∑ k ∈ range (M b + 1), (-1 : ℚ) ^ (M b - k) * (M b).choose k * (k : ℚ) ^ d b := by
      rw [prod_univ_sum, mul_sum]
      refine sum_congr rfl fun N _ => ?_
      rw [prod_mul_distrib (g := fun b => (N b : ℚ) ^ d b)]
      ring
    rw [hfac]
    split_ifs with hdM
    · subst hdM
      congr 1
      refine prod_congr rfl fun b _ => ?_
      rw [sum_neg_one_pow_mul_choose_mul_pow le_rfl, if_pos rfl]
    · obtain ⟨b, hb⟩ : ∃ b, d b < M b := by
        by_contra! hle
        refine hdM ?_
        have hdeg : Finsupp.degree d ≤ Finsupp.degree M := (le_totalDegree hd).trans hφ
        have hsum : ∑ b, d b = ∑ b, M b := by
          refine le_antisymm ?_ (sum_le_sum fun b _ => hle b)
          rwa [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum]
        exact Finsupp.ext fun b => ((sum_eq_sum_iff_of_le fun b _ => hle b).1 hsum.symm b
          (mem_univ b)).symm
      rw [prod_eq_zero (mem_univ b), mul_zero]
      rw [sum_neg_one_pow_mul_choose_mul_pow hb.le, if_neg hb.ne]
  rw [sum_congr rfl key, sum_ite_eq' φ.support M]
  split_ifs with hM
  · rfl
  · rw [notMem_support_iff.1 hM, zero_mul]

omit [Fintype S] in
open MvPolynomial in
/-- A product of polynomials of degree at most one has the degree of their number, and in that
degree only their linear parts count. -/
theorem totalDegree_prod_linear_le_and_coeff {ι : Type*} (s : Finset ι)
    (L : ι → MvPolynomial S ℚ) (c : ι → ℚ) (hL : ∀ t ∈ s, (L t).IsHomogeneous 1) :
    (∏ t ∈ s, (L t + C (c t))).totalDegree ≤ s.card ∧
      ∀ d : S →₀ ℕ, Finsupp.degree d = s.card →
        coeff d (∏ t ∈ s, (L t + C (c t))) = coeff d (∏ t ∈ s, L t) := by
  classical
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
  · refine (sum_le_sum fun t ht => (totalDegree_add _ _).trans
      (max_le (hL t ht).totalDegree_le (by simp))).trans ?_
    simp
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    intro d hd
    rw [card_insert_of_notMem ht] at hd
    have hL' : ∀ r ∈ s, (L r).IsHomogeneous 1 := fun r hr => hL r (mem_insert_of_mem hr)
    have hlow : coeff d (∏ r ∈ s, (L r + C (c r))) = 0 := by
      refine coeff_eq_zero_of_totalDegree_lt ?_
      have : (∏ r ∈ s, (L r + C (c r))).totalDegree ≤ s.card := by
        refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun r hr => (totalDegree_add _ _).trans
          (max_le (hL' r hr).totalDegree_le (by simp))).trans ?_)
        simp
      rw [← Finsupp.degree_apply d, hd]
      omega
    rw [prod_insert ht, prod_insert ht, add_mul, coeff_add, coeff_C_mul, hlow, mul_zero,
      add_zero, coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    by_cases h1 : Finsupp.degree p.1 = 1
    · congr 1
      refine ih hL' _ ?_
      have := congrArg Finsupp.degree (mem_antidiagonal.1 hp)
      rw [map_add, hd, h1] at this
      omega
    · rw [(hL t (mem_insert_self t s)).coeff_eq_zero h1, zero_mul, zero_mul]

/-- The descending factorial as a product. -/
theorem choose_mul_factorial (a : ℚ) (m : ℕ) :
    Ring.choose a m * m.factorial = ∏ t ∈ range m, (a - t) := by
  rw [mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ,
      Polynomial.smeval_sub, Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast, pow_zero,
      nsmul_one]

open MvPolynomial in
/-- The finite difference of order `M` of `N ↦ ∏ b, C(p b + (h N) b, M b)` is the coefficient of
`z ^ M` in `∏ b, (h z) b ^ M b`. -/
theorem sum_difference_choose (h : Matrix S S ℚ) (p : S → ℚ) (M : S →₀ ℕ) :
    ∑ N ∈ Fintype.piFinset (fun b => range (M b + 1)),
        (∏ b, (-1 : ℚ) ^ (M b - N b) * (M b).choose (N b)) *
          ∏ b, Ring.choose (p b + ∑ a, h b a * (N a : ℚ)) (M b) =
      Matrix.symCoeff h M := by
  set s : Finset (Σ _ : S, ℕ) := univ.sigma fun b => range (M b) with hs
  set F : MvPolynomial S ℚ := ∏ t ∈ s, (h.toMvPolynomial t.1 + C (p t.1 - (t.2 : ℚ))) with hF
  obtain ⟨hdeg, hco⟩ := totalDegree_prod_linear_le_and_coeff s (fun t => h.toMvPolynomial t.1)
    (fun t => p t.1 - (t.2 : ℚ)) fun t _ => h.toMvPolynomial_isHomogeneous t.1
  have hcard : s.card = Finsupp.degree M := by simp [hs, Finsupp.degree_eq_sum]
  have hfac : (∏ b, ((M b).factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun b _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heval : ∀ N : S → ℕ, (∏ b, Ring.choose (p b + ∑ a, h b a * (N a : ℚ)) (M b)) *
      ∏ b, ((M b).factorial : ℚ) = eval (fun b => (N b : ℚ)) F := by
    intro N
    rw [← prod_mul_distrib, hF, map_prod, hs, prod_sigma]
    refine prod_congr rfl fun b _ => ?_
    rw [choose_mul_factorial]
    refine prod_congr rfl fun t _ => ?_
    rw [map_add, eval_C, Matrix.toMvPolynomial_eval_eq_apply]
    simp [Matrix.mulVec, dotProduct]
    ring
  refine mul_right_cancel₀ hfac ?_
  rw [sum_mul]
  simp only [mul_assoc, heval]
  rw [sum_difference_eval M F (hdeg.trans hcard.le), hco M hcard.symm, Matrix.symCoeff, hs,
    prod_sigma]
  simp [prod_const]

end Difference

section Inversion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {S : Type*} [Fintype S] [DecidableEq S]

/-- **The inversion of fermionic sums**, as a sum of coefficients of a substitution. -/
theorem sum_binomial_eq_sum_symCoeff {x : S → R} {n : ℕ} (hn : 0 < n) (hx : ∀ b, x b ^ n = 0)
    (u : S → Rˣ) (hu : ∀ b, (u b : R) = 1 - x b) (g : Matrix S S ℤ) (p : S → ℤ) :
    (∑ N ∈ Fintype.piFinset fun _ : S => range n,
        (∏ b, algebraMap ℚ R
            (Ring.choose (((p b + ∑ a, (N a : ℤ) * g a b + N b : ℤ)) : ℚ) (N b))) *
          ∏ a, (x a * ((∏ b, u b ^ g a b : Rˣ) : R)) ^ N a) * ((∏ b, u b ^ p b : Rˣ) : R) =
      ∑ M ∈ Fintype.piFinset fun _ : S => range n,
        (∏ b, x b ^ M b) * algebraMap ℚ R
          (Matrix.symCoeff ((g.transpose + 1).map fun z : ℤ => (z : ℚ))
            (Finsupp.equivFunOnFinite.symm M)) := by
  classical
  set box := Fintype.piFinset fun _ : S => range n with hbox
  set P : (S → ℕ) → S → ℤ := fun N b => p b + ∑ a, (N a : ℤ) * g a b with hP
  set T : (S → ℕ) → (S → ℕ) → R := fun N k => ∏ b,
    algebraMap ℚ R ((-1) ^ k b * Ring.choose (P N b : ℚ) (k b) *
      Ring.choose ((P N b + N b : ℤ) : ℚ) (N b)) * x b ^ (N b + k b) with hT
  -- each term is a sum over the exponents `k` of the binomial series
  have hterm : ∀ N : S → ℕ,
      ((∏ b, algebraMap ℚ R (Ring.choose ((P N b + N b : ℤ) : ℚ) (N b))) *
          ∏ a, (x a * ((∏ b, u b ^ g a b : Rˣ) : R)) ^ N a) * ((∏ b, u b ^ p b : Rˣ) : R) =
        ∑ k ∈ box, T N k := by
    intro N
    have hpow : (∏ a, (∏ b, u b ^ g a b) ^ N a) * ∏ b, u b ^ p b = ∏ b, u b ^ P N b := by
      simp only [← prod_pow]
      rw [prod_comm, ← prod_mul_distrib]
      refine prod_congr rfl fun b _ => ?_
      rw [hP, zpow_add, mul_comm (u b ^ p b), prod_congr rfl fun a _ =>
        show (u b ^ g a b) ^ N a = u b ^ ((N a : ℤ) * g a b) by
          rw [mul_comm, zpow_mul, zpow_natCast]]
      congr 1
      induction (univ : Finset S) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [prod_insert ha, sum_insert ha, zpow_add, ih]
    calc _ = (∏ b, algebraMap ℚ R (Ring.choose ((P N b + N b : ℤ) : ℚ) (N b)) * x b ^ N b) *
          (((∏ a, (∏ b, u b ^ g a b) ^ N a) * ∏ b, u b ^ p b : Rˣ) : R) := by
            simp only [mul_pow, prod_mul_distrib, Units.val_mul, Units.coe_prod,
              Units.val_pow_eq_pow_val]
            ring
      _ = ∏ b, algebraMap ℚ R (Ring.choose ((P N b + N b : ℤ) : ℚ) (N b)) * x b ^ N b *
            ∑ k ∈ range n, algebraMap ℚ R ((-1) ^ k * Ring.choose (P N b : ℚ) k) * x b ^ k := by
            rw [hpow, Units.coe_prod, ← prod_mul_distrib]
            exact prod_congr rfl fun b _ => by rw [unit_zpow_eq_sum hn (hx b) (u b) (hu b)]
      _ = ∑ k ∈ box, T N k := by
            simp only [mul_sum]
            rw [prod_univ_sum]
            refine sum_congr rfl fun k _ => prod_congr rfl fun b _ => ?_
            rw [pow_add, map_mul (algebraMap ℚ R) (_ * _)]
            ring
  rw [sum_mul, sum_congr rfl fun N _ => hterm N, ← sum_product']
  -- only the pairs with `N + k` in the box count
  rw [← sum_filter_of_ne (p := fun w => w.1 + w.2 ∈ box) fun w _ hw => ?_]
  rotate_left
  · by_contra hmem
    simp only [hbox, Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hmem
    obtain ⟨b, hb⟩ := hmem
    refine hw (prod_eq_zero (mem_univ b) ?_)
    rw [pow_eq_zero_of_le (show n ≤ w.1 b + w.2 b from hb) (hx b), mul_zero]
  -- collect the pairs with the same sum
  rw [show ∑ M ∈ box, _ = ∑ M ∈ box,
      ∑ N ∈ Fintype.piFinset (fun b => range (M b + 1)), T N (M - N) from
    sum_congr rfl fun M _ => ?_]
  · rw [sum_sigma']
    refine sum_nbij' (fun w => ⟨w.1 + w.2, w.1⟩) (fun w => (w.2, w.1 - w.2)) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter] at hw
      simp [hw.2, Fintype.mem_piFinset]
    · intro w hw
      simp only [mem_sigma, hbox, Fintype.mem_piFinset, mem_range] at hw
      simp only [mem_filter, mem_product, hbox, Fintype.mem_piFinset, mem_range, Pi.add_apply,
        Pi.sub_apply]
      exact ⟨⟨fun b => by have := hw.1 b; have := hw.2 b; omega,
        fun b => by have := hw.1 b; omega⟩, fun b => by have := hw.1 b; have := hw.2 b; omega⟩
    · intro w _
      exact Prod.ext rfl (funext fun b => by simp)
    · intro w hw
      simp only [mem_sigma, Fintype.mem_piFinset, mem_range] at hw
      refine Sigma.ext (funext fun b => ?_) (heq_of_eq rfl)
      have := hw.2 b
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    · intro w _
      exact congrArg (T w.1) (funext fun b => by simp)
  · have h := sum_difference_choose ((g.transpose + 1).map fun z : ℤ => (z : ℚ))
      (fun b => (p b : ℚ)) (Finsupp.equivFunOnFinite.symm M)
    rw [← h, map_sum, mul_sum]
    refine sum_congr rfl fun N hN => ?_
    simp only [Fintype.mem_piFinset, mem_range] at hN
    rw [map_mul, map_prod, map_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    have hle : N b ≤ M b := Nat.lt_succ_iff.1 (hN b)
    have hPN : ((p b : ℚ) + ∑ a, ((g.transpose + 1).map fun z : ℤ => (z : ℚ)) b a * (N a : ℚ)) =
        ((P N b + N b : ℤ) : ℚ) := by
      simp [hP, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, add_mul, sum_add_distrib,
        ite_mul, mul_comm (g _ b : ℚ)]
      ring
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Pi.sub_apply, hPN]
    rw [Nat.add_sub_cancel' hle, ← map_mul, mul_comm (x b ^ M b)]
    congr 2
    have hid := Ring.choose_smul_choose ((P N b + N b : ℤ) : ℚ) hle
    rw [nsmul_eq_mul, show ((P N b + N b : ℤ) : ℚ) - (N b : ℕ) = (P N b : ℚ) by push_cast; ring]
      at hid
    linear_combination (norm := ring_nf) (-1 : ℚ) ^ (M b - N b) * hid

/-- **The inversion of fermionic sums.** -/
theorem sum_binomial_mul_det {x : S → R} {n : ℕ} (hn : 0 < n) (hx : ∀ b, x b ^ n = 0)
    (u : S → Rˣ) (hu : ∀ b, (u b : R) = 1 - x b) (g : Matrix S S ℤ) (p : S → ℤ) :
    (∑ N ∈ Fintype.piFinset fun _ : S => range n,
        (∏ b, algebraMap ℚ R
            (Ring.choose (((p b + ∑ a, (N a : ℤ) * g a b + N b : ℤ)) : ℚ) (N b))) *
          ∏ a, (x a * ((∏ b, u b ^ g a b : Rˣ) : R)) ^ N a) * ((∏ b, u b ^ p b : Rˣ) : R) *
      Matrix.det (1 - Matrix.diagonal x * (g.transpose + 1).map fun z : ℤ => (z : R)) = 1 := by
  classical
  set h := (g.transpose + 1).map fun z : ℤ => (z : ℚ) with hh
  set B := Matrix.diagonal x * (g.transpose + 1).map fun z : ℤ => (z : R) with hB
  obtain ⟨K, hK⟩ : IsNilpotent (Ideal.span (Set.range x)) := by
    have hsup : Ideal.span (Set.range x) = ∑ b, Ideal.span {x b} := by
      rw [Ideal.sum_eq_sup, Finset.sup_eq_iSup, ← Set.iUnion_singleton_eq_range, Ideal.span_iUnion]
      simp
    rw [hsup]
    exact isNilpotent_sum fun b _ => ⟨n, by rw [Ideal.span_singleton_pow, hx b]; simp⟩
  have hBJ : ∀ i j, B i j ∈ Ideal.span (Set.range x) := fun i j => by
    rw [hB, Matrix.diagonal_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [sum_binomial_eq_sum_symCoeff hn hx u hu g p,
    ← Matrix.finsum_symCoeff_mul_det _ hK B hBJ]
  congr 1
  have hcoeff : ∀ M : S →₀ ℕ,
      Matrix.symCoeff B M = (∏ b, x b ^ M b) * algebraMap ℚ R (Matrix.symCoeff h M) := fun M => by
    rw [hB, Matrix.symCoeff_diagonal_mul, ← Matrix.symCoeff_map (algebraMap ℚ R) h M]
    congr 2
    ext i j
    simp [hh]
  rw [finsum_eq_sum_of_support_subset _
    (s := (Fintype.piFinset fun _ : S => range n).map
      Finsupp.equivFunOnFinite.symm.toEmbedding) fun M hM => ?_]
  · rw [sum_map]
    exact sum_congr rfl fun M _ => by simp [hcoeff, hh]
  · simp only [coe_map, Set.mem_image, mem_coe, Fintype.mem_piFinset, mem_range]
    refine ⟨M, fun b => ?_, Finsupp.equivFunOnFinite.symm_apply_apply M⟩
    by_contra! hb
    refine hM ?_
    rw [hcoeff, prod_eq_zero (mem_univ b) (pow_eq_zero_of_le (M₀ := R) hb (hx b)), zero_mul]

end Inversion

end Fermionic

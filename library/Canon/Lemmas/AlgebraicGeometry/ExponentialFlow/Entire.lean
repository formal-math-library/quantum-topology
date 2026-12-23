/-
Exponentially entire elements of an algebra with a derivation.
-/
import Canon.Lemmas.Analysis.MajorantSeries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Exponentially entire elements for a derivation

Let `A` be a commutative `ℂ`-algebra with generators `a`, `U` an `A`-algebra with a finite basis
`b` and `D` a derivation of `U` over `ℂ`.  An element `x` is exponentially entire if the
coordinates of the `D ^ n x` have polynomial lifts whose majorants at each radius are
`O(n! / R ^ n)` for every `R`; then `∑ n, t ^ n D ^ n x / n!` converges to a holomorphic element.

* `ExponentialFlow.IsExpEntire.mul`: products of such elements are exponentially entire.
* `ExponentialFlow.isExpEntire_of_triangular`: so is `x` with `D x = h x + p`, `h` a constant of
  `A` and `p` exponentially entire.
* `ExponentialFlow.isExpEntire_of_adjoin_eq_top`: so is everything, if the generators are.
* `ExponentialFlow.IsExpEntire.restrict`: the property descends to the coefficients.
-/

noncomputable section

open Finset Nat

namespace ExponentialFlow

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι] (a : ι → A)
variable {U : Type*} [Ring U] [Algebra A U] [Algebra ℂ U] [IsScalarTower ℂ A U]
  {J : Type*} [Fintype J] (b : Module.Basis J A U) (D : U →ₗ[ℂ] U)

/-- `x` is exponentially entire for `D`: for all radii, the coordinates of `D ^ n x` have lifts
with `R ^ n * majorant ρ = O(n!)`. -/
def IsExpEntire (x : U) : Prop :=
  ∀ ρ R : ℝ, 0 ≤ ρ → 0 ≤ R → ∃ (M : ℝ) (P : ℕ → J → MvPolynomial ι ℂ), ∀ n j,
    MvPolynomial.aeval a (P n j) = b.repr ((D^[n]) x) j ∧
      R ^ n * MvPolynomial.majorant ρ (P n j) ≤ M * n !

variable {a b D}

omit [Fintype ι] [IsScalarTower ℂ A U] [Fintype J] in
/-- Sums of exponentially entire elements are exponentially entire. -/
theorem IsExpEntire.add {x y : U} (hx : IsExpEntire a b D x) (hy : IsExpEntire a b D y) :
    IsExpEntire a b D (x + y) := by
  intro ρ R hρ hR
  obtain ⟨M, P, hP⟩ := hx ρ R hρ hR
  obtain ⟨N, Q, hQ⟩ := hy ρ R hρ hR
  refine ⟨M + N, fun n j => P n j + Q n j, fun n j => ⟨?_, ?_⟩⟩
  · simp [iterate_map_add, (hP n j).1, (hQ n j).1]
  · rw [add_mul]
    refine (mul_le_mul_of_nonneg_left (MvPolynomial.majorant_add_le hρ _ _) (by
      positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hP n j).2 (hQ n j).2

omit [Fintype ι] [Fintype J] in
/-- Scalar multiples of exponentially entire elements are exponentially entire. -/
theorem IsExpEntire.smul {x : U} (hx : IsExpEntire a b D x) (c : ℂ) :
    IsExpEntire a b D (c • x) := by
  intro ρ R hρ hR
  obtain ⟨M, P, hP⟩ := hx ρ R hρ hR
  refine ⟨‖c‖ * M, fun n j => c • P n j, fun n j => ⟨?_, ?_⟩⟩
  · have hc : (D^[n]) (c • x) = c • (D^[n]) x := Function.Commute.iterate_left
      (f := D) (g := fun y => c • y) (fun y => map_smul D c y) n x
    rw [map_smul, (hP n j).1, hc, ← IsScalarTower.algebraMap_smul A c ((D^[n]) x), map_smul,
      Finsupp.smul_apply, IsScalarTower.algebraMap_smul]
  · rw [MvPolynomial.majorant_smul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP n j).2 (norm_nonneg _)

omit [Fintype ι] [IsScalarTower ℂ A U] [Fintype J] in
/-- The image under `D` of an exponentially entire element is exponentially entire. -/
theorem IsExpEntire.map {x : U} (hx : IsExpEntire a b D x) : IsExpEntire a b D (D x) := by
  intro ρ R hρ hR
  obtain ⟨M, P, hP⟩ := hx ρ (2 * (R + 1)) hρ (by positivity)
  refine ⟨M, fun n j => P (n + 1) j, fun n j => ⟨?_, ?_⟩⟩
  · rw [(hP (n + 1) j).1, Function.iterate_succ_apply]
  · have h1 := (hP (n + 1) j).2
    have hm := MvPolynomial.majorant_nonneg hρ (P (n + 1) j)
    have hM : 0 ≤ M := by
      have h0 := (mul_nonneg (by positivity) (MvPolynomial.majorant_nonneg hρ _)).trans (hP 0 j).2
      simpa using h0
    have h2 : ((n + 1)! : ℝ) ≤ 2 ^ (n + 1) * n ! := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.lt_two_pow_self.le
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 ^ (n + 1) by positivity)
    calc (2 : ℝ) ^ (n + 1) * (R ^ n * MvPolynomial.majorant ρ (P (n + 1) j))
        ≤ 2 ^ (n + 1) * ((R + 1) ^ (n + 1) * MvPolynomial.majorant ρ (P (n + 1) j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ hR (by linarith) n).trans
              (pow_le_pow_right₀ (by linarith) n.le_succ)) hm) (by positivity)
      _ ≤ M * (n + 1)! := by rw [← mul_assoc, ← mul_pow]; exact h1
      _ ≤ M * (2 ^ (n + 1) * n !) := mul_le_mul_of_nonneg_left h2 hM
      _ = 2 ^ (n + 1) * (M * n !) := by ring

omit [Fintype ι] [IsScalarTower ℂ A U] in
/-- A constant of `D` is exponentially entire. -/
theorem isExpEntire_of_map_eq_zero (ha : Algebra.adjoin ℂ (Set.range a) = ⊤) {x : U}
    (hx : D x = 0) : IsExpEntire a b D x := by
  intro ρ R hρ hR
  have hsurj : ∀ f : A, ∃ P : MvPolynomial ι ℂ, MvPolynomial.aeval a P = f := fun f => by
    have h : f ∈ Algebra.adjoin ℂ (Set.range a) := ha ▸ Algebra.mem_top
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose σ hσ using hsurj
  refine ⟨∑ j, MvPolynomial.majorant ρ (σ (b.repr x j)),
    fun n j => if n = 0 then σ (b.repr x j) else 0, fun n j => ?_⟩
  cases n with
  | zero =>
    refine ⟨by simp [hσ], ?_⟩
    simp only [if_true, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact single_le_sum (f := fun j => MvPolynomial.majorant ρ (σ (b.repr x j)))
      (fun j _ => MvPolynomial.majorant_nonneg hρ _) (mem_univ j)
  | succ n =>
    refine ⟨by simp [Function.iterate_succ_apply, hx, iterate_map_zero], ?_⟩
    simp only [Nat.succ_ne_zero, if_false, MvPolynomial.majorant_zero, mul_zero]
    exact mul_nonneg (sum_nonneg fun j _ => MvPolynomial.majorant_nonneg hρ _) (Nat.cast_nonneg _)

omit [IsScalarTower ℂ A U] in
/-- The rule of Leibniz for iterates. -/
theorem iterate_leibniz (hD : ∀ x y, D (x * y) = D x * y + x * D y) (x y : U) (n : ℕ) :
    (D^[n]) (x * y) =
      ∑ k ∈ range (n + 1), (n.choose k : U) * ((D^[k]) x * (D^[n - k]) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      sum_choose_succ_mul (fun i j => (D^[i]) x * (D^[j]) y) n, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← nsmul_eq_mul, map_nsmul, hD, ← Function.iterate_succ_apply' D,
      ← Function.iterate_succ_apply' D, nsmul_eq_mul,
      Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_add, add_comm]

omit [Algebra ℂ A] [Algebra ℂ U] [IsScalarTower ℂ A U] in
/-- The coordinates of a product. -/
theorem repr_mul (x y : U) (j : J) :
    b.repr (x * y) j = ∑ p, ∑ q, b.repr x p * b.repr y q * b.repr (b p * b q) j := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc,
    mul_smul_comm, smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

omit [Fintype ι] [IsScalarTower ℂ A U] in
/-- **Products of exponentially entire elements are exponentially entire.** -/
theorem IsExpEntire.mul (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) {x y : U} (hx : IsExpEntire a b D x)
    (hy : IsExpEntire a b D y) : IsExpEntire a b D (x * y) := by
  intro ρ R hρ hR
  obtain ⟨M, P, hP⟩ := hx ρ (2 * R) hρ (by positivity)
  obtain ⟨N, Q, hQ⟩ := hy ρ (2 * R) hρ (by positivity)
  have hsurj : ∀ f : A, ∃ p : MvPolynomial ι ℂ, MvPolynomial.aeval a p = f := fun f => by
    have h : f ∈ Algebra.adjoin ℂ (Set.range a) := ha ▸ Algebra.mem_top
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose σ hσ using hsurj
  let S : J → J → J → ℝ := fun p q j => MvPolynomial.majorant ρ (σ (b.repr (b p * b q) j))
  refine ⟨∑ i, ∑ p, ∑ q, M * N * S p q i, fun n j => ∑ k ∈ range (n + 1),
    n.choose k • ∑ p, ∑ q, P k p * Q (n - k) q * σ (b.repr (b p * b q) j), fun n j => ⟨?_, ?_⟩⟩
  · rw [iterate_leibniz hD, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [map_nsmul, ← nsmul_eq_mul, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, repr_mul]
    simp only [map_sum, map_mul, (hP _ _).1, (hQ _ _).1, hσ]
  · rcases eq_or_lt_of_le hR with rfl | hR'
    · cases n with
      | zero =>
        simp only [zero_add, range_one, sum_singleton, Nat.choose_self, one_smul, pow_zero,
          one_mul, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
        refine ((MvPolynomial.majorant_sum_le hρ _ _).trans (sum_le_sum fun p _ =>
          (MvPolynomial.majorant_sum_le hρ _ _).trans (sum_le_sum fun q _ => ?_))).trans
          (single_le_sum (f := fun i => ∑ p, ∑ q, M * N * S p q i) (fun i _ => ?_) (mem_univ j))
        · refine (MvPolynomial.majorant_mul_le hρ _ _).trans (mul_le_mul_of_nonneg_right
            ((MvPolynomial.majorant_mul_le hρ _ _).trans ?_) (MvPolynomial.majorant_nonneg hρ _))
          have h1 := (hP 0 p).2
          have h2 := (hQ 0 q).2
          simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] at h1 h2
          exact mul_le_mul h1 h2 (MvPolynomial.majorant_nonneg hρ _)
            ((MvPolynomial.majorant_nonneg hρ _).trans h1)
        · refine sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (mul_nonneg ?_ ?_)
            (MvPolynomial.majorant_nonneg hρ _)
          · simpa using (MvPolynomial.majorant_nonneg hρ _).trans_eq (one_mul _).symm |>.trans
              (by simpa using (hP 0 j).2)
          · simpa using (MvPolynomial.majorant_nonneg hρ _).trans_eq (one_mul _).symm |>.trans
              (by simpa using (hQ 0 j).2)
      | succ n =>
        rw [zero_pow n.succ_ne_zero, zero_mul]
        refine mul_nonneg (sum_nonneg fun i _ => sum_nonneg fun p _ => sum_nonneg fun q _ =>
          mul_nonneg (mul_nonneg ?_ ?_) (MvPolynomial.majorant_nonneg hρ _)) (Nat.cast_nonneg _)
        · simpa using (mul_nonneg (by positivity) (MvPolynomial.majorant_nonneg hρ _)).trans
            (hP 0 j).2
        · simpa using (mul_nonneg (by positivity) (MvPolynomial.majorant_nonneg hρ _)).trans
            (hQ 0 j).2
    have hM : 0 ≤ M := by
      simpa using (mul_nonneg (by positivity) (MvPolynomial.majorant_nonneg hρ _)).trans (hP 0 j).2
    have hN : 0 ≤ N := by
      simpa using (mul_nonneg (by positivity) (MvPolynomial.majorant_nonneg hρ _)).trans (hQ 0 j).2
    have hS : ∀ p q i, 0 ≤ S p q i := fun p q i => MvPolynomial.majorant_nonneg hρ _
    have hj : ∑ p, ∑ q, M * N * S p q j ≤ ∑ i, ∑ p, ∑ q, M * N * S p q i :=
      single_le_sum (f := fun i => ∑ p, ∑ q, M * N * S p q i)
        (fun i _ => sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (mul_nonneg hM hN)
          (hS p q i)) (mem_univ j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))
    have hterm : ∀ k ∈ range (n + 1), R ^ n * MvPolynomial.majorant ρ
        (n.choose k • ∑ p, ∑ q, P k p * Q (n - k) q * σ (b.repr (b p * b q) j)) ≤
        (∑ p, ∑ q, M * N * S p q j) * n ! / 2 ^ n := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [← Nat.cast_smul_eq_nsmul ℂ, MvPolynomial.majorant_smul, Complex.norm_natCast]
      calc R ^ n * ((n.choose k : ℝ) * MvPolynomial.majorant ρ
            (∑ p, ∑ q, P k p * Q (n - k) q * σ (b.repr (b p * b q) j)))
          ≤ R ^ n * ((n.choose k : ℝ) * ∑ p, ∑ q,
              (M * k ! / (2 * R) ^ k) * (N * (n - k)! / (2 * R) ^ (n - k)) * S p q j) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
              (by positivity)
            refine (MvPolynomial.majorant_sum_le hρ _ _).trans (sum_le_sum fun p _ => ?_)
            refine (MvPolynomial.majorant_sum_le hρ _ _).trans (sum_le_sum fun q _ => ?_)
            refine (MvPolynomial.majorant_mul_le hρ _ _).trans (mul_le_mul_of_nonneg_right
              ((MvPolynomial.majorant_mul_le hρ _ _).trans ?_) (hS p q j))
            refine mul_le_mul ?_ ?_ (MvPolynomial.majorant_nonneg hρ _) (by positivity)
            · rw [le_div_iff₀ (by positivity), mul_comm]; exact (hP k p).2
            · rw [le_div_iff₀ (by positivity), mul_comm]; exact (hQ (n - k) q).2
        _ = (∑ p, ∑ q, M * N * S p q j) * n ! / 2 ^ n := by
            simp only [mul_sum, sum_mul, sum_div]
            refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
            have h1 : (2 * R) ^ n = (2 * R) ^ k * (2 * R) ^ (n - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hkn]
            have h2 : (n ! : ℝ) = n.choose k * k ! * (n - k)! := by
              exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
            have h3 : R ^ n = R ^ k * R ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
            have h4 : (2 : ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hkn]
            rw [h2, h3, h4, mul_pow, mul_pow]
            field_simp
    refine (mul_le_mul_of_nonneg_left (MvPolynomial.majorant_sum_le hρ _ _) (by
      positivity)).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm _ ((2 :
      ℝ) ^ n)]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sum_nonneg fun p _ => sum_nonneg fun q _ =>
      mul_nonneg (mul_nonneg hM hN) (hS p q j)) (Nat.cast_nonneg _))
    exact_mod_cast Nat.lt_two_pow_self

omit [Fintype ι] [IsScalarTower ℂ A U] in
/-- **The triangular step.**  If `D x = h x + p` with `h` a constant in `A` and `p` exponentially
entire, then `x` is exponentially entire. -/
theorem isExpEntire_of_triangular (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) {x p : U} {h : A}
    (hh : D (algebraMap A U h) = 0) (hx : D x = algebraMap A U h * x + p)
    (hp : IsExpEntire a b D p) : IsExpEntire a b D x := by
  intro ρ R hρ hR
  obtain ⟨M, P, hP⟩ := hp ρ (2 * (R + 1)) hρ (by positivity)
  have hsurj : ∀ f : A, ∃ p : MvPolynomial ι ℂ, MvPolynomial.aeval a p = f := fun f => by
    have h : f ∈ Algebra.adjoin ℂ (Set.range a) := ha ▸ Algebra.mem_top
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose σ hσ using hsurj
  have hpow : ∀ m y, D (h ^ m • y) = h ^ m • D y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro y
      rw [pow_succ, mul_smul, ih, Algebra.smul_def h y, hD, hh, zero_mul, zero_add,
        ← Algebra.smul_def, mul_smul]
  have hiter : ∀ n, (D^[n]) x = h ^ n • x + ∑ k ∈ range n, h ^ (n - 1 - k) • (D^[k]) p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_add, map_sum, hpow, hx, ← Algebra.smul_def,
        smul_add, smul_smul, ← pow_succ, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, one_smul, add_assoc]
      congr 1
      have h0 : ∑ k ∈ range (n + 1), h ^ (n - k) • (D^[k]) p =
          h ^ n • p + ∑ k ∈ range n, h ^ (n - 1 - k) • (D^[k + 1]) p := by
        rw [sum_range_succ', add_comm]
        congr 1
        exact sum_congr rfl fun k hk => by rw [show n - (k + 1) = n - 1 - k by omega]
      rw [sum_range_succ, Nat.sub_self, pow_zero, one_smul] at h0
      rw [h0]
      refine congrArg _ (sum_congr rfl fun k _ => ?_)
      rw [hpow, Function.iterate_succ_apply']
  set H := MvPolynomial.majorant ρ (σ h) with hH
  have hH0 : 0 ≤ H := MvPolynomial.majorant_nonneg hρ _
  let X := ∑ j, MvPolynomial.majorant ρ (σ (b.repr x j))
  refine ⟨(X + 2 * (R + 1) * |M|) * Real.exp ((R + 1) * H), fun n j => σ h ^ n * σ (b.repr x j) +
    ∑ k ∈ range n, σ h ^ (n - 1 - k) * P k j, fun n j => ⟨?_, ?_⟩⟩
  · rw [hiter]
    simp [hσ, (hP _ _).1, Finsupp.coe_finsetSum]
  · have hbound : R ^ n * MvPolynomial.majorant ρ (σ h ^ n * σ (b.repr x j) +
        ∑ k ∈ range n, σ h ^ (n - 1 - k) * P k j) ≤ (R + 1) ^ n * (H ^ n * X) +
          ∑ k ∈ range n, (R + 1) ^ n * (H ^ (n - 1 - k) *
            (|M| * k ! / (2 * (R + 1)) ^ k)) := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (le_add_of_nonneg_right
        zero_le_one) n)
        (MvPolynomial.majorant_nonneg hρ _)).trans ?_
      rw [← mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (MvPolynomial.majorant_add_le hρ _ _).trans (add_le_add ?_ ?_)
      · refine (MvPolynomial.majorant_mul_le hρ _ _).trans (mul_le_mul
          (MvPolynomial.majorant_pow_le hρ _ _) ?_ (MvPolynomial.majorant_nonneg hρ _)
          (by positivity))
        exact single_le_sum (f := fun j => MvPolynomial.majorant ρ (σ (b.repr x j)))
          (fun j _ => MvPolynomial.majorant_nonneg hρ _) (mem_univ j)
      · refine (MvPolynomial.majorant_sum_le hρ _ _).trans (sum_le_sum fun k _ => ?_)
        refine (MvPolynomial.majorant_mul_le hρ _ _).trans (mul_le_mul
          (MvPolynomial.majorant_pow_le hρ _ _) ?_ (MvPolynomial.majorant_nonneg hρ _)
          (by positivity))
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (hP k j).2.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Nat.cast_nonneg _))
    refine hbound.trans ?_
    have hexp : ∀ m : ℕ, ((R + 1) * H) ^ m ≤ Real.exp ((R + 1) * H) * m ! := fun m => by
      have h1 := Real.pow_div_factorial_le_exp ((R + 1) * H) (by positivity) m
      rwa [div_le_iff₀ (by positivity)] at h1
    set E := Real.exp ((R + 1) * H)
    have hfirst : (R + 1) ^ n * (H ^ n * X) ≤ X * E * n ! := by
      have hX : 0 ≤ X := sum_nonneg fun j _ => MvPolynomial.majorant_nonneg hρ _
      calc (R + 1) ^ n * (H ^ n * X) = ((R + 1) * H) ^ n * X := by rw [mul_pow, mul_assoc]
        _ ≤ E * n ! * X := mul_le_mul_of_nonneg_right (hexp n) hX
        _ = X * E * n ! := by ring
    have hrest : ∀ k ∈ range n, (R + 1) ^ n * (H ^ (n - 1 - k) *
        (|M| * k ! / (2 * (R + 1)) ^ k)) ≤ |M| * E * n ! * ((R + 1) / (2 ^ k * (R + 1))) *
          (R + 1) := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, n = k + m + 1 := ⟨n - 1 - k, by have := mem_range.1 hk; omega⟩
      rw [show k + m + 1 - 1 - k = m by omega]
      have hfac : (k ! : ℝ) * m ! ≤ (k + m + 1)! := by
        have h1 : k ! * m ! ∣ (k + m)! := Nat.factorial_mul_factorial_dvd_factorial_add k m
        have h2 := (Nat.le_of_dvd (Nat.factorial_pos _) h1).trans
          (Nat.factorial_le (Nat.le_succ (k + m)))
        exact_mod_cast h2
      calc (R + 1) ^ (k + m + 1) * (H ^ m * (|M| * k ! / (2 * (R + 1)) ^ k))
          = |M| * ((R + 1) / (2 ^ k * (R + 1))) * (R + 1) * (((R + 1) * H) ^ m * k !) := by
            simp only [mul_pow, pow_add, pow_one]
            field_simp
        _ ≤ |M| * ((R + 1) / (2 ^ k * (R + 1))) * (R + 1) * (E * (k ! * m !)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ((R + 1) * H) ^ m * k ! ≤ E * m ! * k ! :=
                  mul_le_mul_of_nonneg_right (hexp m) (Nat.cast_nonneg _)
              _ = E * (k ! * m !) := by ring
        _ ≤ |M| * ((R + 1) / (2 ^ k * (R + 1))) * (R + 1) * (E * (k + m + 1)!) := by gcongr
        _ = |M| * E * (k + m + 1)! * ((R + 1) / (2 ^ k * (R + 1))) * (R + 1) := by ring
    refine (add_le_add hfirst (sum_le_sum hrest)).trans ?_
    have hgeo : ∑ k ∈ range n, ((R + 1) / ((2 : ℝ) ^ k * (R + 1))) * (R + 1) ≤ 2 * (R + 1) := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) (sum_geometric_two_le n)
      rw [div_pow, one_pow]
      field_simp
    have hsplit : ∑ k ∈ range n, |M| * E * n ! * ((R + 1) / ((2 : ℝ) ^ k * (R + 1))) * (R + 1) ≤
        |M| * E * n ! * (2 * (R + 1)) := by
      calc _ = |M| * E * n ! *
            ∑ k ∈ range n, ((R + 1) / ((2 : ℝ) ^ k * (R + 1))) * (R + 1) := by
            rw [mul_sum]
            exact sum_congr rfl fun k _ => mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (by positivity)
    refine (add_le_add le_rfl hsplit).trans ?_
    have : 0 ≤ |M| * E * n ! := by positivity
    nlinarith

omit [Fintype ι] in
/-- If algebra generators are exponentially entire, every element is. -/
theorem isExpEntire_of_adjoin_eq_top (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) {s : Set U}
    (hs : Algebra.adjoin ℂ s = ⊤) (h : ∀ x ∈ s, IsExpEntire a b D x) (x : U) :
    IsExpEntire a b D x := by
  have hone : D 1 = 0 := by simpa using hD 1 1
  have hx : x ∈ Algebra.adjoin ℂ s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact (isExpEntire_of_map_eq_zero ha hone).smul r
  | add y z _ _ hy hz => exact hy.add hz
  | mul y z _ _ hy hz => exact hy.mul ha hD hz

omit [Algebra ℂ A] [Algebra ℂ U] [IsScalarTower ℂ A U] in
/-- The coordinates of one generate the unit ideal. -/
theorem exists_sum_mul_repr_one_eq_one [Nonempty J] :
    ∃ g : J → A, ∑ j, g j * b.repr 1 j = 1 := by
  by_contra hne
  have hI : Ideal.span (Set.range fun j => b.repr 1 j) ≠ ⊤ := fun h => by
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1
      ((Ideal.eq_top_iff_one _).1 h)
    exact hne ⟨g, hg⟩
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
  refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
  have hall : ∀ (x : U) (j : J), b.repr x j ∈ m := by
    intro x j
    rw [← one_mul x, repr_mul]
    exact sum_mem fun p _ => sum_mem fun q _ =>
      m.mul_mem_right _ (m.mul_mem_right _ (hle (Ideal.subset_span ⟨p, rfl⟩)))
  obtain ⟨j⟩ := ‹Nonempty J›
  simpa using hall (b j) j

omit [Fintype ι] [IsScalarTower ℂ A U] in
/-- Exponential entirety descends to the coefficient algebra. -/
theorem IsExpEntire.restrict [Nonempty J] (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    {δ : A →ₗ[ℂ] A} (hδ : ∀ f, D (algebraMap A U f) = algebraMap A U (δ f)) {f : A}
    (hf : IsExpEntire a b D (algebraMap A U f)) :
    IsExpEntire a (Module.Basis.singleton Unit A) δ f := by
  intro ρ R hρ hR
  obtain ⟨g, hg⟩ := exists_sum_mul_repr_one_eq_one (b := b)
  obtain ⟨M, P, hP⟩ := hf ρ R hρ hR
  have hsurj : ∀ f : A, ∃ p : MvPolynomial ι ℂ, MvPolynomial.aeval a p = f := fun f => by
    have h : f ∈ Algebra.adjoin ℂ (Set.range a) := ha ▸ Algebra.mem_top
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose σ hσ using hsurj
  have hiter : ∀ n, (D^[n]) (algebraMap A U f) = algebraMap A U ((δ^[n]) f) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hδ, Function.iterate_succ_apply']
  refine ⟨(∑ j, MvPolynomial.majorant ρ (σ (g j))) * M,
    fun n _ => ∑ j, σ (g j) * P n j, fun n _ => ⟨?_, ?_⟩⟩
  · simp only [map_sum, map_mul, hσ, (hP n _).1, hiter]
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.singleton_repr]
    calc ∑ j, g j * ((δ^[n]) f * b.repr 1 j) = (δ^[n]) f * ∑ j, g j * b.repr 1 j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hg, mul_one]
  · refine (mul_le_mul_of_nonneg_left (MvPolynomial.majorant_sum_le hρ _ _) (by
    positivity)).trans ?_
    rw [mul_sum, sum_mul, sum_mul]
    refine sum_le_sum fun j _ => ?_
    calc R ^ n * MvPolynomial.majorant ρ (σ (g j) * P n j)
        ≤ R ^ n * (MvPolynomial.majorant ρ (σ (g j)) * MvPolynomial.majorant ρ (P n j)) :=
          mul_le_mul_of_nonneg_left (MvPolynomial.majorant_mul_le hρ _ _) (by positivity)
      _ = MvPolynomial.majorant ρ (σ (g j)) * (R ^ n * MvPolynomial.majorant ρ (P n j)) := by ring
      _ ≤ MvPolynomial.majorant ρ (σ (g j)) * (M * n !) :=
          mul_le_mul_of_nonneg_left (hP n j).2 (MvPolynomial.majorant_nonneg hρ _)
      _ = MvPolynomial.majorant ρ (σ (g j)) * M * n ! := by ring

end ExponentialFlow

end

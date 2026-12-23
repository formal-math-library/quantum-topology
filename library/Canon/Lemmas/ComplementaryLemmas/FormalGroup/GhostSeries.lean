import Canon.Lemmas.ComplementaryLemmas.FormalGroup.OneVariable
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Series supported in the powers of `q`

The series `Σ uⁿ xₙ t^{qⁿ}` satisfies the functional equation `g(t) - u σ_* g(t^q) ∈ A[[t]]` if and
only if the elements `uⁿ⁺¹ (xₙ₊₁ - σ(xₙ))` lie in `A`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {K : Type*} [CommRing K] {τ : Type*} [Unique τ]

/-- The series `Σ uⁿ xₙ t^{qⁿ}` in one variable. -/
def ghostSeries (τ : Type*) [Unique τ] (u : K) (q : ℕ) (x : ℕ → K) : MvPowerSeries τ K := fun n ↦
  if q ^ Nat.log q (n default) = n default then
    u ^ Nat.log q (n default) * x (Nat.log q (n default)) else 0

/-- The coefficients of `Σ uⁿ xₙ t^{qⁿ}`. -/
theorem coeff_ghostSeries (u : K) (q : ℕ) (x : ℕ → K) (n : τ →₀ ℕ) :
    coeff n (ghostSeries τ u q x) = if q ^ Nat.log q (n default) = n default then
      u ^ Nat.log q (n default) * x (Nat.log q (n default)) else 0 := rfl

/-- The coefficient of `t^{qⁿ}` in `Σ uⁿ xₙ t^{qⁿ}`. -/
theorem coeff_ghostSeries_pow (u : K) {q : ℕ} (hq : 1 < q) (x : ℕ → K) {n : τ →₀ ℕ} {k : ℕ}
    (hn : n default = q ^ k) : coeff n (ghostSeries τ u q x) = u ^ k * x k := by
  rw [coeff_ghostSeries, hn, Nat.log_pow hq, if_pos rfl]

/-- The coefficients of `Σ uⁿ xₙ t^{qⁿ}` at the exponents that are not powers of `q`. -/
theorem coeff_ghostSeries_of_ne (u : K) {q : ℕ} (x : ℕ → K) {n : τ →₀ ℕ}
    (hn : ∀ k, n default ≠ q ^ k) : coeff n (ghostSeries τ u q x) = 0 :=
  if_neg fun h ↦ hn _ h.symm

/-- `Σ uⁿ xₙ t^{qⁿ}` has no constant term. -/
theorem constantCoeff_ghostSeries (u : K) {q : ℕ} (hq : q ≠ 0) (x : ℕ → K) :
    constantCoeff (ghostSeries τ u q x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_ghostSeries_of_ne u x fun k ↦ (pow_ne_zero k hq).symm

/-- The functional equation of `Σ uⁿ xₙ t^{qⁿ}`. -/
theorem isOfType_ghostSeries {A : Type*} [CommRing A] [Algebra A K] {D : FunctionalEquationData A K}
    {ι : Type*} [Fintype ι] [Unique ι] {u : K} (hu : D.σ u = u) {x : ℕ → K}
    (h0 : x 0 ∈ (algebraMap A K).range)
    (h : ∀ n, u ^ (n + 1) * (x (n + 1) - D.σ (x n)) ∈ (algebraMap A K).range) :
    IsOfType D (singleType u) fun _ : ι ↦ ghostSeries τ u D.q x := by
  have hc := constantCoeff_ghostSeries (τ := τ) u (q_ne_zero D) x
  refine ⟨fun _ ↦ hc, fun j n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [map_zero, remainder, range_zero, sum_empty, sub_zero, coeff_zero_eq_constantCoeff_apply, hc]
    exact zero_mem _
  rw [coeff_remainder_singleType _ fun h ↦ hn ((Finsupp.degree_eq_zero_iff n).1 h)]
  have htw (m : τ →₀ ℕ) : coeff (D.q • m) (twist D τ 1 (ghostSeries τ u D.q x)) =
      D.σ (coeff m (ghostSeries τ u D.q x)) := by
    have := coeff_twist_smul D 1 (ghostSeries τ u D.q x) m
    rwa [pow_one, pow_one] at this
  by_cases hk : ∃ k, n default = D.q ^ k
  · obtain ⟨k, hk⟩ := hk
    rw [coeff_ghostSeries_pow u (one_lt_q D) x hk]
    cases k with
    | zero =>
      rw [coeff_twist_of_not_dvd D 1 _ fun h ↦ ?_, mul_zero, sub_zero, pow_zero, one_mul]
      · exact h0
      · have := h default
        rw [hk, pow_zero, pow_one, Nat.dvd_one] at this
        exact (one_lt_q D).ne' this
    | succ k =>
      obtain ⟨m, rfl⟩ : ∃ m, n = D.q • m := ⟨Finsupp.single default (D.q ^ k), by
        rw [Finsupp.smul_single, smul_eq_mul, ← pow_succ', ← hk]
        exact Finsupp.unique_single n⟩
      rw [Finsupp.smul_apply, smul_eq_mul, pow_succ', Nat.mul_left_cancel_iff
        (Nat.pos_of_ne_zero (q_ne_zero D))] at hk
      rw [htw, coeff_ghostSeries_pow u (one_lt_q D) x hk, map_mul, map_pow, hu, ← mul_assoc,
        ← pow_succ', ← mul_sub]
      exact h k
  · push Not at hk
    rw [coeff_ghostSeries_of_ne u x hk, zero_sub]
    refine neg_mem ?_
    by_cases hd : ∀ l, D.q ^ 1 ∣ n l
    · obtain ⟨m, rfl⟩ := exists_smul_eq hd
      rw [pow_one] at hk ⊢
      rw [htw, coeff_ghostSeries_of_ne u x fun k hm ↦ hk (k + 1) ?_, map_zero, mul_zero]
      · exact zero_mem _
      · rw [Finsupp.smul_apply, hm, smul_eq_mul, pow_succ']
    · rw [coeff_twist_of_not_dvd D 1 _ hd, mul_zero]
      exact zero_mem _

/-- `Σ uⁿ xₙ t^{qⁿ}` under a map of rings. -/
theorem map_ghostSeries {L : Type*} [CommRing L] (φ : K →+* L) (u : K) (q : ℕ) (x : ℕ → K) :
    MvPowerSeries.map φ (ghostSeries τ u q x) = ghostSeries τ (φ u) q fun n ↦ φ (x n) :=
  MvPowerSeries.ext fun n ↦ by
    rw [coeff_map, coeff_ghostSeries, coeff_ghostSeries, apply_ite φ, map_mul, map_pow, map_zero]

/-- `Σ uⁿ (a xₙ + yₙ) t^{qⁿ} = a Σ uⁿ xₙ t^{qⁿ} + Σ uⁿ yₙ t^{qⁿ}`. -/
theorem ghostSeries_smul_add (u : K) (q : ℕ) (a : K) (x y : ℕ → K) :
    ghostSeries τ u q (fun n ↦ a * x n + y n) = a • ghostSeries τ u q x + ghostSeries τ u q y :=
  MvPowerSeries.ext fun n ↦ by
    rw [map_add, coeff_smul, coeff_ghostSeries, coeff_ghostSeries, coeff_ghostSeries]
    split_ifs <;> ring

section PowerSeries

variable {u v : K} {q : ℕ} (hq : 1 < q) (x : ℕ → K)

/-- The coefficient of `tⁿ` in `Σ uⁿ xₙ t^{qⁿ}`. -/
theorem coeff_ghostSeries' (n : ℕ) : PowerSeries.coeff n (ghostSeries Unit u q x) =
    if q ^ Nat.log q n = n then u ^ Nat.log q n * x (Nat.log q n) else 0 := by
  refine (coeff_ghostSeries u q x _).trans ?_
  rw [show (Finsupp.single () n) default = n from Finsupp.single_eq_same ..]

/-- `Σ uⁿ xₙ (bt)^{qⁿ}`. -/
theorem rescale_ghostSeries (b : K) : PowerSeries.rescale b (ghostSeries Unit u q x) =
    ghostSeries Unit u q fun n ↦ b ^ q ^ n * x n := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, coeff_ghostSeries', coeff_ghostSeries']
  split_ifs with h
  · rw [h, mul_left_comm]
  · rw [mul_zero]

/-- `q n` is a power of `q` exactly when `n` is. -/
theorem pow_log_mul_eq_iff {q : ℕ} (hq : 1 < q) (n : ℕ) :
    q ^ Nat.log q (q * n) = q * n ↔ q ^ Nat.log q n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero]
  · rw [mul_comm, Nat.log_mul_base hq hn, pow_succ, Nat.mul_left_inj (by omega)]

/-- The logarithm of `q n` for a power `n` of `q`. -/
theorem log_mul_of_pow_log_eq {q : ℕ} (hq : 1 < q) {n : ℕ} (hn : q ^ Nat.log q n = n) :
    Nat.log q (q * n) = Nat.log q n + 1 := by
  rw [mul_comm, Nat.log_mul_base hq]
  rintro rfl
  exact pow_ne_zero _ (by omega) hn

include hq in
/-- `Σ uⁿ xₙ (t^q)^{qⁿ}`. -/
theorem expand_ghostSeries (huv : u * v = 1) : PowerSeries.expand q (by omega)
    (ghostSeries Unit u q x) = ghostSeries Unit u q fun n ↦ if n = 0 then 0 else v * x (n - 1) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_expand, coeff_ghostSeries' _ n]
  split_ifs with hd h h' h h'
  · rw [h', pow_zero] at h
    rw [← h, Nat.dvd_one] at hd
    omega
  · obtain ⟨m, rfl⟩ := hd
    rw [pow_log_mul_eq_iff hq] at h
    rw [Nat.mul_div_cancel_left _ (by omega), coeff_ghostSeries', if_pos h,
      log_mul_of_pow_log_eq hq h, Nat.add_sub_cancel, pow_succ]
    linear_combination -(u ^ Nat.log q m * x (Nat.log q m)) * huv
  · obtain ⟨m, rfl⟩ := hd
    rw [pow_log_mul_eq_iff hq] at h
    rw [Nat.mul_div_cancel_left _ (by omega), coeff_ghostSeries', if_neg h]
  · rw [mul_zero]
  · refine absurd ?_ hd
    rw [← h]
    exact dvd_pow_self _ h'
  · rfl

include hq in
/-- The series with the coefficients `v x_{qn}`. -/
theorem mul_coeff_ghostSeries (huv : u * v = 1) :
    (PowerSeries.mk fun n ↦ v * PowerSeries.coeff (q * n) (ghostSeries Unit u q x)) =
      ghostSeries Unit u q fun n ↦ x (n + 1) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_ghostSeries', coeff_ghostSeries', if_congr
    (pow_log_mul_eq_iff hq n) rfl rfl]
  split_ifs with h
  · rw [log_mul_of_pow_log_eq hq h, pow_succ]
    linear_combination (u ^ Nat.log q n * x (Nat.log q n + 1)) * huv
  · rw [mul_zero]

end PowerSeries

end ComplementaryLemmas.FunctionalEquation

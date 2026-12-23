/-
Asymptotic expansions of the exponent.
-/
import Canon.Lemmas.ColoredJones.AllOrderExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Expansions of the exponent

In the generalised volume conjecture the expansion of the coloured Jones polynomials stands in the
exponent, `f N ∼ a N exp (∑_χ j_χ (h N)^χ)`.  This is the expansion of
`ColoredJones.HasAllOrderExpansion` for the exponential of the power series `∑_χ j_χ X^χ`.

## Main results

* `ColoredJones.HasAllOrderExpansion.mul`: expansions multiply.
* `ColoredJones.HasAllOrderExpansion.subst`: an expansion may be put into a function that has an
  expansion at `0`.
* `ColoredJones.exists_hasAllOrderExpansion`: every series with bounded coefficients is the
  expansion of some numbers.
* `ColoredJones.hasAllOrderExpansion_exp_iff`: expansions of the exponent.
-/

open Asymptotics Filter Topology
open PowerSeries (coeff constantCoeff derivative trunc)

namespace ColoredJones

variable {f g a b h : ℕ → ℂ} {S T j : ℕ → PowerSeries ℂ}

/-! ### Products -/

/-- Products of series with bounded coefficients have bounded coefficients. -/
theorem isBigO_coeff_mul (hS : ∀ χ, (fun N => coeff χ (S N)) =O[atTop] fun _ => (1 : ℂ))
    (hT : ∀ χ, (fun N => coeff χ (T N)) =O[atTop] fun _ => (1 : ℂ)) (χ : ℕ) :
    (fun N => coeff χ (S N * T N)) =O[atTop] fun _ => (1 : ℂ) := by
  simp only [PowerSeries.coeff_mul]
  exact .fun_sum fun p _ => by simpa only [one_mul] using (hS p.1).mul (hT p.2)

/-- The partial sums of an expansion are bounded. -/
theorem isBigO_partialSum (hh : Tendsto h atTop (𝓝 0))
    (hS : ∀ χ, (fun N => coeff χ (S N)) =O[atTop] fun _ => (1 : ℂ)) (M : ℕ) :
    (fun N => ∑ χ ∈ Finset.range M, coeff χ (S N) * h N ^ χ) =O[atTop] fun _ => (1 : ℂ) :=
  .fun_sum fun χ _ => by simpa only [one_pow, one_mul] using (hS χ).mul ((hh.isBigO_one ℂ).pow χ)

/-- The partial sums of a product of series are the products of the partial sums, up to the next
order. -/
theorem isBigO_partialSum_mul (hh : Tendsto h atTop (𝓝 0))
    (hS : ∀ χ, (fun N => coeff χ (S N)) =O[atTop] fun _ => (1 : ℂ))
    (hT : ∀ χ, (fun N => coeff χ (T N)) =O[atTop] fun _ => (1 : ℂ)) (M : ℕ) :
    (fun N => (∑ χ ∈ Finset.range M, coeff χ (S N) * h N ^ χ) *
        (∑ χ ∈ Finset.range M, coeff χ (T N) * h N ^ χ) -
        ∑ χ ∈ Finset.range M, coeff χ (S N * T N) * h N ^ χ) =O[atTop]
      fun N => h N ^ M := by
  have htr (R : ℕ → PowerSeries ℂ)
      (hR : ∀ χ, (fun N => coeff χ (R N)) =O[atTop] fun _ => (1 : ℂ)) (χ : ℕ) :
      (fun N => coeff χ (trunc M (R N) : PowerSeries ℂ)) =O[atTop] fun _ => (1 : ℂ) := by
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs
    · exact hR χ
    · exact isBigO_zero _ _
  have hdeg (R : PowerSeries ℂ) : (trunc M R).natDegree ≤ M := by
    cases M with
    | zero => simp
    | succ M => exact (PowerSeries.natDegree_trunc_lt R M).le
  have key (N : ℕ) : (∑ χ ∈ Finset.range M, coeff χ (S N) * h N ^ χ) *
        (∑ χ ∈ Finset.range M, coeff χ (T N) * h N ^ χ) -
        ∑ χ ∈ Finset.range M, coeff χ (S N * T N) * h N ^ χ =
      ∑ i ∈ Finset.range (M + 1), coeff (M + i)
        ((trunc M (S N) : PowerSeries ℂ) * (trunc M (T N) : PowerSeries ℂ)) * h N ^ (M + i) := by
    have e (R : PowerSeries ℂ) :
        ∑ χ ∈ Finset.range M, coeff χ R * h N ^ χ = (trunc M R).eval (h N) := by
      simpa using (PowerSeries.eval₂_trunc_eq_sum_range (h N) (RingHom.id ℂ) M R).symm
    rw [e (S N), e (T N), ← Polynomial.eval_mul, Polynomial.eval_eq_sum_range' (n := M + (M + 1))
      (by have := Polynomial.natDegree_mul_le (p := trunc M (S N)) (q := trunc M (T N))
          have := hdeg (S N)
          have := hdeg (T N)
          omega), Finset.sum_range_add, sub_eq_iff_eq_add']
    simp only [← Polynomial.coeff_coe, Polynomial.coe_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc (S N) (T N) (Finset.mem_range.1 hi)]
  simp only [key]
  refine .fun_sum fun i _ => ?_
  simpa only [pow_add, one_pow, one_mul, mul_one] using
    (isBigO_coeff_mul (htr S hS) (htr T hT) (M + i)).mul
      ((isBigO_refl (fun N => h N ^ M) atTop).mul ((hh.isBigO_one ℂ).pow i))

/-- **Expansions multiply**: a product has the product prefactor and the product series. -/
theorem HasAllOrderExpansion.mul (hf : HasAllOrderExpansion f a h S)
    (hg : HasAllOrderExpansion g b h T) :
    HasAllOrderExpansion (fun N => f N * g N) (fun N => a N * b N) h fun N => S N * T N := by
  rw [hasAllOrderExpansion_iff_isBigO] at hf hg ⊢
  obtain ⟨hh, hS, hf⟩ := hf
  obtain ⟨-, hT, hg⟩ := hg
  refine ⟨hh, isBigO_coeff_mul hS hT, fun M => ?_⟩
  have h1 : (fun N => h N ^ (M + 1)) =O[atTop] fun _ => (1 : ℂ) := by
    simpa only [one_pow] using (hh.isBigO_one ℂ).pow (M + 1)
  have hb : g =O[atTop] b := by
    have := ((hg M).trans ((isBigO_refl b atTop).mul h1)).add
      ((isBigO_refl b atTop).mul (isBigO_partialSum hh hT (M + 1)))
    simpa using this
  have e₁ := (hf M).mul hb
  have e₂ := ((isBigO_refl a atTop).mul (isBigO_partialSum hh hS (M + 1))).mul (hg M)
  have e₃ := ((isBigO_refl a atTop).mul (isBigO_refl b atTop)).mul
    (isBigO_partialSum_mul hh hS hT (M + 1))
  refine (((e₁.congr_right fun N => ?_).add (e₂.congr_right fun N => ?_)).add e₃).congr_left
    fun N => ?_ <;> ring

/-- The powers of what has an expansion have the powers of the series. -/
theorem HasAllOrderExpansion.pow (hg : HasAllOrderExpansion g (fun _ => 1) h T) (k : ℕ) :
    HasAllOrderExpansion (fun N => g N ^ k) (fun _ => 1) h fun N => T N ^ k := by
  induction k with
  | zero =>
    refine hasAllOrderExpansion_iff_isBigO.2 ⟨hg.1, fun χ => ?_, fun M => ?_⟩
    · simp only [pow_zero]
      exact isBigO_const_const _ one_ne_zero _
    · refine (isBigO_zero _ _).congr_left fun N => ?_
      simp [PowerSeries.coeff_one]
  | succ k ih => simpa only [pow_succ, one_mul] using ih.mul hg

/-! ### Functions of expansions -/

/-- The first coefficients of a series in a series without constant term. -/
theorem coeff_subst_eq_sum {φ t : PowerSeries ℂ} (ht : constantCoeff t = 0) {χ M : ℕ}
    (hχ : χ < M) :
    coeff χ (φ.subst t) = ∑ k ∈ Finset.range M, coeff k φ * coeff χ (t ^ k) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ht)]
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  by_contra hkM
  refine hk ?_
  have h0 : coeff χ (t ^ k) = 0 :=
    PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 ht) k) χ
      (hχ.trans_le (by simpa using hkM))
  simp [h0]

/-- What has an expansion without constant term is at most a multiple of `h`. -/
theorem HasAllOrderExpansion.isBigO (hg : HasAllOrderExpansion g (fun _ => 1) h j)
    (hj : ∀ N, constantCoeff (j N) = 0) : g =O[atTop] h := by
  simpa [hj] using (hasAllOrderExpansion_iff_isBigO.1 hg).2.2 0

/-- **An expansion may be put into a function that has an expansion at `0`.** -/
theorem HasAllOrderExpansion.subst {F : ℂ → ℂ} {φ : PowerSeries ℂ}
    (hF : ∀ M, (fun x => F x - ∑ k ∈ Finset.range M, coeff k φ * x ^ k) =O[𝓝 0] fun x => x ^ M)
    (hg : HasAllOrderExpansion g (fun _ => 1) h j) (hj : ∀ N, constantCoeff (j N) = 0) :
    HasAllOrderExpansion (fun N => F (g N)) (fun _ => 1) h fun N => φ.subst (j N) := by
  have hpow (k : ℕ) := hasAllOrderExpansion_iff_isBigO.1 (hg.pow k)
  refine hasAllOrderExpansion_iff_isBigO.2 ⟨hg.1, fun χ => ?_, fun M => ?_⟩
  · simp only [coeff_subst_eq_sum (hj _) (Nat.lt_succ_self χ)]
    exact .fun_sum fun k _ => ((hpow k).2.1 χ).const_mul_left _
  · have h1 := hg.isBigO hj
    have h2 := ((hF (M + 1)).comp_tendsto (h1.trans_tendsto hg.1)).trans (h1.pow (M + 1))
    have h3 : (fun N => ∑ k ∈ Finset.range (M + 1), coeff k φ * (g N ^ k -
        1 * ∑ χ ∈ Finset.range (M + 1), coeff χ (j N ^ k) * h N ^ χ)) =O[atTop]
          fun N => 1 * h N ^ (M + 1) :=
      .fun_sum fun k _ => ((hpow k).2.2 M).const_mul_left _
    simp only [one_mul] at h3 ⊢
    refine (h2.add h3).congr_left fun N => ?_
    have e : ∑ χ ∈ Finset.range (M + 1), coeff χ (φ.subst (j N)) * h N ^ χ =
        ∑ k ∈ Finset.range (M + 1), coeff k φ *
          ∑ χ ∈ Finset.range (M + 1), coeff χ (j N ^ k) * h N ^ χ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [coeff_subst_eq_sum (hj N) (Finset.mem_range.1 hχ), Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, e]
    ring

/-! ### Existence -/

/-- **Every series with bounded coefficients is the expansion of some numbers.** -/
theorem exists_hasAllOrderExpansion (hh : Tendsto h atTop (𝓝 0))
    (hS : ∀ χ, (fun N => coeff χ (S N)) =O[atTop] fun _ => (1 : ℂ)) :
    ∃ g, HasAllOrderExpansion g (fun _ => 1) h S := by
  set c : ℕ → ℕ → ℂ := fun N χ => coeff χ (S N) * h N ^ χ with hc
  set t : ℕ → ℕ → ℂ := fun N χ =>
    if ‖coeff χ (S N)‖ * ‖h N‖ ≤ (1 / 2) ^ χ then c N χ else 0 with ht
  have hsmall (χ : ℕ) : ∀ᶠ N in atTop, ‖coeff χ (S N)‖ * ‖h N‖ ≤ (1 / 2) ^ χ := by
    have h1 : (fun N => coeff χ (S N) * h N) =o[atTop] fun _ => (1 : ℂ) := by
      simpa only [one_mul] using (hS χ).mul_isLittleO ((isLittleO_one_iff ℂ).2 hh)
    simpa only [norm_mul] using ((isLittleO_one_iff ℂ).1 h1).norm.eventually_le_const
      (u := (1 / 2) ^ χ) (by simp)
  have hweak (M : ℕ) : (fun N => (∑' χ, t N χ) - 1 * ∑ χ ∈ Finset.range (M + 1), c N χ) =O[atTop]
      fun N => (1 : ℂ) * h N ^ M := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [(Filter.eventually_all_finset (Finset.range (M + 1))).2 fun χ _ => hsmall χ,
      hh.norm.eventually_le_const (u := 1) (by simp)] with N hN h1
    have hb (χ : ℕ) : ‖t N (χ + (M + 1))‖ ≤ (1 / 2) ^ χ * ‖h N‖ ^ M := by
      simp only [ht, hc]
      split_ifs with hs
      · calc ‖coeff (χ + (M + 1)) (S N) * h N ^ (χ + (M + 1))‖ =
              ‖coeff (χ + (M + 1)) (S N)‖ * ‖h N‖ * (‖h N‖ ^ χ * ‖h N‖ ^ M) := by
              rw [norm_mul, norm_pow]; ring
          _ ≤ (1 / 2) ^ (χ + (M + 1)) * (1 * ‖h N‖ ^ M) := by
              gcongr
              exact pow_le_one₀ (norm_nonneg _) h1
          _ ≤ _ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (Nat.le_add_right _ _)) (by positivity)
      · simp only [norm_zero]
        positivity
    have hsum := hasSum_geometric_two.mul_right (‖h N‖ ^ M)
    have hsm : Summable (t N) :=
      (summable_nat_add_iff (M + 1)).1 (.of_norm_bounded hsum.summable hb)
    have e : ∑ χ ∈ Finset.range (M + 1), t N χ = ∑ χ ∈ Finset.range (M + 1), c N χ :=
      Finset.sum_congr rfl fun χ hχ => if_pos (hN χ hχ)
    rw [← hsm.sum_add_tsum_nat_add (M + 1), e, one_mul, add_sub_cancel_left, one_mul, norm_pow]
    exact tsum_of_norm_bounded hsum hb
  refine ⟨fun N => ∑' χ, t N χ, hasAllOrderExpansion_iff_isBigO.2 ⟨hh, hS, fun M => ?_⟩⟩
  have h1 := (hS (M + 1)).mul (isBigO_refl (fun N => h N ^ (M + 1)) atTop)
  simp only [one_mul] at h1 hweak ⊢
  refine ((hweak (M + 1)).add h1).congr_left fun N => ?_
  simp only [hc, Finset.sum_range_succ _ (M + 1)]
  ring

/-! ### The exponent -/

/-- If the exponential of a series has bounded coefficients, so has the series. -/
theorem isBigO_coeff_of_exp (hj : ∀ N, constantCoeff (j N) = 0)
    (hS : ∀ χ, (fun N => coeff χ ((PowerSeries.exp ℂ).subst (j N))) =O[atTop] fun _ => (1 : ℂ))
    (χ : ℕ) :
    (fun N => coeff χ (j N)) =O[atTop] fun _ => (1 : ℂ) := by
  have hd (n N : ℕ) : coeff n (derivative ℂ (j N)) =
      coeff n (derivative ℂ ((PowerSeries.exp ℂ).subst (j N))) -
        ∑ p ∈ Finset.antidiagonal n, coeff p.1 ((PowerSeries.exp ℂ).subst (j N) - 1) *
          coeff p.2 (derivative ℂ (j N)) := by
    rw [← PowerSeries.coeff_mul, ← map_sub,
      PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (hj N)),
      PowerSeries.derivative_exp]
    congr 1
    ring
  have key (n : ℕ) : (fun N => coeff n (derivative ℂ (j N))) =O[atTop] fun _ => (1 : ℂ) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine IsBigO.congr_left (.sub ?_ (.fun_sum fun p hp => ?_)) fun N => (hd n N).symm
      · simp only [PowerSeries.coeff_derivative]
        simpa only [mul_comm] using (hS (n + 1)).const_mul_left ((n : ℂ) + 1)
      · obtain hp0 | hp0 := Nat.eq_zero_or_pos p.1
        · refine (isBigO_zero _ _).congr_left fun N => ?_
          rw [hp0, map_sub, coeff_subst_eq_sum (hj N) Nat.one_pos]
          simp
        · have h1 : (fun N => coeff p.1 ((PowerSeries.exp ℂ).subst (j N) - 1)) =O[atTop]
              fun _ => (1 : ℂ) := by
            simp only [map_sub]
            exact (hS p.1).sub (isBigO_const_const _ one_ne_zero _)
          have hn := Finset.mem_antidiagonal.1 hp
          simpa only [one_mul] using h1.mul (ih p.2 (by omega))
  cases χ with
  | zero => exact (isBigO_zero _ _).congr_left fun N => by simp [hj]
  | succ n =>
    refine ((key n).const_mul_left ((n : ℂ) + 1)⁻¹).congr_left fun N => ?_
    rw [PowerSeries.coeff_derivative, mul_comm, mul_assoc, mul_inv_cancel₀, mul_one]
    exact Nat.cast_add_one_ne_zero n

/-- **Expansions of the exponent.**  The numbers `f N` have the expansion
`f N ∼ a N exp (∑_χ j N χ (h N)^χ)` to all orders, the sum being over `χ ≥ 1`, exactly if they are
`a N exp (g N)` for numbers `g N` with the expansion `g N ∼ ∑_χ j N χ (h N)^χ`. -/
theorem hasAllOrderExpansion_exp_iff (hj : ∀ N, constantCoeff (j N) = 0) :
    HasAllOrderExpansion f a h (fun N => (PowerSeries.exp ℂ).subst (j N)) ↔
      ∃ g : ℕ → ℂ, (∀ᶠ N in atTop, f N = a N * Complex.exp (g N)) ∧
        HasAllOrderExpansion g (fun _ => 1) h j := by
  have hF (M : ℕ) : (fun x => Complex.exp x -
      ∑ k ∈ Finset.range M, coeff k (PowerSeries.exp ℂ) * x ^ k) =O[𝓝 0] fun x => x ^ M :=
    (Complex.exp_sub_sum_range_isBigO_pow M).congr_left fun x => by simp [div_eq_inv_mul]
  constructor
  · intro hf
    obtain ⟨hh, hS, hf⟩ := hasAllOrderExpansion_iff_isBigO.1 hf
    obtain ⟨G, hG⟩ := exists_hasAllOrderExpansion hh (isBigO_coeff_of_exp hj hS)
    have hexp := (hasAllOrderExpansion_iff_isBigO.1 (hG.subst hF hj)).2.2
    have hdiff (M : ℕ) : (fun N => f N - a N * Complex.exp (G N)) =O[atTop]
        fun N => a N * h N ^ (M + 1) := by
      have h1 := (isBigO_refl a atTop).mul (hexp M)
      simp only [one_mul] at h1
      exact ((hf M).sub h1).congr_left fun N => by ring
    -- `ε` is the relative error of `a N * exp (G N)`
    set ε : ℕ → ℂ := fun N => (f N - a N * Complex.exp (G N)) * (a N * Complex.exp (G N))⁻¹
    have hG0 : Tendsto G atTop (𝓝 0) := (hG.isBigO hj).trans_tendsto hh
    have hε (M : ℕ) : ε =O[atTop] fun N => h N ^ (M + 1) := by
      have h1 : (fun N => a N * (a N * Complex.exp (G N))⁻¹) =O[atTop] fun _ => (1 : ℂ) := by
        refine IsBigO.trans (isBigO_of_le _ fun N => ?_)
          ((Complex.continuous_exp.tendsto _).comp hG0.neg |>.isBigO_one ℂ)
        obtain h0 | h0 := eq_or_ne (a N) 0
        · simp [h0]
        · rw [mul_inv, mul_inv_cancel_left₀ h0, Function.comp_apply, Complex.exp_neg]
      have h2 := (hdiff M).mul (isBigO_refl (fun N => (a N * Complex.exp (G N))⁻¹) atTop)
      refine h2.trans ?_
      simpa only [one_mul, mul_right_comm] using h1.mul (isBigO_refl (fun N => h N ^ (M + 1)) atTop)
    have hε0 : Tendsto ε atTop (𝓝 0) := (hε 0).trans_tendsto (by simpa using hh)
    have hε1 := hε0.norm.eventually_le_const (u := 1 / 2) (by simp)
    refine ⟨fun N => G N + Complex.log (1 + ε N), ?_, ?_⟩
    · obtain ⟨C, hC⟩ := (hdiff 0).bound
      filter_upwards [hC, hε1] with N hN h1
      have hne : 1 + ε N ≠ 0 := fun h0 => by
        have : ε N = -1 := by linear_combination h0
        rw [this] at h1
        norm_num at h1
      rw [Complex.exp_add, Complex.exp_log hne]
      obtain h0 | h0 := eq_or_ne (a N) 0
      · simpa [h0] using hN
      · have := Complex.exp_ne_zero (G N)
        simp only [ε]
        field_simp
        ring
    · refine hasAllOrderExpansion_iff_isBigO.2 ⟨hh, isBigO_coeff_of_exp hj hS, fun M => ?_⟩
      have h1 : (fun N => Complex.log (1 + ε N)) =O[atTop] ε :=
        IsBigO.of_bound (3 / 2) (hε1.mono fun N hN => Complex.norm_log_one_add_half_le_self hN)
      have h2 := (hasAllOrderExpansion_iff_isBigO.1 hG).2.2 M
      simp only [one_mul] at h2 ⊢
      exact (h2.add (h1.trans (hε M))).congr_left fun N => by ring
  · rintro ⟨g, hfg, hg⟩
    obtain ⟨hh, hS, he⟩ := hasAllOrderExpansion_iff_isBigO.1 (hg.subst hF hj)
    refine hasAllOrderExpansion_iff_isBigO.2 ⟨hh, hS, fun M => ?_⟩
    refine ((isBigO_refl a atTop).mul (he M)).congr' ?_ (.of_forall fun N => by ring)
    filter_upwards [hfg] with N hN
    rw [hN]
    ring

end ColoredJones

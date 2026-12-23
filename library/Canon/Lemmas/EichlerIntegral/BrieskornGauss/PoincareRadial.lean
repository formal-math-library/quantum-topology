/-
Radial limits of the false theta series of the Poincaré sphere at every root of unity.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.PoincareSum
import Canon.Lemmas.EichlerIntegral.GaussianLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Radial limits at the roots of unity

Let `χ` be the signs of period `60` and `A q = ∑ χ n q^((n²-1)/120)`.  For a root of unity `ζ` of
order `r`, with any primitive `120 r`-th root `ρ` over it, `A (ζ e^(-t))` is
`e^(t/120) ρ⁻¹ ∑ χ n ρ^(n²) e^(-t n²/120)`, so it tends to the value at `0` found in `PoincareSum`.

* `EichlerIntegral.exists_isPrimitiveRoot_pow_eq`: the root `ρ`;
* `EichlerIntegral.tendsto_poincareFalseTheta`: the radial limit is `2 (1 - W ζ)`.
-/

open Filter Topology Finset

namespace EichlerIntegral

/-- Over every complex root of unity lies a primitive root of unity of `k` times its order. -/
theorem exists_isPrimitiveRoot_pow_eq {ζ : ℂ} (hζ : IsOfFinOrder ζ) {k : ℕ} (hk : 0 < k) :
    ∃ ρ : ℂ, IsPrimitiveRoot ρ (k * orderOf ζ) ∧ ρ ^ k = ζ := by
  have hr := orderOf_pos_iff.2 hζ
  have hprim := IsPrimitiveRoot.orderOf ζ
  generalize orderOf ζ = r at hr hprim ⊢
  have : NeZero r := ⟨hr.ne'⟩
  have : NeZero (k * r) := ⟨(Nat.mul_pos hk hr).ne'⟩
  have hρ₀ := Complex.isPrimitiveRoot_exp (k * r) (Nat.mul_pos hk hr).ne'
  generalize Complex.exp (2 * Real.pi * Complex.I / (k * r : ℕ)) = ρ₀ at hρ₀
  have hζ₀ : IsPrimitiveRoot (ρ₀ ^ k) r := hρ₀.pow (Nat.mul_pos hk hr) rfl
  obtain ⟨i, -, hi, hiζ⟩ := hζ₀.isPrimitiveRoot_iff.1 hprim
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (dvd_mul_left r k) (ZMod.unitOfCoprime i hi)
  refine ⟨ρ₀ ^ (v : ZMod (k * r)).val,
    hρ₀.pow_of_coprime _ (ZMod.val_coe_unit_coprime v), ?_⟩
  have h : (((v : ZMod (k * r)).val : ℕ) : ZMod r) = (i : ZMod r) := by
    rw [← ZMod.cast_eq_val, ← ZMod.unitsMap_val (dvd_mul_left r k) v, hv,
      ZMod.coe_unitOfCoprime]
  rw [← hiζ, ← pow_mul, mul_comm, pow_mul]
  rw [← pow_mod_orderOf, ← pow_mod_orderOf (ρ₀ ^ k) i, ← hζ₀.eq_orderOf,
    (ZMod.natCast_eq_natCast_iff' _ _ _).1 h]

/-- The signs are supported on `n² ≡ 1 (mod 120)`. -/
theorem sq_mod_of_poincareSign_ne_zero {R : Type*} [Zero R] [One R] [Neg R] {n : ℕ}
    (h : poincareSign R n ≠ 0) : n ^ 2 % 120 = 1 := by
  rw [poincareSign] at h
  rw [show n ^ 2 = (n % 60) ^ 2 + 120 * (n % 60 * (n / 60) + 30 * (n / 60) ^ 2) by
    conv_lhs => rw [← Nat.mod_add_div n 60]
    ring, Nat.add_mul_mod_self_left]
  by_cases h1 : n % 60 = 1 ∨ n % 60 = 11 ∨ n % 60 = 19 ∨ n % 60 = 29
  · rcases h1 with h1 | h1 | h1 | h1 <;> simp [h1]
  by_cases h2 : n % 60 = 31 ∨ n % 60 = 41 ∨ n % 60 = 49 ∨ n % 60 = 59
  · rcases h2 with h2 | h2 | h2 | h2 <;> simp [h2]
  simp [h1, h2] at h

/-- The signs are odd. -/
theorem poincareSign_sub {R : Type*} [SubtractionMonoid R] [One R] {n m : ℕ}
    (h : 60 ∣ n + m) : poincareSign R n = -poincareSign R m := by
  obtain ⟨c, hc⟩ := h
  simp only [poincareSign]
  split_ifs <;> first | omega | simp

/-- **The radial limit of the false theta series of the Poincaré sphere.** -/
theorem tendsto_poincareFalseTheta {ζ : ℂ} (hζ : IsOfFinOrder ζ) :
    Tendsto (fun t : ℝ =>
        ∑' n : ℕ, poincareSign ℂ n * (ζ * Complex.exp (-(t : ℂ))) ^ ((n ^ 2 - 1) / 120))
      (𝓝[>] 0) (𝓝 (2 * (1 - (-ζ * ∑ n ∈ range (orderOf ζ),
        ζ ^ n * ∏ j ∈ Icc (n + 1) (2 * n + 1), (1 - ζ ^ j))))) := by
  obtain ⟨ρ, hρ, hρζ⟩ := exists_isPrimitiveRoot_pow_eq hζ (k := 120) (by norm_num)
  have hr := orderOf_pos_iff.2 hζ
  have hval := mul_two_mul_one_sub_poincareSum hρ hr
  rw [hρζ] at hval
  have hρ0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  generalize orderOf ζ = r at hρ hr hval ⊢
  set u : ℕ → ℂ := fun n => poincareSign ℂ n * ρ ^ ((n : ℤ) ^ 2) with hu
  set L := 60 * r with hL
  have hL0 : 0 < L := by omega
  have hper : Function.Periodic u L := fun n => by
    simp only [hu]
    congr 1
    · simp only [poincareSign, hL, Nat.add_mul_mod_self_left]
    · exact zpow_eq_of_dvd_sub hρ (by omega) ⟨n + 30 * r, by simp only [hL]; push_cast; ring⟩
  have h0 : ∑ j ∈ range L, u j = 0 := by
    have hrefl : ∀ n ∈ range L, u (L - 1 - n) = -u (n + 1) := fun n hn => by
      have hn' := mem_range.1 hn
      simp only [hu]
      rw [poincareSign_sub (R := ℂ) (m := n + 1) ⟨r, by omega⟩, neg_mul, zpow_eq_of_dvd_sub hρ
        (by omega) (x := ((L - 1 - n : ℕ) : ℤ) ^ 2) (y := ((n + 1 : ℕ) : ℤ) ^ 2)
        ⟨30 * r - (n + 1), by
          rw [show ((L - 1 - n : ℕ) : ℤ) = (L : ℤ) - (n + 1) by omega]
          simp only [hL]; push_cast; ring⟩]
    have h1 := sum_range_reflect u L
    rw [sum_congr rfl hrefl, sum_neg_distrib] at h1
    have hu0 : u 0 = 0 := by simp [hu, poincareSign]
    have h2 : ∑ n ∈ range L, u (n + 1) = ∑ n ∈ range L, u n := by
      have e1 := sum_range_succ' u L
      rw [sum_range_succ, show u L = u 0 by simpa using hper 0, hu0, add_zero, add_zero] at e1
      exact e1.symm
    rw [h2] at h1
    linear_combination (-1 / 2 : ℂ) * h1
  have hlim : Tendsto (fun t : ℝ => ∑' n : ℕ, u n * Complex.exp (-(((t / 120 : ℝ)) : ℂ) * (n : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (-(∑ n ∈ range L, (n : ℂ) * u n) / L)) := by
    refine tendsto_tsum_mul_exp_sq hL0 hper h0 one_pos
      (((by fun_prop : Continuous fun t : ℝ => (((t / 120 : ℝ)) : ℂ)).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t / 120 := div_pos ht (by norm_num)
    rw [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h.le, one_mul]
    exact ⟨h, le_rfl⟩
  have hpre : Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) / 120) * ρ⁻¹) (𝓝[>] 0) (𝓝 (1 * ρ⁻¹)) :=
    (((by fun_prop : Continuous fun t : ℝ => Complex.exp ((t : ℂ) / 120)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds).mul_const _
  have hlimit := hpre.mul hlim
  rw [← hval, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hL0.ne'), one_mul, ← mul_assoc,
    show ρ⁻¹ * (2 * ρ) = 2 by field_simp] at hlimit
  refine hlimit.congr fun t => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne (poincareSign ℂ n) 0 with h | h
  · simp [hu, h]
  have hm := sq_mod_of_poincareSign_ne_zero h
  obtain ⟨m, hm'⟩ : ∃ m, n ^ 2 = 120 * m + 1 := ⟨n ^ 2 / 120, by omega⟩
  have hn : ((n : ℂ) ^ 2) = 120 * (m : ℂ) + 1 := by exact_mod_cast hm'
  have hρn : ρ ^ ((n : ℤ) ^ 2) = ζ ^ m * ρ := by
    rw [← hρζ, ← pow_mul, ← pow_succ, ← hm', ← zpow_natCast ρ (n ^ 2), Nat.cast_pow]
  rw [show (n ^ 2 - 1) / 120 = m by omega, mul_pow, ← Complex.exp_nat_mul]
  simp only [hu]
  rw [hρn, hn]
  have e : Complex.exp ((t : ℂ) / 120) *
      Complex.exp (-(((t / 120 : ℝ)) : ℂ) * (120 * (m : ℂ) + 1)) =
        Complex.exp ((m : ℂ) * -(t : ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [← e]
  field_simp

end EichlerIntegral

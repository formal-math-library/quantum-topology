import Canon.Lemmas.EichlerIntegral.GaussianLimit
import Canon.Lemmas.EichlerIntegral.InversionRelation
import Canon.Lemmas.EichlerIntegral.TorusMeanZero

/-!
# Limits of the series at rational points

Let `M` be even and let `u² = 1` modulo `2M`. The functions `ψ` with `ψ(u n) = -ψ(n)` and parity
`(-1) ^ (j + 1)` have mean zero against every phase `exp (π i n² x / M)`, so their series has a
limit at every rational point along paths in cones, and these limits satisfy an inversion relation
up to functions analytic on `ℝ ∖ {0}`.

## Main results

* `EichlerIntegral.space`
* `EichlerIntegral.tendsto_series_radialValue`
* `EichlerIntegral.exists_analyticAt_radialValue_inversion`
-/

noncomputable section

open Complex Filter Topology Set

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {j : ℕ} {u : ℤ} {ψ : ZMod M → ℂ}

/-- The functions of parity `(-1) ^ (j + 1)` changed in sign by multiplication by `u`. -/
def space (M j : ℕ) (u : ℤ) : Submodule ℂ (ZMod M → ℂ) where
  carrier := {ψ | (∀ r, ψ (-r) = (-1) ^ (j + 1) * ψ r) ∧ ∀ r, ψ (u * r) = -ψ r}
  add_mem' {a b} ha hb := ⟨fun r => by simp only [Pi.add_apply, ha.1 r, hb.1 r]; ring,
    fun r => by simp only [Pi.add_apply, ha.2 r, hb.2 r]; ring⟩
  zero_mem' := ⟨fun r => by simp, fun r => by simp⟩
  smul_mem' c a ha := ⟨fun r => by simp only [Pi.smul_apply, smul_eq_mul, ha.1 r]; ring,
    fun r => by simp only [Pi.smul_apply, smul_eq_mul, ha.2 r]; ring⟩

omit [NeZero M] in
/-- Functions in the space vanish at zero. -/
theorem apply_zero_of_mem (h : ψ ∈ space M j u) : ψ 0 = 0 := by
  have := h.2 0
  rw [mul_zero] at this
  linear_combination this / 2

omit [NeZero M] in
/-- The multiplier squares to one modulo the period. -/
theorem mul_self_eq_one (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) : (u : ZMod M) * u = 1 := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 ((dvd_mul_left (M : ℤ) 2).trans hu)
  push_cast at this
  linear_combination this

/-- Functions in the space have mean zero. -/
theorem sum_eq_zero_of_mem (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (h : ψ ∈ space M j u) :
    ∑ r, ψ r = 0 := by
  have key : ∑ r, ψ r = -∑ r, ψ r := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij' (fun r _ => (u : ZMod M) * r) (fun r _ => (u : ZMod M) * r)
      (fun r _ => Finset.mem_univ _) (fun r _ => Finset.mem_univ _)
      (fun r _ => by rw [← mul_assoc, mul_self_eq_one hu, one_mul])
      (fun r _ => by rw [← mul_assoc, mul_self_eq_one hu, one_mul])
      (fun r _ => by rw [h.2, neg_neg])
  linear_combination key / 2

omit [NeZero M] in
/-- A square root of `1` modulo `2M` lifts to a multiple of `2M`. -/
theorem exists_lift_sq_one (hM : Even M) (hM0 : 0 < M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) {q : ℕ}
    (hq : 0 < q) : ∃ v : ℤ, (M : ℤ) ∣ v - u ∧ (2 * (q * M) : ℤ) ∣ v ^ 2 - 1 := by
  obtain ⟨P, rfl⟩ := hM
  have hP0 : 0 < P := by omega
  obtain ⟨h, rfl⟩ : Odd u := by
    rcases Int.even_or_odd u with ⟨w, rfl⟩ | h
    · exfalso
      have h2 : (2 : ℤ) ∣ (w + w) ^ 2 - 1 := (dvd_mul_right _ _).trans hu
      rw [show (w + w) ^ 2 - 1 = 2 * (2 * w ^ 2) - 1 by ring] at h2
      omega
    · exact h
  have hPh : (P : ℤ) ∣ h * (h + 1) := by
    have : (4 * P : ℤ) ∣ 4 * (h * (h + 1)) := by
      refine (dvd_of_eq ?_).trans (hu.trans (dvd_of_eq ?_)) <;> push_cast <;> ring
    exact (Int.mul_dvd_mul_iff_left four_ne_zero).1 this
  set n := (h % P).toNat with hn
  have hnh : (P : ℤ) ∣ h - n := by
    rw [hn, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hP0.ne'))]
    exact Int.dvd_self_sub_emod
  have hPn : P ∣ n * (n + 1) := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [show (n : ℤ) * (n + 1) = h * (h + 1) - (h - n) * (h + n + 1) by ring]
    exact dvd_sub hPh (dvd_mul_of_dvd_left hnh _)
  set A := Nat.gcd P n with hA
  obtain ⟨B, hB⟩ := Nat.gcd_dvd_left P n
  have hA0 : 0 < A := Nat.gcd_pos_of_pos_left _ hP0
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_right P n
  rw [← hA] at hB ha
  have hBa : Nat.Coprime B a := by
    have h1 : Nat.gcd (A * B) (A * a) = A := by rw [← hB, ← ha]
    rw [Nat.gcd_mul_left] at h1
    exact mul_left_cancel₀ hA0.ne' (h1.trans (mul_one A).symm)
  have hBn : B ∣ n + 1 := by
    refine hBa.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hA0).1 ?_)
    rwa [← hB, ← mul_assoc, ← ha]
  have hAB : Nat.Coprime A B := by
    refine Nat.Coprime.coprime_dvd_left (Dvd.intro a ha.symm) ?_
    exact Nat.Coprime.coprime_dvd_right hBn (by simp)
  have hQ0 : 0 < q * P := Nat.mul_pos hq hP0
  obtain ⟨A', B', hQ, hc, hB'A, hA'⟩ := exists_coprime_split A hA0 hQ0
  have hAA' : A ∣ A' := hB'A.symm.dvd_of_dvd_mul_right
    (hQ ▸ dvd_mul_of_dvd_right (Dvd.intro B hB.symm) q)
  have hBB' : B ∣ B' := (hA' B hAB.symm).symm.dvd_of_dvd_mul_left
    (hQ ▸ dvd_mul_of_dvd_right (Dvd.intro_left A hB.symm) q)
  obtain ⟨x, y, hxy⟩ := Nat.Coprime.isCoprime hc
  -- `g` is `0` modulo `A'` and `-1` modulo `B'`
  set g : ℤ := -(x * A') with hg
  refine ⟨2 * g + 1, ?_, ?_⟩
  · have hAg : (A : ℤ) ∣ g - h := by
      have h1 : (A : ℤ) ∣ g := (Int.natCast_dvd_natCast.2 hAA').trans ⟨-x, by rw [hg]; ring⟩
      have h2 : (A : ℤ) ∣ h := by
        rw [show h = (n : ℤ) + (h - n) by ring]
        exact dvd_add (Int.natCast_dvd_natCast.2 (Dvd.intro a ha.symm))
          ((Int.natCast_dvd_natCast.2 (Dvd.intro B hB.symm)).trans hnh)
      exact dvd_sub h1 h2
    have hBg : (B : ℤ) ∣ g - h := by
      have h1 : (B : ℤ) ∣ g + 1 := (Int.natCast_dvd_natCast.2 hBB').trans
        ⟨y, by rw [hg]; linear_combination -hxy⟩
      have h2 : (B : ℤ) ∣ h + 1 := by
        rw [show h + 1 = ((n + 1 : ℕ) : ℤ) + (h - n) by push_cast; ring]
        exact dvd_add (Int.natCast_dvd_natCast.2 hBn)
          ((Int.natCast_dvd_natCast.2 (Dvd.intro_left A hB.symm)).trans hnh)
      rw [show g - h = (g + 1) - (h + 1) by ring]
      exact dvd_sub h1 h2
    have := (Nat.Coprime.isCoprime hAB).mul_dvd hAg hBg
    rw [← Nat.cast_mul, ← hB] at this
    rw [show 2 * g + 1 - (2 * h + 1) = 2 * (g - h) by ring]
    push_cast
    rw [← two_mul]
    exact mul_dvd_mul_left 2 this
  · have hAB' : ((A' : ℤ) * B') ∣ g * (g + 1) :=
      mul_dvd_mul ⟨-x, by rw [hg]; ring⟩ ⟨y, by rw [hg]; linear_combination -hxy⟩
    rw [← Nat.cast_mul, ← hQ] at hAB'
    refine (dvd_of_eq ?_).trans ((mul_dvd_mul_left (4 : ℤ) hAB').trans (dvd_of_eq (by ring)))
    push_cast
    ring

/-- The phase `exp (π i n² p / L)` depends on `n²` modulo `2L` only. -/
theorem exp_sq_phase_eq {L : ℕ} (hL : 0 < L) (p a b : ℤ) (h : (2 * L : ℤ) ∣ a ^ 2 - b ^ 2) :
    cexp (Real.pi * I * (a : ℂ) ^ 2 * p / L) = cexp (Real.pi * I * (b : ℂ) ^ 2 * p / L) := by
  obtain ⟨k, hk⟩ := h
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨k * p, ?_⟩
  have hk' : (a : ℂ) ^ 2 = (b : ℂ) ^ 2 + 2 * L * k := by
    have := congr_arg (fun z : ℤ => (z : ℂ)) hk
    push_cast at this
    linear_combination this
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  rw [hk']
  push_cast
  field_simp

/-- The sum of `ψ(n) exp (π i n² p / (q M))` over a period vanishes. -/
theorem sum_twist_eq_zero (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (h : ψ ∈ space M j u)
    (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∑ n ∈ Finset.range (q * M),
      ψ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * p / (q * M : ℕ)) = 0 := by
  obtain ⟨v, hvu, hv2⟩ := exists_lift_sq_one hM (NeZero.pos M) hu hq
  set L := q * M with hL
  have hL0 : 0 < L := Nat.mul_pos hq (NeZero.pos M)
  have : NeZero L := ⟨hL0.ne'⟩
  have hLe : Even L := hM.mul_left q
  let φ : ZMod L → ℂ := fun r => ψ (r.val : ZMod M) *
    cexp (Real.pi * I * (r.val : ℂ) ^ 2 * p / L)
  have hML : M ∣ L := Dvd.intro_left q rfl
  have hφ : ∀ n : ℤ, φ (n : ZMod L) = ψ (n : ZMod M) *
      cexp (Real.pi * I * (n : ℂ) ^ 2 * p / L) := by
    intro n
    obtain ⟨k, hk⟩ : (L : ℤ) ∣ ((n : ZMod L).val : ℤ) - n := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 ?_
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
    simp only [φ]
    congr 1
    · congr 1
      have : (((n : ZMod L).val : ℤ) : ZMod M) = (n : ZMod M) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2
          (((Int.natCast_dvd_natCast.2 hML).trans ⟨k, hk⟩).neg_right.trans (dvd_of_eq (by ring)))
      exact_mod_cast this
    · have := exp_sq_phase_eq hL0 p ((n : ZMod L).val : ℤ) n ?_
      · exact_mod_cast this
      · obtain ⟨m, hm⟩ := hLe
        refine ⟨k * (n + m * k), ?_⟩
        have hm' : (L : ℤ) = m + m := by exact_mod_cast hm
        rw [show ((n : ZMod L).val : ℤ) = n + L * k by linear_combination hk, hm']
        ring
  have hsum : ∑ n ∈ Finset.range L,
      ψ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * p / L) = ∑ r : ZMod L, φ r :=
    Finset.sum_bij' (fun n _ => (n : ZMod L)) (fun r _ => r.val)
      (fun n _ => Finset.mem_univ _) (fun r _ => Finset.mem_range.2 (ZMod.val_lt r))
      (fun n hn => ZMod.val_cast_of_lt (Finset.mem_range.1 hn))
      (fun r _ => ZMod.natCast_zmod_val r) (fun n _ => by simpa using (hφ n).symm)
  rw [hsum]
  have hvv : (v : ZMod L) * v = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).2 ((dvd_mul_left (L : ℤ) 2).trans
      ((dvd_of_eq (by simp [hL])).trans hv2))
    push_cast at this
    linear_combination this
  have hflip : ∀ r : ZMod L, φ ((v : ZMod L) * r) = -φ r := by
    intro r
    have h1 := hφ (v * r.val)
    have h2 := hφ (r.val : ℤ)
    push_cast at h1 h2
    rw [ZMod.natCast_zmod_val] at h1 h2
    rw [h1, h2]
    have hv' : (v : ZMod M) = u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2
      (by rw [← dvd_neg, neg_sub]; exact hvu)
    rw [hv', h.2, neg_mul]
    congr 2
    have := exp_sq_phase_eq hL0 p (v * r.val) (r.val : ℤ) ?_
    · push_cast at this
      exact this
    · refine (dvd_of_eq (by simp [hL])).trans ((hv2.mul_right ((r.val : ℤ) ^ 2)).trans
        (dvd_of_eq (by ring)))
  have key : ∑ r, φ r = -∑ r, φ r := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij' (fun r _ => (v : ZMod L) * r) (fun r _ => (v : ZMod L) * r)
      (fun r _ => Finset.mem_univ _) (fun r _ => Finset.mem_univ _)
      (fun r _ => by rw [← mul_assoc, hvv, one_mul])
      (fun r _ => by rw [← mul_assoc, hvv, one_mul])
      (fun r _ => by rw [hflip, neg_neg])
  linear_combination key / 2

/-- The limit of the series at a rational point along the vertical. -/
def radialValue (j : ℕ) (ψ : ZMod M → ℂ) (x : ℚ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => series j ψ ((x : ℂ) + t * I)

/-- The series has a limit at every rational point along paths in cones. -/
theorem exists_tendsto_series (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    (h : ψ ∈ space M j u) (x : ℚ) : ∃ L : ℂ, ∀ {ι : Type} (l : Filter ι) (τ : ι → ℂ),
      Tendsto τ l (𝓝 (x : ℂ)) → (∀ᶠ i in l, 0 < (τ i).im ∧ ‖τ i - x‖ ≤ 2 * (τ i).im) →
        Tendsto (fun i => series j ψ (τ i)) l (𝓝 L) := by
  have hπ := Real.pi_pos
  set p : ℤ := x.num
  set q : ℕ := x.den with hq
  have hq0 : 0 < q := x.den_pos
  set a : ℕ → ℂ := fun n => ψ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * p / (q * M : ℕ)) with ha
  have hL0 : 0 < q * M := Nat.mul_pos hq0 (NeZero.pos M)
  have hper : Function.Periodic a (q * M) := fun n => by
    simp only [ha]
    congr 1
    · rw [Nat.cast_add]
      simp
    · have := exp_sq_phase_eq hL0 p ((n + q * M : ℕ) : ℤ) (n : ℤ) ?_
      · exact_mod_cast this
      · obtain ⟨m, hm⟩ := hM.mul_left q
        refine ⟨n + m, ?_⟩
        have hm' : ((q * M : ℕ) : ℤ) = m + m := by exact_mod_cast hm
        rw [Nat.cast_add, hm']
        ring
  have hkey : ∀ τ : ℂ, series j ψ τ = ∑' n : ℕ, a n * ((n : ℂ) ^ j *
      cexp (-(-(Real.pi * I * (τ - x) / M)) * (n : ℂ) ^ 2)) := by
    intro τ
    refine tsum_congr fun n => ?_
    simp only [ha]
    have hx : (x : ℂ) = (p : ℂ) / (q : ℂ) := Rat.cast_def x
    have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq0.ne'
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    rw [show ψ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * p / (q * M : ℕ)) * ((n : ℂ) ^ j *
        cexp (-(-(Real.pi * I * (τ - x) / M)) * (n : ℂ) ^ 2)) = (n : ℂ) ^ j * ψ n *
        (cexp (Real.pi * I * (n : ℂ) ^ 2 * p / (q * M : ℕ)) *
          cexp (-(-(Real.pi * I * (τ - x) / M)) * (n : ℂ) ^ 2)) by ring, ← Complex.exp_add]
    congr 2
    rw [hx]
    push_cast
    field_simp
    ring
  have h0 : ∑ n ∈ Finset.range (q * M), a n = 0 := sum_twist_eq_zero hM hu h p hq0
  have hcone : ∀ {ι : Type} {l : Filter ι} {τ : ι → ℂ}, Tendsto τ l (𝓝 (x : ℂ)) →
      (∀ᶠ i in l, 0 < (τ i).im ∧ ‖τ i - x‖ ≤ 2 * (τ i).im) →
        Tendsto (fun i => -(Real.pi * I * (τ i - x) / M)) l (𝓝 0) ∧
        ∀ᶠ i in l, 0 < (-(Real.pi * I * (τ i - x) / M)).re ∧
          ‖-(Real.pi * I * (τ i - x) / M)‖ ≤ 2 * (-(Real.pi * I * (τ i - x) / M)).re := by
    intro ι l τ hτ hc
    refine ⟨?_, hc.mono fun i hi => ?_⟩
    · simpa using ((((hτ.sub_const (x : ℂ))).const_mul ((Real.pi : ℂ) * I)).div_const (M : ℂ)).neg
    · have hre : (-(Real.pi * I * (τ i - x) / M)).re = Real.pi / M * (τ i).im := by
        rw [neg_re, ← ofReal_natCast M, div_ofReal_re, mul_assoc, re_ofReal_mul, I_mul_re, sub_im,
          ← ofReal_ratCast, ofReal_im]
        ring
      rw [hre, norm_neg, norm_div, norm_mul, norm_mul, norm_real, norm_I, mul_one, norm_natCast,
        Real.norm_of_nonneg hπ.le]
      have hM' : (0 : ℝ) < M := natCast_pos'
      refine ⟨mul_pos (div_pos hπ hM') hi.1, ?_⟩
      rw [mul_left_comm, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hi.2 (by positivity)
  interval_cases j
  · refine ⟨-(∑ n ∈ Finset.range (q * M), (n : ℂ) * a n) / (q * M : ℕ),
      fun {ι} l τ hτ hc => ?_⟩
    simp only [hkey, pow_zero, one_mul]
    exact tendsto_tsum_mul_exp_sq hL0 hper h0 (C := 2) two_pos (hcone hτ hc).1 (hcone hτ hc).2
  · refine ⟨-(∑ n ∈ Finset.range (q * M), ((n : ℂ) ^ 2 - (q * M : ℕ) * n) * a n) /
      (2 * (q * M : ℕ)), fun {ι} l τ hτ hc => ?_⟩
    simp only [hkey, pow_one]
    exact tendsto_tsum_mul_nat_mul_exp_sq hL0 hper h0 (C := 2) two_pos (hcone hτ hc).1
      (hcone hτ hc).2

/-- The series tends to the radial value along every path in a cone. -/
theorem tendsto_series_radialValue (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    (h : ψ ∈ space M j u) {x : ℚ} {ι : Type} {l : Filter ι} {τ : ι → ℂ}
    (hτ : Tendsto τ l (𝓝 (x : ℂ))) (hc : ∀ᶠ i in l, 0 < (τ i).im ∧ ‖τ i - x‖ ≤ 2 * (τ i).im) :
    Tendsto (fun i => series j ψ (τ i)) l (𝓝 (radialValue j ψ x)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_series hj hM hu h x
  have hv := hL (𝓝[>] (0 : ℝ)) (fun t : ℝ => (x : ℂ) + t * I)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by
      rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le,
        add_im, ← ofReal_ratCast, ofReal_im, zero_add]
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      exact ⟨ht, by linarith⟩)
  rw [radialValue, hv.limUnder_eq]
  exact hL l τ hτ hc

/-- The finite Fourier transform preserves the space. -/
theorem finFourier_mem (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (h : ψ ∈ space M j u) :
    finFourier ψ ∈ space M j u := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [finFourier, finFourier, mul_left_comm, Finset.mul_sum _ _ ((-1 : ℂ) ^ (j + 1))]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (ZMod M))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Equiv.neg_apply, h.1, neg_mul_neg, mul_assoc]
  · rw [finFourier, finFourier, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij' (fun r _ => (u : ZMod M) * r) (fun r _ => (u : ZMod M) * r)
      (fun r _ => Finset.mem_univ _) (fun r _ => Finset.mem_univ _)
      (fun r _ => by rw [← mul_assoc, mul_self_eq_one hu, one_mul])
      (fun r _ => by rw [← mul_assoc, mul_self_eq_one hu, one_mul]) fun r _ => ?_
    rw [h.2, ← mul_assoc, mul_comm r (u : ZMod M), mul_assoc (u : ZMod M) r]
    ring_nf

/-- **Inversion relation of radial values.** Near a nonzero real point the radial values of `ψ`
differ from those of its finite Fourier transform at `-1/x` by an analytic function. -/
theorem exists_analyticAt_radialValue_inversion (hj : j ≤ 1) (hM : Even M)
    (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (h : ψ ∈ space M j u) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ g : ℝ → ℂ, AnalyticAt ℝ g x₀ ∧ ∀ᶠ y in 𝓝 x₀, ∀ x : ℚ, (x : ℝ) = y →
      radialValue j ψ x - (Real.sign y : ℂ) * (weight j (y : ℂ) *
        radialValue j (finFourier ψ) (-1 / x)) = g y := by
  obtain ⟨G, hG, hev⟩ := exists_analyticAt_inversion ψ hj (sum_eq_zero_of_mem hu h)
    (apply_zero_of_mem h) h.1 hx₀
  have hsign : ∀ᶠ y in 𝓝 x₀, y ≠ 0 ∧ Real.sign y = Real.sign x₀ := by
    rcases lt_or_gt_of_ne hx₀ with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      exact ⟨hy.ne, by rw [Real.sign_of_neg hy, Real.sign_of_neg h]⟩
    · filter_upwards [lt_mem_nhds h] with y hy
      exact ⟨hy.ne', by rw [Real.sign_of_pos hy, Real.sign_of_pos h]⟩
  refine ⟨fun y => G y, hG.restrictScalars.comp (ofRealCLM.analyticAt x₀), ?_⟩
  have hev' : ∀ᶠ y : ℝ in 𝓝 x₀, ∀ᶠ τ in 𝓝 (y : ℂ), 0 < τ.im →
      series j ψ τ - (Real.sign x₀ : ℂ) * (weight j τ * series j (finFourier ψ) (-1 / τ)) = G τ :=
    (continuous_ofReal.tendsto x₀).eventually (eventually_eventually_nhds.2 hev)
  have hGc : ∀ᶠ y : ℝ in 𝓝 x₀, ContinuousAt G (y : ℂ) :=
    (continuous_ofReal.tendsto x₀).eventually
      (hG.eventually_analyticAt.mono fun z hz => hz.continuousAt)
  filter_upwards [hsign, hev', hGc] with y ⟨hy0, hys⟩ hyev hyG x hxy
  subst hxy
  have hx0 : (x : ℚ) ≠ 0 := fun h => hy0 (by simp [h])
  have hxc : ((x : ℝ) : ℂ) = (x : ℂ) := ofReal_ratCast x
  set τ : ℝ → ℂ := fun t => (x : ℂ) + t * I
  have hτim : ∀ t, (τ t).im = t := fun t => by
    simp only [τ, add_im, ← hxc, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero]
  have hτ : Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [τ])).mono_left nhdsWithin_le_nhds
  have hτc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (τ t).im ∧ ‖τ t - x‖ ≤ 2 * (τ t).im :=
    eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by
      rw [hτim, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg ht.le]
      exact ⟨ht, by linarith⟩
  have hx0c : (x : ℂ) ≠ 0 := Rat.cast_ne_zero.2 hx0
  have hinv : Tendsto (fun t => -1 / τ t) (𝓝[>] (0 : ℝ)) (𝓝 ((-1 / x : ℚ) : ℂ)) := by
    have := (tendsto_const_nhds (x := (-1 : ℂ))).div hτ hx0c
    simpa [Pi.div_def] using this
  have hinvc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (-1 / τ t).im ∧
      ‖-1 / τ t - ((-1 / x : ℚ) : ℂ)‖ ≤ 2 * (-1 / τ t).im := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < |(x : ℝ)| :=
      nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 hy0))
    filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : (0 : ℝ) < t) hts
    have hne : τ t ≠ 0 := fun h => by
      have := hτim t
      rw [h, zero_im] at this
      linarith
    have hpos := im_neg_one_div_pos (τ := τ t) (by rw [hτim]; exact ht)
    refine ⟨hpos, ?_⟩
    have him : (-1 / τ t).im = t / normSq (τ t) := by
      rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg, hτim]
    have hd : -1 / τ t - ((-1 / x : ℚ) : ℂ) = (t * I) / ((x : ℂ) * τ t) := by
      push_cast
      field_simp
      simp only [τ]
      ring
    rw [hd, norm_div, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le,
      him, normSq_eq_norm_sq, ← mul_div_assoc, ← hxc, norm_real, Real.norm_eq_abs]
    have hxn : ‖τ t‖ ≤ 2 * |(x : ℝ)| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le, ← hxc, norm_real,
        Real.norm_eq_abs]
      linarith
    have hτ0 : 0 < ‖τ t‖ := norm_pos_iff.2 hne
    rw [div_le_div_iff₀ (mul_pos (abs_pos.2 hy0) hτ0) (pow_pos hτ0 2)]
    nlinarith [mul_le_mul_of_nonneg_left hxn (mul_pos ht hτ0).le]
  have hw : ContinuousAt (weight j) (x : ℂ) := by
    refine ContinuousAt.div ((differentiableOn_sqrt_branch (x : ℂ) (Or.inl ?_)).differentiableAt
      (((isOpen_ne_fun continuous_re continuous_const).union
        (isOpen_lt continuous_const continuous_im)).mem_nhds (Or.inl ?_))).continuousAt
      (continuousAt_id.pow j) (pow_ne_zero j hx0c) <;>
    · simpa only [← hxc, ofReal_re, Set.mem_ofPred_eq] using hy0
  have hl1 := (tendsto_series_radialValue hj hM hu h hτ hτc).sub
    (((hw.tendsto.comp hτ).mul (tendsto_series_radialValue hj hM hu (finFourier_mem hu h) hinv
      hinvc)).const_mul (Real.sign x₀ : ℂ))
  rw [hys, hxc]
  refine tendsto_nhds_unique hl1 (Tendsto.congr' ?_ ((hxc ▸ hyG).tendsto.comp hτ))
  filter_upwards [hτ.eventually (hxc ▸ hyev), hτc] with t ht htc
  exact (ht htc.1).symm

end EichlerIntegral

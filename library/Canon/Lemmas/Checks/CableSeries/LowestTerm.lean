import Canon.Lemmas.GukovManolescu.SeriesValue
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.NoSeries

/-!
# Series with the same transforms for the slopes `-1 / r`

Let the transforms `L_{-1/r}` of two series agree for every `r`, up to signs and powers of `q` that
depend on `r`.  Then the lowest coefficients of the two series agree up to a constant, a power of
`q` and a quotient of quantum integers.  So if one of them has no limit at `q = 1`, the other has no
expansion there.

## Main results

* `Checks.CableSeries.exists_lowest_relation`: the lowest coefficients.
* `Checks.CableSeries.false_of_lowest_relation`: no expansion.

Lemma-level file: no notion of the library is defined here.
-/

open GukovManolescu Filter Topology
open Disproofs.GukovManolescu (mul_eq_mul_of_shifts laplaceCoeff_surgerySeries
  finsum_coeff_low hasSum_shift)

noncomputable section

namespace Checks.CableSeries

variable {φ ψ : ℤ → HahnSeries ℚ ℚ} {C D : ℚ}

/-- The least positive index with a coefficient. -/
theorem exists_lowest (hodd : ∀ k, φ (-k) = -φ k) (heven : ∀ k, Even k → φ k = 0)
    (h : ∃ k, φ k ≠ 0) : ∃ m : ℕ, 0 < m ∧ φ m ≠ 0 ∧ ∀ k : ℤ, |k| < m → φ k = 0 := by
  classical
  have hex : ∃ m : ℕ, φ m ≠ 0 := by
    obtain ⟨k, hk⟩ := h
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact ⟨m, hk⟩
    · exact ⟨m, fun h0 => hk (by rw [hodd, h0, neg_zero])⟩
  obtain ⟨m, hm, hmin⟩ := Nat.findX hex
  refine ⟨m, Nat.pos_of_ne_zero fun h0 => hm ?_, hm, fun k hk => ?_⟩
  · rw [h0]
    exact heven 0 Even.zero
  · obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact not_not.1 (hmin n (by rw [Nat.abs_cast] at hk; exact_mod_cast hk))
    · rw [hodd, not_not.1 (hmin n (by rw [abs_neg, Nat.abs_cast] at hk; exact_mod_cast hk)),
        neg_zero]

/-- The difference of the two shifts of a coefficient begins half an index below it. -/
theorem coeff_sub_of_lt (f : HahnSeries ℚ ℚ) {s x : ℚ} (hs : 0 < s) (hx : x < f.order - s) :
    f.coeff (x - s) - f.coeff (x + s) = 0 := by
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith),
    HahnSeries.coeff_eq_zero_of_lt_order (by linarith), sub_zero]

/-- The first coefficient of the difference. -/
theorem coeff_sub_order_ne_zero {f : HahnSeries ℚ ℚ} (hf : f ≠ 0) {s : ℚ} (hs : 0 < s) :
    f.coeff (f.order - s - s) - f.coeff (f.order - s + s) ≠ 0 := by
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith), zero_sub, sub_add_cancel]
  exact neg_ne_zero.2 fun h => hf (HahnSeries.coeff_order_eq_zero.1 h)

/-- The lowest coefficients of the transform for a large `r`. -/
theorem laplaceCoeff_low (hC : 0 ≤ C)
    (hφ : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e)
    (hodd : ∀ k, φ (-k) = -φ k) (heven : ∀ k, Even k → φ k = 0) {m : ℕ} (hm : 0 < m)
    (hmin : ∀ k : ℤ, |k| < m → φ k = 0) {W x : ℚ} (hx : x < W) {r : ℕ}
    (hr : 4 * (m + 1) * (|W| + 1 + 2 * C) ≤ r) (i : ℤ) :
    laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r φ)
      (x + r * m ^ 2 / 4 + 1 / (4 * r)) =
      2 * ((φ m).coeff (x - m / 2) - (φ m).coeff (x + m / 2)) := by
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  rw [laplaceCoeff_surgerySeries hC hφ hodd heven ?_ i,
    finsum_coeff_low hC hφ hodd hm hmin hx hr]
  refine le_trans ?_ hr
  nlinarith [abs_nonneg W, mul_nonneg (abs_nonneg W) (show (0 : ℚ) ≤ m by linarith),
    mul_nonneg hC (show (0 : ℚ) ≤ m by linarith)]

/-- **The lowest coefficients** of two series with the same transforms for the slopes `-1 / r`. -/
theorem exists_lowest_relation (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hφ : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e)
    (hψ : ∀ (k : ℤ) (e : ℚ), (ψ k).coeff e ≠ 0 → -(D * (k ^ 2 + 1)) ≤ e)
    (hφo : ∀ k, φ (-k) = -φ k) (hφe : ∀ k, Even k → φ k = 0)
    (hψo : ∀ k, ψ (-k) = -ψ k) (hψe : ∀ k, Even k → ψ k = 0) (hψ1 : ψ 1 ≠ 0)
    (h : ∀ r : ℕ, 0 < r → ∃ (i j : ℤ) (c s : ℚ), c ≠ 0 ∧ ∀ e,
      laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r ψ) (e + s) =
        c * laplaceCoeff (-1) r (j + ((r : ℚ) - 1) / 2) (surgerySeries r φ) e) :
    ∃ (m : ℕ) (κ δ : ℚ), ∀ x, (ψ 1).coeff (x - 1 / 2) - (ψ 1).coeff (x + 1 / 2) =
      κ * ((φ m).coeff (x + δ - m / 2) - (φ m).coeff (x + δ + m / 2)) := by
  set γ₁ : ℚ := (ψ 1).order - 1 / 2 with hγ₁
  set P : ℚ → ℚ := fun x => (ψ 1).coeff (x - 1 / 2) - (ψ 1).coeff (x + 1 / 2) with hP
  have hP1 : P γ₁ ≠ 0 := coeff_sub_order_ne_zero hψ1 (by norm_num)
  have hlow : ∀ (W x : ℚ) (r : ℕ), x < W → 8 * (|W| + 1 + 2 * D) ≤ r → ∀ i : ℤ,
      laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r ψ)
        (x + r / 4 + 1 / (4 * r)) = 2 * P x := fun W x r hx hr i => by
    have h1 := laplaceCoeff_low (m := 1) hD hψ hψo hψe one_pos (fun k hk => by
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by simpa using hk)
      rw [hk0]
      exact hψe 0 Even.zero) hx (by push_cast; linarith) i
    simpa [hP] using h1
  -- the other series has a coefficient
  have hex : ∃ k, φ k ≠ 0 := by
    by_contra hcon
    have h0 : ∀ k, φ k = 0 := fun k => not_not.1 fun hk => hcon ⟨k, hk⟩
    obtain ⟨r, hr⟩ := exists_nat_ge (8 * (|γ₁ + 1| + 1 + 2 * D) + 4 * (C + 1))
    have hr0 : 0 < r := by
      have : (0 : ℚ) < r := by
        have := abs_nonneg (γ₁ + 1)
        linarith
      exact_mod_cast this
    obtain ⟨i, j, c, s, -, he⟩ := h r hr0
    have h1 := he (γ₁ + r / 4 + 1 / (4 * r) - s)
    rw [sub_add_cancel, hlow (γ₁ + 1) γ₁ r (by linarith) (by linarith) i,
      laplaceCoeff_surgerySeries hC hφ hφo hφe (by
        have := abs_nonneg (γ₁ + 1)
        linarith) j] at h1
    simp only [h0, HahnSeries.coeff_zero, finsum_zero, mul_zero] at h1
    exact hP1 (by linarith)
  obtain ⟨m, hm0, hm, hmin⟩ := exists_lowest hφo hφe hex
  have hm0' : (0 : ℚ) < m / 2 := by positivity
  set γ₀ : ℚ := (φ m).order - m / 2 with hγ₀
  set G : ℚ → ℚ := fun x => (φ m).coeff (x - m / 2) - (φ m).coeff (x + m / 2) with hG
  have hG0 : G γ₀ ≠ 0 := coeff_sub_order_ne_zero hm hm0'
  have key := mul_eq_mul_of_shifts (P := fun y => P (y + γ₁)) (G := G) (γ₀ := γ₀)
    (by simpa using hP1) (fun y hy => coeff_sub_of_lt _ (by norm_num) (by linarith)) hG0
    (fun x hx => coeff_sub_of_lt _ hm0' hx) ?_
  · refine ⟨m, P γ₁ / G γ₀, γ₀ - γ₁, fun x => ?_⟩
    have h1 := key (x - γ₁)
    simp only [sub_add_cancel, zero_add] at h1
    rw [div_mul_eq_mul_div, eq_div_iff hG0, ← add_sub_assoc, add_sub_right_comm]
    exact h1
  · intro W
    set W' : ℚ := |W| + |γ₁| + 1 with hW'
    have hW0 := abs_nonneg W
    have hγ := abs_nonneg γ₁
    have hW1 : |W'| = W' := abs_of_nonneg (by positivity)
    obtain ⟨r, hr⟩ := exists_nat_ge
      (4 * (m + 1) * (|W'| + 1 + 2 * C) + 8 * (|W'| + 1 + 2 * D))
    have hr1 : 0 ≤ 4 * ((m : ℚ) + 1) * (|W'| + 1 + 2 * C) := by positivity
    have hr2 : 0 < 8 * (|W'| + 1 + 2 * D) := by positivity
    have hr0 : 0 < r := by
      have : (0 : ℚ) < r := by linarith
      exact_mod_cast this
    obtain ⟨i, j, c, s, hc, he⟩ := h r hr0
    refine ⟨c, γ₁ - r * (m ^ 2 - 1) / 4 - s, hc, fun x hx hy => ?_⟩
    have h1 := he (x + r * m ^ 2 / 4 + 1 / (4 * r))
    rw [laplaceCoeff_low hC hφ hφo hφe hm0 hmin (W := W') (by linarith [le_abs_self W])
      (by linarith) j,
      show x + r * m ^ 2 / 4 + 1 / (4 * r) + s =
        (x - (γ₁ - r * (m ^ 2 - 1) / 4 - s) + γ₁) + r / 4 + 1 / (4 * r) by ring,
      hlow W' _ r (by linarith [le_abs_self W, le_abs_self γ₁]) (by linarith) i] at h1
    simp only [hG]
    linarith

/-- **No expansion.**  If the first coefficient of one series diverges at `q = 1`, the lowest
coefficient of the other has no expansion there. -/
theorem false_of_lowest_relation {f g : HahnSeries ℚ ℚ} {a : ℕ → ℝ} (hf : HasExpExpansion f a)
    (hg : ∀ h : ℝ, h < 0 → Summable fun e : ℚ => (g.coeff e : ℝ) * Real.exp (e * h))
    (hlim : Tendsto (evalExp g : ℝ → ℝ) (𝓝[<] 0) atBot) {m : ℕ} {κ δ : ℚ}
    (h : ∀ x, g.coeff (x - 1 / 2) - g.coeff (x + 1 / 2) =
      κ * (f.coeff (x + δ - m / 2) - f.coeff (x + δ + m / 2))) : False := by
  obtain ⟨B, hB⟩ := (hf.2 0).bound
  set K : ℝ := |(κ : ℝ)| * (Real.exp |(δ : ℝ)| * (m * Real.exp (m / 2)) * B) with hK
  have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), -1 < t :=
    nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num))
  obtain ⟨t, ⟨⟨⟨hsum, hBt⟩, hT⟩, ht1⟩, ht0⟩ := ((((hf.1.and hB).and
    (hlim.eventually_lt_atBot (-K))).and h1).and self_mem_nhdsWithin).exists
  have ht : t < 0 := ht0
  have hF : HasSum (fun e : ℚ => (f.coeff e : ℝ) * Real.exp (e * t)) (evalExp f t) :=
    hasSum_evalExp hsum
  have hG : HasSum (fun e : ℚ => (g.coeff e : ℝ) * Real.exp (e * t)) (evalExp g t) :=
    hasSum_evalExp (hg t ht)
  rw [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, norm_one, mul_one,
    Real.norm_eq_abs] at hBt
  have heq := ((hasSum_shift hG (-(1 / 2))).sub (hasSum_shift hG (1 / 2))).unique
    (cast (congrArg (fun u => HasSum u _) (funext fun x => ?_))
      (((hasSum_shift hF (δ - m / 2)).sub (hasSum_shift hF (δ + m / 2))).mul_left (κ : ℝ)))
  · set s : ℝ := -t / 2 with hs
    have hs0 : 0 < s := by
      rw [hs]
      linarith
    have e1 : Real.exp (-(((-(1 / 2) : ℚ) : ℝ) * t)) = Real.exp (-s) := by
      push_cast
      congr 1
      ring
    have e2 : Real.exp (-(((1 / 2 : ℚ) : ℝ) * t)) = Real.exp s := by
      push_cast
      congr 1
      ring
    have e3 : Real.exp (-(((δ - m / 2 : ℚ) : ℝ) * t)) =
        Real.exp (δ * (2 * s)) * Real.exp (-(m * s)) := by
      rw [← Real.exp_add]
      push_cast
      congr 1
      ring
    have e4 : Real.exp (-(((δ + m / 2 : ℚ) : ℝ) * t)) =
        Real.exp (δ * (2 * s)) * Real.exp (m * s) := by
      rw [← Real.exp_add]
      push_cast
      congr 1
      ring
    rw [e1, e2, e3, e4] at heq
    have h2 : 2 * s ≤ Real.exp s - Real.exp (-s) := by
      have := Real.self_le_sinh_iff.2 hs0.le
      rw [Real.sinh_eq] at this
      linarith
    have hm : 0 ≤ (m : ℝ) * s := by positivity
    have h3 : Real.exp (m * s) - Real.exp (-(m * s)) ≤ m * Real.exp (m / 2) * (2 * s) := by
      have h8 : Real.exp (-(m * s)) = Real.exp (m * s) * Real.exp (-(2 * (m * s))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h9 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * (m * s))))
        (Real.exp_pos (m * s)).le
      have h10 : Real.exp (m * s) ≤ Real.exp (m / 2) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 2 * (m * s) by linarith)
      rw [h8]
      linarith
    have h4 : 0 ≤ Real.exp (m * s) - Real.exp (-(m * s)) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
    have h5 : Real.exp (δ * (2 * s)) ≤ Real.exp |(δ : ℝ)| := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [le_abs_self (δ : ℝ), neg_abs_le (δ : ℝ), abs_nonneg (δ : ℝ)]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hBt
    have h6 : |(κ : ℝ) * (Real.exp (δ * (2 * s)) * (Real.exp (m * s) - Real.exp (-(m * s))) *
        evalExp f t)| ≤ K * (2 * s) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h4, abs_of_pos (Real.exp_pos _), hK]
      calc |(κ : ℝ)| * (Real.exp (δ * (2 * s)) * (Real.exp (m * s) - Real.exp (-(m * s))) *
            |evalExp f t|)
          ≤ |(κ : ℝ)| * (Real.exp |(δ : ℝ)| * (m * Real.exp (m / 2) * (2 * s)) * B) := by
            gcongr
        _ = _ := by ring
    have h7 := neg_le_of_abs_le h6
    have hK0 : 0 ≤ K := by positivity
    have h8 : (Real.exp s - Real.exp (-s)) * evalExp g t = κ * (Real.exp (δ * (2 * s)) *
        (Real.exp (m * s) - Real.exp (-(m * s))) * evalExp f t) := by
      linear_combination -heq
    rw [← h8] at h7
    nlinarith [mul_le_mul_of_nonneg_right h2 hK0]
  · rw [← sub_mul, ← sub_mul, ← mul_assoc]
    congr 1
    have := h x
    rw [sub_eq_add_neg x, add_sub_assoc x δ, add_assoc x δ] at this
    exact_mod_cast this.symm

end Checks.CableSeries

end

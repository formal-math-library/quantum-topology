import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.LargeSlope
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.ThetaGrowth

/-!
# No series has the surgery formula for the slopes `-1/r` of the tree of two stars

As `r` grows, the lowest coefficients of the transform `L_{-1/r}` of a series `F` depend only on the
lowest coefficient `f` of `F`, and those of the q-series of the tree are the coefficients of a theta
series.  So the formula would make `f`, up to a quotient of quantum integers, a theta series, which
has no limit at `q = 1`.

## Main results

* `Disproofs.GukovManolescu.false_of_surgery_formula`

Lemma-level file: no notion of the library is defined here.
-/

open _root_.GukovManolescu Filter Topology

noncomputable section

namespace Disproofs.GukovManolescu

/-- Two series that agree up to a factor and a shift, on ranges as long as one likes, agree up to
one factor and one shift, which their lowest terms give. -/
theorem mul_eq_mul_of_shifts {P G : ℚ → ℚ} {γ₀ : ℚ} (hP0 : P 0 ≠ 0) (hP : ∀ y < 0, P y = 0)
    (hG0 : G γ₀ ≠ 0) (hG : ∀ x < γ₀, G x = 0)
    (h : ∀ W : ℚ, ∃ c γ : ℚ, c ≠ 0 ∧ ∀ x < W, x - γ < W → P (x - γ) = c * G x) (y : ℚ) :
    P y * G γ₀ = P 0 * G (y + γ₀) := by
  obtain ⟨c, γ, hc, hcγ⟩ := h (|y| + |γ₀| + 1)
  have h1 := abs_nonneg y
  have h2 := abs_nonneg γ₀
  have h3 := le_abs_self y
  have h4 := le_abs_self γ₀
  have hγ : γ = γ₀ := by
    rcases lt_trichotomy γ γ₀ with hlt | heq | hgt
    · have := hcγ γ (by linarith) (by linarith)
      rw [sub_self, hG γ hlt, mul_zero] at this
      exact absurd this hP0
    · exact heq
    · have := hcγ γ₀ (by linarith) (by linarith)
      rw [hP _ (by linarith)] at this
      exact absurd this.symm (mul_ne_zero hc hG0)
  subst hγ
  have h5 := hcγ γ (by linarith) (by linarith)
  have h6 := hcγ (y + γ) (by linarith) (by linarith)
  rw [sub_self] at h5
  rw [add_sub_cancel_right] at h6
  rw [h5, h6]
  ring

/-- The theta series begins with `½ q^{1/2}`. -/
theorem thetaCoeff_of_lt {z : ℚ} (hz : z < 1 / 2) : thetaCoeff z = 0 := by
  by_contra h
  obtain ⟨Y, h2, -, rfl⟩ := exists_of_thetaCoeff_ne_zero h
  have h1 : (1 : ℚ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  nlinarith

/-- The difference of the shifted theta series begins with `½`. -/
theorem thetaCoeff_sub_zero : thetaCoeff (0 + 1 / 2) - thetaCoeff (0 + -(1 / 2)) = 1 / 2 := by
  rw [thetaCoeff_of_lt (show (0 : ℚ) + -(1 / 2) < 1 / 2 by norm_num), sub_zero,
    show (0 : ℚ) + 1 / 2 = (((1 : ℤ) : ℚ) ^ 2 + 5) / 12 by norm_num]
  exact thetaCoeff_sq (by decide) (by decide)

/-- **There is no series with the surgery formula for the slopes `-1/r`.** -/
theorem false_of_surgery_formula {φ : ℤ → HahnSeries ℚ ℚ} {C : ℚ} (hC : 0 ≤ C)
    (hgrow : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e)
    (hodd : ∀ k, φ (-k) = -φ k) (heven : ∀ k, Even k → φ k = 0)
    (hfin : ∀ (k : ℤ) (N : ℚ), {e | (φ k).coeff e ≠ 0 ∧ e < N}.Finite)
    (hlim : ∀ k, (∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ =>
      ((φ k).coeff e : ℝ) * Real.exp ((e : ℝ) * h)) ∧
        ∃ a, Tendsto (fun h : ℝ => evalExp (φ k) h) (𝓝[<] 0) (𝓝 a))
    (hs : ∀ r : ℕ, 0 < r →
      (∀ i : ℤ, IsLaplaceDefined (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r φ)) →
      ∃ (i : ℤ) (ε : ℤˣ) (e₀ : ℚ), ∀ e, (twinGraph r).zhatCoeff 1 e = ((ε : ℤ) : ℚ) *
        laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r φ) (e - e₀)) : False := by
  -- the transform in terms of `φ`
  have hs' : ∀ r : ℕ, 4 * (C + 1) ≤ r → ∃ (ε : ℤˣ) (e₀ : ℚ), ∀ e,
      (twinGraph r).zhatCoeff 1 (e + e₀) = ((ε : ℤ) : ℚ) *
        (2 * ∑ᶠ k : ℤ, (φ k).coeff (e - r * (k / 2 + 1 / (2 * r)) ^ 2)) := by
    intro r hr
    have hr0 : (0 : ℚ) < r := by linarith
    obtain ⟨i, ε, e₀, h⟩ := hs r (by exact_mod_cast hr0) fun i =>
      isLaplaceDefined_of_growth hC hgrow hfin hr _
    refine ⟨ε, e₀, fun e => ?_⟩
    rw [h, add_sub_cancel_right, laplaceCoeff_surgerySeries hC hgrow hodd heven hr]
  -- the q-series in terms of the theta series
  have hz : ∀ r : ℕ, 0 < r → ∃ c d : ℚ, c ≠ 0 ∧ ∀ y : ℚ, y < 2 * r - 1 →
      (twinGraph r).zhatCoeff 1 (d + y) =
        c * (thetaCoeff (y + 1 / 2) - thetaCoeff (y + -(1 / 2))) := fun r hr =>
    ⟨(-1) ^ ((twinGraph r).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia,
      (twinGraph r).zhatExponent 0 + r / 4, pow_ne_zero _ (by norm_num), fun y hy => by
        rw [← sub_eq_add_neg]
        exact zhatCoeff_twinGraph_eq hr hy⟩
  -- the lowest coefficient
  have hex : ∃ m : ℕ, φ m ≠ 0 := by
    by_contra hcon
    have h0 : ∀ k, φ k = 0 := fun k => by
      obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
      · exact not_not.1 fun h => hcon ⟨m, h⟩
      · rw [hodd, not_not.1 fun h => hcon ⟨m, h⟩, neg_zero]
    obtain ⟨r, hr⟩ := exists_nat_ge (4 * (C + 1))
    have hr0 : 0 < r := by
      have : (0 : ℚ) < r := by linarith
      exact_mod_cast this
    obtain ⟨ε, e₀, h⟩ := hs' r hr
    obtain ⟨c, d, hc, hcd⟩ := hz r hr0
    have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr0
    have h1 := hcd 0 (by linarith)
    rw [thetaCoeff_sub_zero, ← sub_add_cancel (d + 0) e₀, h] at h1
    simp only [h0, HahnSeries.coeff_zero, finsum_zero, mul_zero] at h1
    exact mul_ne_zero hc (by norm_num) h1.symm
  classical
  obtain ⟨m, hm, hmin⟩ := Nat.findX hex
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero fun h => hm ?_
    rw [h]
    exact heven 0 Even.zero
  have hmin' : ∀ k : ℤ, |k| < m → φ k = 0 := fun k hk => by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact not_not.1 (hmin n (by rw [Nat.abs_cast] at hk; exact_mod_cast hk))
    · rw [hodd, not_not.1 (hmin n (by rw [abs_neg, Nat.abs_cast] at hk; exact_mod_cast hk)),
        neg_zero]
  have hm0' : (0 : ℚ) < m := by exact_mod_cast hm0
  obtain ⟨hsum, a, ha⟩ := hlim m
  set γ₀ : ℚ := (φ m).order - m / 2 with hγ₀
  set P : ℚ → ℚ := fun y => thetaCoeff (y + 1 / 2) - thetaCoeff (y + -(1 / 2)) with hP
  set G : ℚ → ℚ := fun x => (φ m).coeff (x - m / 2) - (φ m).coeff (x + m / 2) with hG
  have hlow : ∀ e < (φ m).order, (φ m).coeff e = 0 := fun e he =>
    HahnSeries.coeff_eq_zero_of_lt_order he
  have hG0 : G γ₀ ≠ 0 := by
    simp only [hG, hγ₀]
    rw [hlow _ (by linarith), zero_sub, sub_add_cancel]
    exact neg_ne_zero.2 fun h => hm (HahnSeries.coeff_order_eq_zero.1 h)
  have key := mul_eq_mul_of_shifts (P := P) (G := G) (γ₀ := γ₀)
    (by rw [hP]; simp only; rw [thetaCoeff_sub_zero]; norm_num)
    (fun y hy => by
      rw [hP]
      simp only
      rw [thetaCoeff_of_lt (by linarith), thetaCoeff_of_lt (by linarith), sub_zero]) hG0
    (fun x hx => by
      rw [hG]
      simp only
      rw [hlow _ (by linarith), hlow _ (by linarith), sub_zero]) ?_
  · refine false_of_theta_eq hsum ha (m := m) (γ := γ₀) (κ := P 0 / G γ₀) fun y => ?_
    have h1 := key y
    rw [div_mul_eq_mul_div, eq_div_iff hG0, ← add_sub_assoc, ← add_assoc]
    exact h1
  · intro W
    obtain ⟨r, hr⟩ := exists_nat_ge (4 * (m + 1) * (|W| + 1 + 2 * C) + 4 * (C + 1) + |W| + 1)
    have hW := abs_nonneg W
    have hr1 : 0 ≤ 4 * ((m : ℚ) + 1) * (|W| + 1 + 2 * C) := by positivity
    have hr0 : 0 < r := by
      have : (0 : ℚ) < r := by linarith
      exact_mod_cast this
    obtain ⟨ε, e₀, h⟩ := hs' r (by linarith)
    obtain ⟨c, d, hc, hcd⟩ := hz r hr0
    refine ⟨2 * ((ε : ℤ) : ℚ) / c, d - (r * m ^ 2 / 4 + 1 / (4 * r)) - e₀,
      div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast ε.ne_zero)) hc, fun x hx hy => ?_⟩
    have h1 := h (x + r * m ^ 2 / 4 + 1 / (4 * r))
    rw [finsum_coeff_low hC hgrow hodd hm0 hmin' hx (by linarith)] at h1
    have h2 := hcd (x - (d - (r * m ^ 2 / 4 + 1 / (4 * r)) - e₀))
      (by linarith [le_abs_self W])
    rw [show d + (x - (d - (r * m ^ 2 / 4 + 1 / (4 * r)) - e₀)) =
      x + r * m ^ 2 / 4 + 1 / (4 * r) + e₀ by ring, h1] at h2
    rw [div_mul_eq_mul_div, eq_div_iff hc, hP, hG]
    simp only
    linarith

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

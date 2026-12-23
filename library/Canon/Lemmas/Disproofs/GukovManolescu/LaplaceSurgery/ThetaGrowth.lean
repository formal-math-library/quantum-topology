import Canon.Lemmas.GukovManolescu.SeriesValue
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TwinSeries

/-!
# The theta series near `q = 1`

The series `¼ ∑ q^{(Y² + 5) / 12}` over the integers `Y` prime to `6` is unbounded as `q` goes to
`1` from below.  So it is not the product of a quotient of quantum integers with a series that has
a limit there.

## Main results

* `Disproofs.GukovManolescu.false_of_theta_eq`

Lemma-level file: no notion of the library is defined here.
-/

open _root_.GukovManolescu Filter Topology

noncomputable section

namespace Disproofs.GukovManolescu

/-- The coefficients of the theta series are `½`. -/
theorem thetaCoeff_sq {Y : ℤ} (h2 : Y % 2 = 1) (h3 : Y % 3 ≠ 0) :
    thetaCoeff (((Y : ℚ) ^ 2 + 5) / 12) = 1 / 2 := by
  have hsupp : (Function.support fun W : ℤ => if W % 2 = 1 ∧ W % 3 ≠ 0 ∧
      (W : ℚ) ^ 2 + 5 = 12 * (((Y : ℚ) ^ 2 + 5) / 12) then (1 / 4 : ℚ) else 0) ⊆
      (({Y, -Y} : Finset ℤ) : Set ℤ) := by
    intro W hW
    have h : W % 2 = 1 ∧ W % 3 ≠ 0 ∧ (W : ℚ) ^ 2 + 5 = 12 * (((Y : ℚ) ^ 2 + 5) / 12) := by
      by_contra h
      exact hW (if_neg h)
    have h4 : (W : ℚ) ^ 2 = (Y : ℚ) ^ 2 := by linarith [h.2.2]
    have h5 : W ^ 2 = Y ^ 2 := by exact_mod_cast h4
    rw [Finset.coe_pair]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h5
  rw [thetaCoeff, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by omega), if_pos,
    if_pos]
  · norm_num
  · exact ⟨by omega, by omega, by push_cast; ring⟩
  · exact ⟨h2, h3, by ring⟩

/-- The exponents of the theta series. -/
theorem exists_of_thetaCoeff_ne_zero {z : ℚ} (hz : thetaCoeff z ≠ 0) :
    ∃ Y : ℕ, Y % 2 = 1 ∧ Y % 3 ≠ 0 ∧ ((Y : ℚ) ^ 2 + 5) / 12 = z := by
  by_contra hcon
  refine hz (finsum_eq_zero_of_forall_eq_zero fun W => if_neg fun h => hcon
    ⟨W.natAbs, by omega, by omega, ?_⟩)
  have : ((W.natAbs : ℕ) : ℚ) ^ 2 = (W : ℚ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [this]
  linarith [h.2.2]

/-- The coefficients of the theta series are not negative. -/
theorem thetaCoeff_nonneg (z : ℚ) : 0 ≤ thetaCoeff z :=
  finsum_nonneg fun W => by split_ifs <;> norm_num

/-- The theta series converges for `|q| < 1`. -/
theorem summable_thetaCoeff {h : ℝ} (hh : h < 0) :
    Summable fun z : ℚ => (thetaCoeff z : ℝ) * Real.exp (z * h) := by
  have hinj : Function.Injective fun Y : ℕ => ((Y : ℚ) ^ 2 + 5) / 12 := fun Y Y' e => by
    have h1 : (Y : ℚ) ^ 2 = (Y' : ℚ) ^ 2 := by
      have : ((Y : ℚ) ^ 2 + 5) / 12 = ((Y' : ℚ) ^ 2 + 5) / 12 := e
      linarith
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg Y) (Nat.cast_nonneg Y')).1 h1
  refine (hinj.summable_iff fun z hz => ?_).1 ?_
  · have : thetaCoeff z = 0 := by
      by_contra hne
      obtain ⟨Y, -, -, hY⟩ := exists_of_thetaCoeff_ne_zero hne
      exact hz ⟨Y, hY⟩
    rw [this, Rat.cast_zero, zero_mul]
  · refine Summable.of_nonneg_of_le (fun Y => ?_) (fun Y => ?_) (summable_geometric_of_lt_one
      (Real.exp_pos (h / 12)).le (Real.exp_lt_one_iff.2 (by linarith)))
    · exact mul_nonneg (by exact_mod_cast thetaCoeff_nonneg _) (Real.exp_pos _).le
    · have h1 : thetaCoeff (((Y : ℚ) ^ 2 + 5) / 12) ≤ 1 := by
        by_cases hY : thetaCoeff (((Y : ℚ) ^ 2 + 5) / 12) = 0
        · rw [hY]
          exact zero_le_one
        · obtain ⟨Y', h2, h3, hY'⟩ := exists_of_thetaCoeff_ne_zero hY
          have := thetaCoeff_sq (Y := (Y' : ℤ)) (by omega) (by omega)
          rw [Int.cast_natCast, hY'] at this
          rw [this]
          norm_num
      have h2 : ((((Y : ℚ) ^ 2 + 5) / 12 : ℚ) : ℝ) * h ≤ Y * (h / 12) := by
        push_cast
        have h3 : (Y : ℝ) ≤ (Y : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero Y
        nlinarith
      calc (thetaCoeff (((Y : ℚ) ^ 2 + 5) / 12) : ℝ) *
            Real.exp (((((Y : ℚ) ^ 2 + 5) / 12 : ℚ) : ℝ) * h)
          ≤ 1 * Real.exp (Y * (h / 12)) :=
            mul_le_mul (by exact_mod_cast h1) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le zero_le_one
        _ = Real.exp (h / 12) ^ Y := by rw [one_mul, Real.exp_nat_mul]

/-- The theta series is unbounded near `q = 1`. -/
theorem eventually_le_tsum_thetaCoeff (K : ℝ) :
    ∀ᶠ h in 𝓝[<] (0 : ℝ), K ≤ ∑' z : ℚ, (thetaCoeff z : ℝ) * Real.exp (z * h) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * K)
  set z : ℕ → ℚ := fun j => (((6 * j + 1 : ℤ) : ℚ) ^ 2 + 5) / 12 with hz
  have hinj : Function.Injective z := fun j j' e => by
    have h1 : (((6 * j + 1 : ℤ) : ℚ)) ^ 2 = (((6 * j' + 1 : ℤ) : ℚ)) ^ 2 := by
      simp only [hz] at e
      linarith
    have h2 : (6 * j + 1 : ℤ) ^ 2 = (6 * j' + 1) ^ 2 := by exact_mod_cast h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h <;> omega
  have hlim : Tendsto (fun h : ℝ => ∑ j ∈ Finset.range J, (1 / 2 : ℝ) * Real.exp (z j * h))
      (𝓝[<] 0) (𝓝 (J / 2)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp
    ring
  filter_upwards [hlim.eventually_const_lt (show K < J / 2 by linarith), self_mem_nhdsWithin]
    with h h1 h2
  refine h1.le.trans ?_
  have h3 := (summable_thetaCoeff h2).sum_le_tsum ((Finset.range J).map ⟨z, hinj⟩) fun i _ =>
    mul_nonneg (by exact_mod_cast thetaCoeff_nonneg i) (Real.exp_pos _).le
  rw [Finset.sum_map] at h3
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h3
  rw [Function.Embedding.coeFn_mk, thetaCoeff_sq (by omega) (by omega)]
  norm_num

/-- A shift of the coefficients multiplies the sum by a power of `q`. -/
theorem hasSum_shift {c : ℚ → ℝ} {h S : ℝ} (hc : HasSum (fun z : ℚ => c z * Real.exp (z * h)) S)
    (s : ℚ) : HasSum (fun y : ℚ => c (y + s) * Real.exp (y * h)) (Real.exp (-(s * h)) * S) := by
  have h1 := ((Equiv.addRight s).hasSum_iff.2 hc).mul_left (Real.exp (-(s * h)))
  refine cast (congrArg (fun g => HasSum g _) (funext fun y => ?_)) h1
  have h2 : (y : ℝ) * h = -(s * h) + (y + s) * h := by ring
  rw [Function.comp_apply, Equiv.coe_addRight, h2, Real.exp_add]
  push_cast
  ring

/-- **No series with a limit at `q = 1` is, up to a quotient of quantum integers, the theta
series.** -/
theorem false_of_theta_eq {f : HahnSeries ℚ ℚ} {a : ℝ}
    (hf : ∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ => (f.coeff e : ℝ) * Real.exp ((e : ℝ) * h))
    (ha : Tendsto (fun h : ℝ => evalExp f h) (𝓝[<] 0) (𝓝 a)) {m : ℕ} {γ κ : ℚ} (h : ∀ y, thetaCoeff (y + 1 / 2) - thetaCoeff (y + -(1 / 2)) =
      κ * (f.coeff (y + (γ - m / 2)) - f.coeff (y + (γ + m / 2)))) : False := by
  obtain ⟨B, hB⟩ := (ha.isBigO_one ℝ).bound
  set K : ℝ := |(κ : ℝ)| * B * Real.exp |(γ : ℝ)| * (m * Real.exp (m / 2)) with hK
  have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), -1 < t :=
    nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num))
  obtain ⟨t, ⟨⟨⟨hsum, hBt⟩, hT⟩, ht1⟩, ht0⟩ := ((((hf.and hB).and
    (eventually_le_tsum_thetaCoeff (K + 1))).and h1).and self_mem_nhdsWithin).exists
  set T := ∑' z : ℚ, (thetaCoeff z : ℝ) * Real.exp (z * t) with hTdef
  have hθ : HasSum (fun z : ℚ => (thetaCoeff z : ℝ) * Real.exp (z * t)) T :=
    (summable_thetaCoeff ht0).hasSum
  have hF : HasSum (fun e : ℚ => (f.coeff e : ℝ) * Real.exp (e * t)) (evalExp f t) :=
    hasSum_evalExp hsum
  rw [norm_one, mul_one, Real.norm_eq_abs] at hBt
  have heq := ((hasSum_shift hθ (1 / 2)).sub (hasSum_shift hθ (-(1 / 2)))).unique
    (cast (congrArg (fun g => HasSum g _) (funext fun y => ?_))
      (((hasSum_shift hF (γ - m / 2)).sub (hasSum_shift hF (γ + m / 2))).mul_left (κ : ℝ)))
  · have e1 : Real.exp (-(((1 / 2 : ℚ) : ℝ) * t)) = Real.exp (-t / 2) := by
      push_cast
      ring_nf
    have e2 : Real.exp (-(((-(1 / 2) : ℚ) : ℝ) * t)) = Real.exp (-(-t / 2)) := by
      push_cast
      ring_nf
    have e3 : Real.exp (-(((γ - m / 2 : ℚ) : ℝ) * t)) =
        Real.exp (γ * -t) * Real.exp (-(m * -t / 2)) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    have e4 : Real.exp (-(((γ + m / 2 : ℚ) : ℝ) * t)) =
        Real.exp (γ * -t) * Real.exp (m * -t / 2) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [e1, e2, e3, e4] at heq
    -- the two quotients
    have h2 : -t ≤ Real.exp (-t / 2) - Real.exp (-(-t / 2)) := by
      have := Real.self_le_sinh_iff.2 (show 0 ≤ -t / 2 by linarith)
      rw [Real.sinh_eq] at this
      linarith
    have hm : 0 ≤ (m : ℝ) * -t / 2 := by
      have : 0 ≤ -t := by linarith
      positivity
    have h3 : Real.exp (m * -t / 2) - Real.exp (-(m * -t / 2)) ≤ m * Real.exp (m / 2) * -t := by
      have h8 : Real.exp (-(m * -t / 2)) =
          Real.exp (m * -t / 2) * Real.exp (-(m * -t)) := by
        rw [← Real.exp_add]
        ring_nf
      have h9 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(m * -t)))
        (Real.exp_pos (m * -t / 2)).le
      have h10 : Real.exp (m * -t / 2) ≤ Real.exp (m / 2) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ (m : ℝ) * -t by linarith)
      rw [h8]
      linarith
    have h4 : 0 ≤ Real.exp (m * -t / 2) - Real.exp (-(m * -t / 2)) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
    have h5 : Real.exp (γ * -t) ≤ Real.exp |(γ : ℝ)| := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [le_abs_self (γ : ℝ), neg_abs_le (γ : ℝ), abs_nonneg (γ : ℝ)]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hBt
    have h6 : |(κ : ℝ) * (Real.exp (γ * -t) * Real.exp (-(m * -t / 2)) * evalExp f t -
        Real.exp (γ * -t) * Real.exp (m * -t / 2) * evalExp f t)| ≤ K * -t := by
      rw [show (κ : ℝ) * (Real.exp (γ * -t) * Real.exp (-(m * -t / 2)) * evalExp f t -
        Real.exp (γ * -t) * Real.exp (m * -t / 2) * evalExp f t) =
        -(κ * evalExp f t * Real.exp (γ * -t) *
          (Real.exp (m * -t / 2) - Real.exp (-(m * -t / 2)))) by ring, abs_neg, abs_mul, abs_mul,
        abs_mul, abs_of_nonneg h4, abs_of_pos (Real.exp_pos _), hK, mul_assoc _ _ (-t)]
      gcongr
    have h7 := (le_abs_self _).trans h6
    rw [← heq] at h7
    have hK0 : 0 ≤ K := by positivity
    have hT0 : 0 ≤ T := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hT0]
  · rw [← sub_mul, ← sub_mul, ← mul_assoc]
    congr 1
    exact_mod_cast (h y).symm

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

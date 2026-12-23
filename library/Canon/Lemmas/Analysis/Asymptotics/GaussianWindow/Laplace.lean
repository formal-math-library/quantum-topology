/-
Laplace's method for sums over a shifted lattice.
-/
import Canon.Lemmas.Analysis.Asymptotics.GaussianWindow.ShiftedSum

/-!
# Laplace's method over a shifted lattice

Let `f` have a critical point `θ` with `f'' θ = -2 a < 0` and let `b i` be smooth near `θ`.  Near
`θ` the sum of `exp ((f λ - f θ) / h + ∑ h ^ i b i λ)` over the points `λ = h (j - s)`, `j` an
integer, is `h ^ (-1/2)` times a series in `h`, uniformly in the shift `s`.  Derivatives are given
as towers of functions, each the derivative of the one before.

## Main results

* `GaussianWindow.exists_laplaceSum_expansion`: the expansion, with its leading coefficient.
-/

noncomputable section

namespace GaussianWindow

open Finset Filter Topology
open scoped Nat

/-- The exponent at the sample point `θ + η t`, less the Gaussian. -/
def laplaceExponent (f : ℝ → ℝ) (b : ℕ → ℝ → ℝ) (θ a : ℝ) (K : ℕ) (η t : ℝ) : ℝ :=
  (f (θ + η * t) - f θ) / η ^ 2 + a * t ^ 2 + ∑ i ∈ range (K + 1), η ^ (2 * i) * b i (θ + η * t)

/-- On the window the increment `η t` is small with `η`. -/
theorem abs_mul_le_of_window {η t ρ : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hρ : 0 < ρ) (hη : η < ρ ^ 4)
    (hw : η * t ^ 4 ≤ 1) : |η * t| ≤ ρ := by
  by_contra! h
  have h2 := pow_lt_pow_left₀ h hρ.le (n := 4) (by norm_num)
  rw [Even.pow_abs ⟨2, rfl⟩, mul_pow, show η ^ 4 * t ^ 4 = η ^ 3 * (η * t ^ 4) by ring] at h2
  have h3 : η ^ 3 * (η * t ^ 4) ≤ η :=
    (mul_le_of_le_one_right (by positivity) hw).trans (pow_le_of_le_one h0.le h1 (by norm_num))
  linarith

/-- On the window `η (1 + |t|) ^ 3` is bounded. -/
theorem mul_one_add_abs_pow_three_le {η t : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hw : η * t ^ 4 ≤ 1) :
    η * (1 + |t|) ^ 3 ≤ 12 := by
  have ht := abs_nonneg t
  have h3 : |t| ^ 3 ≤ 1 + t ^ 4 := by
    rw [← Even.pow_abs (show Even 4 by decide) t]
    rcases le_total |t| 1 with h | h
    · linarith [pow_le_one₀ (n := 3) ht h, pow_nonneg ht 4]
    · linarith [pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)]
  have h13 : (1 + |t|) ^ 3 ≤ 4 * (1 + |t| ^ 3) := by
    nlinarith [mul_nonneg (sq_nonneg (|t| - 1)) (show (0 : ℝ) ≤ 1 + |t| by positivity)]
  have := mul_le_mul_of_nonneg_left (h13.trans (show 4 * (1 + |t| ^ 3) ≤ 4 * (2 + t ^ 4) by
    linarith)) h0.le
  linarith

variable {F : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ → ℝ} {θ a ρ : ℝ}

/-- Taylor's bound on the window about the centre of a tower. -/
theorem exists_taylor_window {g : ℕ → ℝ → ℝ} (hρ : 0 < ρ)
    (hg : ∀ j, ∀ x ∈ Set.Icc (θ - ρ) (θ + ρ), HasDerivAt (g j) (g (j + 1) x) x) (M : ℕ) :
    ∃ C η₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η t : ℝ, 0 < η → η < η₀ → η * t ^ 4 ≤ 1 →
      |g 0 (θ + η * t) - ∑ i ∈ range M, (η * t) ^ i / i ! * g i θ| ≤
        C * η ^ M * (1 + |t|) ^ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn fun x hx =>
    (hg M x hx).continuousAt.continuousWithinAt
  refine ⟨max C 0, min 1 (ρ ^ 4), le_max_right _ _, lt_min one_pos (pow_pos hρ 4), min_le_left _ _,
    fun η t h0 h1 hw => ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_mul_le_of_window h0 (h1.le.trans (min_le_left _ _)) hρ
    (h1.trans_le (min_le_right _ _)) hw)
  have h := EulerMaclaurin.abs_sub_taylor_le hg (x := θ) ⟨by linarith, by linarith⟩ M 0 (max C 0)
    (fun y hy => by rw [zero_add]; exact (hC y hy).trans (le_max_left _ _))
    (η * t) ⟨by linarith, by linarith⟩
  simp only [zero_add] at h
  refine h.trans ?_
  rw [abs_mul, abs_of_pos h0, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) (by linarith) M) (by positivity)

/-- The exponent is bounded by `η (1 + |t|) ^ 3` once its value at the centre is removed. -/
theorem exists_laplaceExponent_sub_le (hρ : 0 < ρ)
    (hF : ∀ j, ∀ x ∈ Set.Icc (θ - ρ) (θ + ρ), HasDerivAt (F j) (F (j + 1) x) x)
    (hB : ∀ i j, ∀ x ∈ Set.Icc (θ - ρ) (θ + ρ), HasDerivAt (B i j) (B i (j + 1) x) x)
    (hF1 : F 1 θ = 0) (hF2 : F 2 θ = -(2 * a)) (K : ℕ) :
    ∃ C η₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η t : ℝ, 0 < η → η < η₀ → η * t ^ 4 ≤ 1 →
      |laplaceExponent (F 0) (fun i => B i 0) θ a K η t - B 0 0 θ| ≤
        C * η * (1 + |t|) ^ 3 := by
  obtain ⟨C₀, η₀, hC₀, hη₀, hη₀1, h₀⟩ := exists_taylor_window hρ hF 3
  obtain ⟨C₁, η₁, hC₁, hη₁, -, h₁⟩ := exists_taylor_window hρ (hB 0) 1
  choose D ν hD hν hν1 hd using fun i => exists_taylor_window hρ (hB (i + 1)) 0
  obtain ⟨μ, hμ, hμi⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ i ∈ range K, μ ≤ ν i := by
    clear h₀ h₁ hd
    induction K with
    | zero => exact ⟨1, one_pos, by simp⟩
    | succ K ih =>
      obtain ⟨μ, hμ, h⟩ := ih
      refine ⟨min μ (ν K), lt_min hμ (hν K), fun i hi => ?_⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 hi)) with h' | h'
      · exact (min_le_left _ _).trans (h i (mem_range.2 h'))
      · exact h' ▸ min_le_right _ _
  refine ⟨C₀ + C₁ + ∑ i ∈ range K, D i, min (min η₀ η₁) μ, add_nonneg (add_nonneg hC₀ hC₁)
    (sum_nonneg fun i _ => hD i), lt_min (lt_min hη₀ hη₁) hμ,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hη₀1, fun η t h0 hη hw => ?_⟩
  have e0 : η < η₀ := hη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη1 : η ≤ 1 := e0.le.trans hη₀1
  have hp : 1 ≤ (1 + |t|) := one_le_one_add_abs t
  have t0 := h₀ η t h0 e0 hw
  have t1 := h₁ η t h0 (hη.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hw
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one, one_mul, hF1, hF2, mul_zero, add_zero] at t0 t1
  have b0 : |(F 0 (θ + η * t) - F 0 θ) / η ^ 2 + a * t ^ 2| ≤ C₀ * η * (1 + |t|) ^ 3 := by
    rw [show (F 0 (θ + η * t) - F 0 θ) / η ^ 2 + a * t ^ 2 =
      (F 0 (θ + η * t) - (F 0 θ + (η * t) ^ 2 / 2 * -(2 * a))) / η ^ 2 by field_simp; ring,
      abs_div, abs_of_pos (pow_pos h0 2), div_le_iff₀ (pow_pos h0 2)]
    exact t0.trans (le_of_eq (by ring))
  have b1 : |B 0 0 (θ + η * t) - B 0 0 θ| ≤ C₁ * η * (1 + |t|) ^ 3 :=
    t1.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hp (by norm_num)) (mul_nonneg hC₁ h0.le))
  have b2 : |∑ i ∈ range K, η ^ (2 * (i + 1)) * B (i + 1) 0 (θ + η * t)| ≤
      (∑ i ∈ range K, D i) * η * (1 + |t|) ^ 3 := by
    rw [sum_mul, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have h := hd i η t h0 (hη.trans_le ((min_le_right _ _).trans (hμi i hi))) hw
    simp only [range_zero, sum_empty, sub_zero, pow_zero, mul_one] at h
    rw [abs_mul, abs_pow, abs_of_pos h0, mul_comm (D i) η]
    calc η ^ (2 * (i + 1)) * |B (i + 1) 0 (θ + η * t)| ≤ η * D i :=
          mul_le_mul (pow_le_of_le_one h0.le hη1 (by omega)) h (abs_nonneg _) h0.le
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg h0.le (hD i)) (one_le_pow₀ hp)
  have e : laplaceExponent (F 0) (fun i => B i 0) θ a K η t - B 0 0 θ =
      ((F 0 (θ + η * t) - F 0 θ) / η ^ 2 + a * t ^ 2) + (B 0 0 (θ + η * t) - B 0 0 θ) +
        ∑ i ∈ range K, η ^ (2 * (i + 1)) * B (i + 1) 0 (θ + η * t) := by
    rw [laplaceExponent, sum_range_succ' (fun i => η ^ (2 * i) * B i 0 (θ + η * t)) K]
    simp
    ring
  rw [e, add_mul, add_mul, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b0 b1)) b2)

/-- The exponent has expansions of every order. -/
theorem hasExpansion_laplaceExponent (hρ : 0 < ρ)
    (hF : ∀ j, ∀ x ∈ Set.Icc (θ - ρ) (θ + ρ), HasDerivAt (F j) (F (j + 1) x) x)
    (hB : ∀ i j, ∀ x ∈ Set.Icc (θ - ρ) (θ + ρ), HasDerivAt (B i j) (B i (j + 1) x) x)
    (hF1 : F 1 θ = 0) (hF2 : F 2 θ = -(2 * a)) (K L : ℕ) :
    HasExpansion L (laplaceExponent (F 0) (fun i => B i 0) θ a K) := by
  have h0 : HasExpansion L fun η t => (F 0 (θ + η * t) - F 0 θ) / η ^ 2 + a * t ^ 2 := by
    obtain ⟨C, η₀, hC, hη₀, hη₀1, h⟩ := exists_taylor_window hρ hF (3 + L)
    refine (HasExpansion.sum (range L) (F := fun k η t =>
      F (3 + k) θ / (3 + k) ! * (η ^ (k + 1) * t ^ (3 + k))) fun k _ =>
        (HasExpansion.pow_mul_pow ⟨k + 2, by omega⟩).const_mul _).congr ?_
    refine IsBound.of_le (C := C) (D := 3 + L) hη₀ fun η t hη hη' hw => ?_
    have ht := h η t hη hη' hw
    have hη1 : η ≤ 1 := hη'.le.trans hη₀1
    have e : (F 0 (θ + η * t) - F 0 θ) / η ^ 2 + a * t ^ 2 -
        ∑ k ∈ range L, F (3 + k) θ / (3 + k) ! * (η ^ (k + 1) * t ^ (3 + k)) =
        (F 0 (θ + η * t) - ∑ i ∈ range (3 + L), (η * t) ^ i / i ! * F i θ) / η ^ 2 := by
      have e' : ∑ k ∈ range L, (η * t) ^ (3 + k) / ((3 + k) ! : ℝ) * F (3 + k) θ =
          η ^ 2 * ∑ k ∈ range L, F (3 + k) θ / (3 + k) ! * (η ^ (k + 1) * t ^ (3 + k)) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by
          rw [mul_pow, show 3 + k = 2 + (k + 1) by ring, pow_add η]; ring
      rw [sum_range_add (fun i => (η * t) ^ i / (i ! : ℝ) * F i θ) 3 L, e']
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one, one_mul, hF1, hF2, mul_zero, add_zero]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (pow_pos hη 2), div_le_iff₀ (pow_pos hη 2)]
    refine ht.trans ?_
    calc C * η ^ (3 + L) * (1 + |t|) ^ (3 + L) =
          C * η ^ L * (1 + |t|) ^ (3 + L) * η ^ 2 * η := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hη1
  have h1 : ∀ i, HasExpansion L fun η t => η ^ (2 * i) * B i 0 (θ + η * t) := fun i => by
    obtain ⟨C, η₀, hC, hη₀, hη₀1, h⟩ := exists_taylor_window hρ (hB i) L
    refine (HasExpansion.sum (range L) (F := fun k η t =>
      B i k θ / k ! * (η ^ (2 * i + k) * t ^ k)) fun k _ =>
        (HasExpansion.pow_mul_pow ⟨i + k, by omega⟩).const_mul _).congr ?_
    refine IsBound.of_le (C := C) (D := L) hη₀ fun η t hη hη' hw => ?_
    have e : η ^ (2 * i) * B i 0 (θ + η * t) -
        ∑ k ∈ range L, B i k θ / k ! * (η ^ (2 * i + k) * t ^ k) =
        η ^ (2 * i) * (B i 0 (θ + η * t) - ∑ k ∈ range L, (η * t) ^ k / k ! * B i k θ) := by
      rw [mul_sub, mul_sum]
      exact congrArg _ (sum_congr rfl fun k _ => by ring)
    rw [e, abs_mul, abs_pow, abs_of_pos hη]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hη.le (hη'.le.trans hη₀1))).trans
      (h η t hη hη' hw)
  exact h0.add (HasExpansion.sum _ fun i _ => h1 i)

/-- **Laplace's method over a shifted lattice.** -/
theorem exists_laplaceSum_expansion (ha : 0 < a) (hρ : 0 < ρ)
    (hF : ∀ j, ∀ x ∈ Set.Icc (θ - ρ) (θ + ρ), HasDerivAt (F j) (F (j + 1) x) x)
    (hB : ∀ i j, ∀ x ∈ Set.Icc (θ - ρ) (θ + ρ), HasDerivAt (B i j) (B i (j + 1) x) x)
    (hF1 : F 1 θ = 0) (hF2 : F 2 θ = -(2 * a)) (K : ℕ) :
    ∃ (d : ℕ → ℝ) (C h₁ : ℝ), d 0 = Real.exp (B 0 0 θ) * Real.sqrt (Real.pi / a) ∧ 0 < h₁ ∧
      ∀ h s : ℝ, 0 < h → h < h₁ →
        |√h * ∑ j ∈ shiftedWindow √h (s + θ / h),
            Real.exp ((F 0 (h * (j - s)) - F 0 θ) / h +
              ∑ i ∈ range (K + 1), h ^ i * B i 0 (h * (j - s))) -
          ∑ i ∈ range (K + 1), d i * h ^ i| ≤ C * h ^ (K + 1) := by
  set R := laplaceExponent (F 0) (fun i => B i 0) θ a K
  set G : ℝ → ℝ → ℝ := fun η t => Real.exp (R η t) with hG
  set w := Real.exp (B 0 0 θ) with hw
  obtain ⟨C₀, η₀, hC₀, hη₀, hη₀1, hle⟩ := exists_laplaceExponent_sub_le hρ hF hB hF1 hF2 K
  have hb1 : IsBound 1 fun η t => R η t - B 0 0 θ :=
    IsBound.of_le (C := C₀) (D := 3) hη₀ fun η t h0 h1 h2 => by rw [pow_one]; exact hle η t h0 h1 h2
  have hbd : ∀ η t : ℝ, 0 < η → η < η₀ → η * t ^ 4 ≤ 1 → |R η t - B 0 0 θ| ≤ C₀ * 12 :=
    fun η t h0 h1 h2 => (hle η t h0 h1 h2).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_one_add_abs_pow_three_le h0 (h1.le.trans hη₀1) h2) hC₀
  have hR : ∀ L, HasExpansion L fun η t => R η t - B 0 0 θ := fun L =>
    ((hasExpansion_laplaceExponent hρ hF hB hF1 hF2 K L).add
      ((HasExpansion.one L).const_mul (-B 0 0 θ))).congr_eq fun η t _ _ _ => by ring
  have hexp : ∀ L, HasExpansion L G := fun L =>
    (((hR L).exp hb1 hη₀ hbd).const_mul w).congr_eq fun η t _ _ _ => by
      rw [hG, hw, ← Real.exp_add, add_sub_cancel]
  have hG1 : IsBound 1 fun η t => G η t - w := by
    refine IsBound.of_le (C := w * (Real.exp (C₀ * 12) * C₀)) (D := 3) hη₀ fun η t h0 h1 h2 => ?_
    set u := R η t - B 0 0 θ with hu
    have e : G η t - w = w * (Real.exp u - 1) := by
      rw [hG, hw, hu, mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    have hu1 : |Real.exp u - 1| ≤ Real.exp |u| * |u| := by
      have := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 1
      simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one] at this
      rw [show Complex.exp (u : ℂ) - 1 = ((Real.exp u - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at this
      linarith
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _), pow_one, mul_assoc w, mul_assoc w]
    refine mul_le_mul_of_nonneg_left (hu1.trans ?_) (Real.exp_nonneg _)
    rw [mul_assoc (Real.exp _), mul_assoc (Real.exp _)]
    exact mul_le_mul (Real.exp_le_exp.2 (hbd η t h0 h1 h2)) (hle η t h0 h1 h2) (abs_nonneg _)
      (Real.exp_nonneg _)
  obtain ⟨d, C, η₁, hη₁, hd⟩ := exists_shiftedSum_expansion ha (hexp (2 * (K + 1) + 1))
  obtain ⟨C₂, η₂, hη₂, hd0⟩ := exists_abs_shiftedSum_sub_sqrt_le ha hG1
  have hd0' : d 0 = w * Real.sqrt (Real.pi / a) := by
    have hl1 : Tendsto (fun η => shiftedSum a G η 0) (𝓝[>] (0 : ℝ)) (𝓝 (d 0)) := by
      have hlim : Tendsto (fun η : ℝ => ∑ i ∈ range (K + 1), d i * (η ^ 2) ^ i) (𝓝[>] (0 : ℝ))
          (𝓝 (d 0)) := by
        refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
        rw [sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
        simp
      have hz : Tendsto (fun η : ℝ => C * (η ^ 2) ^ (K + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      refine hlim.congr_dist (squeeze_zero_norm' ?_ hz)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hη₁)] with η h0 h1
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
      exact hd η 0 h0 h1
    have hl2 : Tendsto (fun η => shiftedSum a G η 0) (𝓝[>] (0 : ℝ))
        (𝓝 (w * Real.sqrt (Real.pi / a))) := by
      refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_
        ((Continuous.tendsto' (f := fun η : ℝ => C₂ * η) (by fun_prop) 0 _ (mul_zero _)).mono_left
          nhdsWithin_le_nhds))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hη₂)] with η h0 h1
      exact hd0 η 0 h0 h1
    exact tendsto_nhds_unique hl1 hl2
  refine ⟨d, C, min η₁ 1 ^ 2, hd0', by positivity, fun h s h0 hh => ?_⟩
  have hη : (0 : ℝ) < √h := Real.sqrt_pos.2 h0
  have hη' : √h < η₁ := ((Real.sqrt_lt' (lt_min hη₁ one_pos)).2 hh).trans_le (min_le_left _ _)
  have hsq : √h ^ 2 = h := Real.sq_sqrt h0.le
  have := hd √h (s + θ / h) hη hη'
  simp only [hsq] at this
  refine le_trans (le_of_eq (congrArg _ (congrArg (· - _) ?_))) this
  rw [shiftedSum]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  have hpt : θ + √h * shiftedPoint √h (s + θ / h) j = h * (j - s) := by
    rw [shiftedPoint, ← mul_assoc, ← sq, hsq]
    field_simp
    ring
  rw [hG, ← Real.exp_add]
  simp only [R, laplaceExponent, hpt, pow_mul, hsq]
  congr 1
  ring

end GaussianWindow

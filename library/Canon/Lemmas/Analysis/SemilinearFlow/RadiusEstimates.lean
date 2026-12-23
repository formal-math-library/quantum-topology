/-
Radii on a hill: estimates.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Canon.Lemmas.Analysis.SemilinearFlow.GrowingTerm
import Canon.Lemmas.Analysis.SemilinearFlow.Radius

/-!
# Estimates for radii on a hill

The radii on a hill of width `δ` come near the zeros of the rate at which the term of the hill
grows.  They and the term depend on the rates in a Lipschitz way, for all times.

## Main results

* `SemilinearFlow.exists_forall_isRadiusOn_Ici`: radii which come down to a hill.
* `SemilinearFlow.exists_isRadiusOn_univ`: radii on the side of a hill.
* `SemilinearFlow.exists_forall_isRadiusOn_univ`: radii which cross a hill.
-/

open Filter Metric Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace SemilinearFlow

private theorem exp_log_half_sq {s : ℝ} (hs : 0 < s) : Real.exp (Real.log s / 2) ^ 2 = s := by
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.exp_log hs]

private theorem exp_sq_lt_iff {s x : ℝ} (hs : 0 < s) :
    Real.exp x ^ 2 < s ↔ x < Real.log s / 2 := by
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.lt_log_iff_exp_lt hs, lt_div_iff₀' two_pos]

private theorem lt_exp_sq_iff {s x : ℝ} (hs : 0 < s) :
    s < Real.exp x ^ 2 ↔ Real.log s / 2 < x := by
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.log_lt_iff_lt_exp hs, div_lt_iff₀' two_pos]

/-- A function which falls while it is positive reaches zero. -/
private theorem exists_eq_zero_of_deriv_le {x v : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v t) (Ici 0) t) (h0 : 0 ≤ x 0)
    (h : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x t → v t < -l) :
    ∃ τ ∈ Icc 0 (x 0 / l), x τ = 0 ∧ ∀ t ∈ Icc 0 τ, 0 ≤ x t := by
  have ht₁ : 0 ≤ x 0 / l := by positivity
  have h1 : x (x 0 / l) ≤ 0 := by
    refine (le_of_hasDerivWithinAt (t₁ := x 0 / l) (B := fun t => x 0 - l * t) (B' := fun _ => -l)
      (fun s hs => hx s hs.1) (fun s _ => ?_) (by simp) (fun s hs e => h s hs.1 ?_) _
        ⟨ht₁, le_rfl⟩).trans_eq ?_
    · simpa using ((hasDerivWithinAt_id s (Ici 0)).const_mul l).const_sub (x 0)
    · have := (le_div_iff₀' hl).1 hs.2
      rw [e]
      linarith
    · rw [mul_div_cancel₀ _ hl.ne', sub_self]
  have hc : ContinuousOn x (Icc 0 (x 0 / l)) := fun s hs =>
    (hx s hs.1).continuousWithinAt.mono fun _ h => h.1
  obtain ⟨τ, ⟨hτ, hτ'⟩, hτ''⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left).exists_isLeast
    ⟨x 0 / l, ⟨ht₁, le_rfl⟩, h1⟩
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc' hτ.1 (hc.mono (Icc_subset_Icc_right hτ.2))
    ⟨hτ', h0⟩
  obtain rfl : τ = z := le_antisymm (hτ'' ⟨⟨hz.1, hz.2.trans hτ.2⟩, hz'.le⟩) hz.2
  refine ⟨τ, hτ, hz', fun t ht => ?_⟩
  by_contra! h3
  obtain rfl : τ = t := le_antisymm (hτ'' ⟨⟨ht.1, ht.2.trans hτ.2⟩, h3.le⟩) ht.2
  exact h3.ne hz'

private theorem log_sub_log_le {c x y m : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y)
    (h : |x - y| ≤ m) : Real.log x - Real.log y ≤ m / c := by
  have hy0 := hc.trans_le hy
  rw [← Real.log_div (hc.trans_le hx).ne' hy0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hc.trans_le hx) hy0)).trans ?_
  rw [div_sub_one hy0.ne']
  exact div_le_div₀ ((abs_nonneg _).trans h) ((le_abs_self _).trans h) hc hy

variable {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
include hk

private theorem deriv_comp_exp (x : ℝ) : deriv (fun x => k (Real.exp x ^ 2)) x =
    deriv k (Real.exp x ^ 2) * (2 * Real.exp x ^ 2) := by
  refine (((hk.differentiable (by simp)) _).hasDerivAt.comp x
    ((Real.hasDerivAt_exp x).pow 2)).deriv.trans ?_
  simp only [Pi.pow_apply]
  ring

/-- Radii and their velocities depend on the logarithms of the radii in a Lipschitz way. -/
theorem exists_abs_sub_le_of_log (p q A : ℝ) : ∃ C, ∀ δ > 0, ∀ {r r' l l' m : ℝ}, 0 < r → 0 < r' →
    Real.log (r / δ) ∈ Icc p q → Real.log (r' / δ) ∈ Icc p q → |l'| ≤ A → |l - l'| ≤ m →
    |Real.log (r / δ) - Real.log (r' / δ)| ≤ m → |r - r'| ≤ C * δ * m ∧
      |(l + k (r ^ 2 / δ ^ 2)) * r - (l' + k (r' ^ 2 / δ ^ 2)) * r'| ≤ C * δ * m := by
  have hK : ContDiff ℝ 1 fun x => k (Real.exp x ^ 2) * Real.exp x :=
    ((hk.of_le (by norm_cast)).comp (Real.contDiff_exp.pow 2)).mul Real.contDiff_exp
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn
    (hK.continuous_deriv le_rfl).continuousOn
  have h1 {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) :
      |Real.exp x - Real.exp y| ≤ Real.exp q * |x - y| :=
    (convex_Icc p q).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => Real.differentiable_exp z) (fun z hz => by
        rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos z).le]
        exact Real.exp_le_exp.2 hz.2) hy hx
  have h2 {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) :
      |k (Real.exp x ^ 2) * Real.exp x - k (Real.exp y ^ 2) * Real.exp y| ≤ C * |x - y| :=
    (convex_Icc p q).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hK.differentiable one_ne_zero z) hC hy hx
  refine ⟨Real.exp q * (1 + A) + |C|, fun δ hδ {r r' l l' m} hr hr' hx hx' hA hl hm => ?_⟩
  have h3 {r : ℝ} (hr : 0 < r) : ∃ x, r = δ * Real.exp x ∧ Real.log (r / δ) = x :=
    ⟨_, by rw [Real.exp_log (div_pos hr hδ), mul_div_cancel₀ _ hδ.ne'], rfl⟩
  obtain ⟨x, rfl, hx1⟩ := h3 hr
  obtain ⟨y, rfl, hy1⟩ := h3 hr'
  rw [hx1] at hx hm
  rw [hy1] at hx' hm
  have h4 (x : ℝ) : (δ * Real.exp x) ^ 2 / δ ^ 2 = Real.exp x ^ 2 := by field_simp
  have hm0 := (abs_nonneg _).trans hm
  have hA0 := (abs_nonneg _).trans hA
  have h5 := (h1 hx hx').trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos q).le)
  have h6 := (h2 hx hx').trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hm (abs_nonneg C)))
  rw [h4, h4]
  constructor
  · rw [← mul_sub, abs_mul, abs_of_pos hδ]
    have h7 : 0 ≤ (Real.exp q * A + |C|) * m := by positivity
    nlinarith
  · have h7 : (l + k (Real.exp x ^ 2)) * (δ * Real.exp x) - (l' + k (Real.exp y ^ 2)) *
        (δ * Real.exp y) = δ * ((l - l') * Real.exp x + l' * (Real.exp x - Real.exp y) +
          (k (Real.exp x ^ 2) * Real.exp x - k (Real.exp y ^ 2) * Real.exp y)) := by ring
    have h8 : |(l - l') * Real.exp x| ≤ m * Real.exp q := by
      rw [abs_mul, abs_of_pos (Real.exp_pos x)]
      exact mul_le_mul hl (Real.exp_le_exp.2 hx.2) (Real.exp_pos x).le hm0
    have h9 : |l' * (Real.exp x - Real.exp y)| ≤ A * (Real.exp q * m) := by
      rw [abs_mul]
      exact mul_le_mul hA h5 (abs_nonneg _) hA0
    rw [h7, abs_mul, abs_of_pos hδ]
    have h10 := (abs_add_three ((l - l') * Real.exp x) (l' * (Real.exp x - Real.exp y))
      (k (Real.exp x ^ 2) * Real.exp x - k (Real.exp y ^ 2) * Real.exp y)).trans
        (add_le_add (add_le_add h8 h9) h6)
    exact (mul_le_mul_of_nonneg_left h10 hδ.le).trans_eq (by ring)

/-- **Radii which come down to a hill.**  For a low hill the radii come near the stable value, and
the term of the hill is small and depends on the radii in a Lipschitz way with a small constant. -/
theorem exists_forall_isRadiusOn_Ici (h1 : ∀ x, 1 ≤ x → k x = 0) {s l : ℝ} (hs : s ∈ Ioo 0 1)
    (hl : 0 < l) (hks : k s = -l) (hd : 0 < deriv k s) (hgt : ∀ x, s < x → -l < k x)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ η > 0, ∀ c > 0, ∀ C, ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ {Λ Λ' r r' : ℝ → ℝ} {m : ℝ},
      IsRadiusOn k δ Λ (Ici 0) r → IsRadiusOn k δ Λ' (Ici 0) r' → r 0 ∈ Icc c C → r' 0 ∈ Icc c C →
      |r 0 - r' 0| ≤ m →
      (∀ t, 0 ≤ t → |Λ t - l| ≤ η ∧ |Λ' t - l| ≤ η ∧ |Λ t - Λ' t| ≤ m) →
      (∀ᶠ t in atTop, |r t ^ 2 / δ ^ 2 - s| < ν) ∧ ∀ t, 0 ≤ t →
        |k (r t ^ 2 / δ ^ 2) * r t| ≤ ε ∧
        |k (r t ^ 2 / δ ^ 2) * r t - k (r' t ^ 2 / δ ^ 2) * r' t| ≤ ε * m := by
  set K : ℝ → ℝ := fun x => k (Real.exp x ^ 2) with hKdef
  have hK : ContDiff ℝ 1 K := (hk.of_le (by norm_cast)).comp (Real.contDiff_exp.pow 2)
  have hK0 {x : ℝ} (hx : 0 ≤ x) : K x = 0 := h1 _ (one_le_pow₀ (Real.one_le_exp hx))
  obtain ⟨L, hL, hL'⟩ := exists_lipschitzWith_comp_exp (g := fun x => k (x ^ 2) * x)
    (((hk.of_le (by norm_cast)).comp (contDiff_id.pow 2)).mul contDiff_id)
    fun x hx => by rw [h1 _ (one_le_pow₀ hx), zero_mul]
  have ha : Real.log s / 2 < 0 := by linarith [Real.log_neg hs.1 hs.2]
  obtain ⟨ν₁, hν₁, hlim⟩ : ∃ ν' > 0, ∀ x, |x - Real.log s / 2| < ν' → |Real.exp x ^ 2 - s| < ν := by
    have h3 : ContinuousAt (fun x => Real.exp x ^ 2) (Real.log s / 2) := by fun_prop
    obtain ⟨r, hr, h4⟩ := Metric.continuousAt_iff.1 h3 ν hν
    refine ⟨r, hr, fun x hx => ?_⟩
    have h5 := h4 (show dist x _ < r from hx)
    rwa [exp_log_half_sq hs.1] at h5
  obtain ⟨η, hη, C₁, H⟩ := exists_attracted hK (ha.trans one_pos) (l := l)
    (by simp only [K, exp_log_half_sq hs.1, hks]) (by
      have := hs.1
      rw [hKdef, deriv_comp_exp hk, exp_log_half_sq hs.1]
      positivity) (fun x hx => hgt _ ((lt_exp_sq_iff hs.1).2 hx.1)) hν₁
  refine ⟨min η (l / 3), by positivity, fun c hc C ε hε => ?_⟩
  set M : ℝ → ℝ := fun δ => 1 + 1 / c + 2 / l * (Real.log C - Real.log δ) with hM
  have hlimM : Tendsto (fun δ => L * (|C₁| + 2) * (δ * M δ)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun δ => L * (|C₁| + 2) *
        (δ * (1 + 1 / c + 2 / l * Real.log C) - 2 / l * (δ * Real.log δ)) := by
      have := Real.continuous_mul_log
      fun_prop
    refine ((h3.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr fun δ => ?_
    simp only [hM]
    ring
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc),
    hlimM.eventually_le_const hε] with δ hδ hδc hδε Λ Λ' r r' m hr hr' h0 h0' hm hΛ
  replace hδ : 0 < δ := hδ
  replace hδc : δ < c := hδc
  have hCc : c ≤ C := h0.1.trans h0.2
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hm
  have hl' {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ (Ici 0) r) (t) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun t => Real.log (r t / δ)) (-(Λ t + K (Real.log (r t / δ)))) (Ici 0) t :=
    hr.hasDerivWithinAt_log hδ ht
  -- the time at which a radius reaches the hill
  have hτ {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ (Ici 0) r) (h0 : r 0 ∈ Icc c C)
      (hΛ : ∀ t, 0 ≤ t → |Λ t - l| ≤ min η (l / 3)) : ∃ τ, 0 ≤ τ ∧ 1 + 1 / c + τ ≤ M δ ∧
      Real.log (r τ / δ) = 0 ∧ ∀ t ∈ Icc 0 τ, 0 ≤ Real.log (r t / δ) := by
    have h2 : Real.log (r 0 / δ) ≤ Real.log C - Real.log δ := by
      rw [Real.log_div (hc.trans_le h0.1).ne' hδ.ne']
      exact sub_le_sub_right (Real.log_le_log (hc.trans_le h0.1) h0.2) _
    obtain ⟨τ, hτ, h3, h4⟩ := exists_eq_zero_of_deriv_le (half_pos hl) (hl' hr)
      (Real.log_nonneg ((one_le_div hδ).2 (hδc.le.trans h0.1))) fun t ht h => by
        rw [hK0 h, add_zero]
        linarith [(abs_le.1 (hΛ t ht)).1, min_le_right η (l / 3)]
    refine ⟨τ, hτ.1, ?_, h3, h4⟩
    have h5 : Real.log (r 0 / δ) / (l / 2) ≤ 2 / l * (Real.log C - Real.log δ) := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [hτ.2]
  obtain ⟨τ, hτ0, hτM, hτe, hτp⟩ := hτ hr h0 fun t ht => (hΛ t ht).1
  obtain ⟨τ', hτ0', hτM', hτe', hτp'⟩ := hτ hr' h0' fun t ht => (hΛ t ht).2.1
  have hmono {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ (Ici 0) r) {τ : ℝ} (hτ : 0 ≤ τ) (t)
      (ht : t ∈ Ici τ) : HasDerivWithinAt (fun t => Real.log (r t / δ))
        (-(Λ t + K (Real.log (r t / δ)))) (Ici τ) t :=
    (hl' hr t (hτ.trans ht)).mono (Ici_subset_Ici.2 hτ)
  have h01 {x : ℝ} (hx : x ∈ Icc 0 1) : x ∈ Icc (Real.log s / 2) 1 := ⟨ha.le.trans hx.1, hx.2⟩
  have hc0 : 0 < 1 / c := one_div_pos.2 hc
  have hM1 : 1 ≤ M δ := by linarith
  refine ⟨?_, fun t ht => ?_⟩
  · have h3 := (H (m := 0) (hmono hr hτ0) (hmono hr hτ0) (h01 (by simp [hτe])) (h01 (by simp [hτe]))
      (by simp) fun t ht => have h3 := (hΛ t (hτ0.trans ht)).1.trans (min_le_left _ _)
        ⟨h3, h3, by simp⟩).1
    filter_upwards [h3, Ici_mem_atTop 0] with t ht ht0
    have h4 := hlim _ ht
    rwa [Real.exp_log (div_pos (hr.pos t ht0) hδ), div_pow] at h4
  set F : ℝ → ℝ := fun x => k (Real.exp x ^ 2) * Real.exp x with hF
  have hF' {r : ℝ} (hr : 0 < r) : k (r ^ 2 / δ ^ 2) * r = δ * F (Real.log (r / δ)) := by
    simp only [hF]
    rw [Real.exp_log (div_pos hr hδ), div_pow]
    field_simp
  have hF0 {x : ℝ} (hx : 0 ≤ x) : F x = 0 := by
    simp only [hF]
    rw [h1 _ (one_le_pow₀ (Real.one_le_exp hx)), zero_mul]
  have hB : 1 ≤ (|C₁| + 2) * M δ := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C₁]) hM1
  have hBε : δ * (L * ((|C₁| + 2) * M δ)) ≤ ε := le_of_eq_of_le (by ring) hδε
  have key : |F (Real.log (r t / δ)) - F (Real.log (r' t / δ))| ≤ L * ((|C₁| + 2) * M δ * m) := by
    rcases le_or_gt t (min τ τ') with h3 | h3
    · rw [hF0 (hτp t ⟨ht, h3.trans (min_le_left _ _)⟩),
        hF0 (hτp' t ⟨ht, h3.trans (min_le_right _ _)⟩), sub_self, abs_zero]
      positivity
    rcases le_or_gt (M δ * m) 1 with h4 | h4
    · have hσ : 0 ≤ min τ τ' := le_min hτ0 hτ0'
      have h5 : |Real.log (r (min τ τ') / δ) - Real.log (r' (min τ τ') / δ)| ≤ M δ * m := by
        have h6 := norm_image_sub_le_of_norm_deriv_le_segment' (C := m)
          (fun t ht => ((hl' hr t ht.1).sub (hl' hr' t ht.1)).mono fun _ h => h.1)
          (fun t ht => ?_) (min τ τ') ⟨hσ, le_rfl⟩
        · have h7 : |Real.log (r 0 / δ) - Real.log (r' 0 / δ)| ≤ m / c := by
            rw [Real.log_div (hc.trans_le h0.1).ne' hδ.ne',
              Real.log_div (hc.trans_le h0'.1).ne' hδ.ne', sub_sub_sub_cancel_right, abs_le',
              neg_sub]
            exact ⟨log_sub_log_le hc h0.1 h0'.1 hm,
              log_sub_log_le hc h0'.1 h0.1 ((abs_sub_comm _ _).trans_le hm)⟩
          have h8 := abs_add_le (Real.log (r (min τ τ') / δ) - Real.log (r' (min τ τ') / δ) -
            (Real.log (r 0 / δ) - Real.log (r' 0 / δ))) (Real.log (r 0 / δ) - Real.log (r' 0 / δ))
          rw [sub_add_cancel] at h8
          refine (h8.trans (add_le_add h6 h7)).trans ?_
          have h9 : m * (min τ τ' - 0) + m / c = (1 / c + min τ τ') * m := by ring
          rw [h9]
          exact mul_le_mul_of_nonneg_right (by linarith [min_le_left τ τ']) hm0
        · have h7 := hK0 (hτp t ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩)
          have h8 := hK0 (hτp' t ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩)
          rw [h7, h8, add_zero, add_zero, neg_sub_neg, norm_sub_rev]
          exact (hΛ t ht.1).2.2
      have h6 : Real.log (r (min τ τ') / δ) ∈ Icc 0 1 ∧ Real.log (r' (min τ τ') / δ) ∈ Icc 0 1 := by
        have h7 := hτp _ ⟨hσ, min_le_left τ τ'⟩
        have h8 := hτp' _ ⟨hσ, min_le_right τ τ'⟩
        have h9 := abs_le.1 (h5.trans h4)
        rcases min_choice τ τ' with h | h
        · rw [h] at h7 h8 h9 ⊢
          rw [hτe] at h9 ⊢
          exact ⟨by simp, h8, by linarith⟩
        · rw [h] at h7 h8 h9 ⊢
          rw [hτe'] at h9 ⊢
          exact ⟨⟨h7, by linarith⟩, by simp⟩
      have h7 := ((H (hmono hr hσ) (hmono hr' hσ) (h01 h6.1) (h01 h6.2) h5 fun t ht => 
        have h := hΛ t (hσ.trans ht)
        ⟨h.1.trans (min_le_left _ _), h.2.1.trans (min_le_left _ _),
          h.2.2.trans (le_mul_of_one_le_left hm0 hM1)⟩).2 t h3.le).2
      refine (hL.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left h7 L.2).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁])
        (mul_nonneg (zero_le_one.trans hM1) hm0)) L.2
    · have h5 := (abs_sub _ _).trans
        (add_le_add (hL' (Real.log (r t / δ))) (hL' (Real.log (r' t / δ))))
      rw [← mul_two] at h5
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ L.2)
      rw [mul_assoc]
      exact (le_add_of_nonneg_left (abs_nonneg C₁)).trans
        (le_mul_of_one_le_right (by positivity) h4.le)
  constructor
  · rw [hF' (hr.pos t ht), abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left ((hL' _).trans (le_mul_of_one_le_right L.2 hB))
      hδ.le).trans hBε
  · rw [hF' (hr.pos t ht), hF' (hr'.pos t ht), ← mul_sub, abs_mul, abs_of_pos hδ]
    refine (mul_le_mul_of_nonneg_left key hδ.le).trans
      (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hBε hm0))

/-- **Radii on the side of a hill** where the term grows: they exist for all times, and they depend
on the rates in a Lipschitz way. -/
theorem exists_isRadiusOn_univ {s₁ s₂ : ℝ} (h0 : 0 < s₁) (hs : s₁ < s₂)
    (hd : ∀ x ∈ Ioo s₁ s₂, 0 < deriv k x) {κ₁ κ₂ : ℝ} (h₁ : k s₁ < κ₁) (h₂ : κ₂ < k s₂) :
    ∃ C, ∀ δ > 0,
    (∀ {Λ : ℝ → ℝ}, Continuous Λ → (∀ t, -Λ t ∈ Icc κ₁ κ₂) →
      ∃ r, IsRadiusOn k δ Λ univ r ∧ ∀ t, r t ^ 2 / δ ^ 2 ∈ Ioo s₁ s₂) ∧
    ∀ {Λ Λ' r r' : ℝ → ℝ} {m : ℝ}, IsRadiusOn k δ Λ univ r → IsRadiusOn k δ Λ' univ r' →
      (∀ t, r t ^ 2 / δ ^ 2 ∈ Ioo s₁ s₂ ∧ r' t ^ 2 / δ ^ 2 ∈ Ioo s₁ s₂ ∧ -Λ t ∈ Icc κ₁ κ₂ ∧
        -Λ' t ∈ Icc κ₁ κ₂ ∧ |Λ t - Λ' t| ≤ m) →
      ∀ t, |r t - r' t| ≤ C * δ * m ∧
        |(Λ t + k (r t ^ 2 / δ ^ 2)) * r t - (Λ' t + k (r' t ^ 2 / δ ^ 2)) * r' t| ≤ C * δ * m := by
  set K : ℝ → ℝ := fun x => k (Real.exp x ^ 2) with hKdef
  have hK : ContDiff ℝ 1 K := (hk.of_le (by norm_cast)).comp (Real.contDiff_exp.pow 2)
  have hmem {x : ℝ} : Real.exp x ^ 2 ∈ Ioo s₁ s₂ ↔ x ∈ Ioo (Real.log s₁ / 2) (Real.log s₂ / 2) :=
    and_congr (lt_exp_sq_iff h0) (exp_sq_lt_iff (h0.trans hs))
  set x₁ := Real.log s₁ / 2 with hx₁
  set x₂ := Real.log s₂ / 2 with hx₂
  have h12 : x₁ < x₂ := by
    have := Real.log_lt_log h0 hs
    linarith
  have hK' {x : ℝ} (hx : x ∈ Ioo x₁ x₂) : 0 < deriv K x := by
    rw [hKdef, deriv_comp_exp hk]
    have := hd _ (hmem.2 hx)
    positivity
  have hmono : StrictMonoOn K (Icc x₁ x₂) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hK.continuous.continuousOn fun x hx => hK' (by rwa [interior_Icc] at hx)
  obtain ⟨a, ha, hKa⟩ : ∃ a ∈ Ioo x₁ ((x₁ + x₂) / 2), K a < κ₁ := by
    have h3 : ∀ᶠ x in 𝓝[>] x₁, K x < κ₁ := nhdsWithin_le_nhds
      (hK.continuous.continuousAt.eventually_lt_const
        (by simpa only [K, hx₁, exp_log_half_sq h0] using h₁))
    exact (Eventually.and (Ioo_mem_nhdsGT (by linarith)) h3).exists
  obtain ⟨b, hb, hKb⟩ : ∃ b ∈ Ioo ((x₁ + x₂) / 2) x₂, κ₂ < K b := by
    have h3 : ∀ᶠ x in 𝓝[<] x₂, κ₂ < K x := nhdsWithin_le_nhds
      (hK.continuous.continuousAt.eventually_const_lt
        (by simpa only [K, hx₂, exp_log_half_sq (h0.trans hs)] using h₂))
    exact (Eventually.and (Ioo_mem_nhdsLT (by linarith)) h3).exists
  have hab : a < b := ha.2.trans hb.1
  have hsub : Icc a b ⊆ Ioo x₁ x₂ := Icc_subset_Ioo ha.1 hb.2
  -- how fast `K` grows
  obtain ⟨c, hc, d, hcd, hcK⟩ : ∃ c > 0, ∃ d, c ≤ d ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      c * (y - x) ≤ K y - K x ∧ K y - K x ≤ d * (y - x) := by
    have h3 := (hK.continuous_deriv le_rfl).continuousOn (s := Icc a b)
    obtain ⟨p, hp, hp'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) h3
    obtain ⟨q, hq, hq'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) h3
    refine ⟨deriv K p, hK' (hsub hp), deriv K q, isMinOn_iff.1 hp' q hq,
      fun x hx y hy hxy => ⟨?_, ?_⟩⟩
    · exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hK.continuous.continuousOn
        (hK.differentiable one_ne_zero).differentiableOn
        (fun z hz => isMinOn_iff.1 hp' z (interior_subset hz)) x hx y hy hxy
    · exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hK.continuous.continuousOn
        (hK.differentiable one_ne_zero).differentiableOn
        (fun z hz => isMaxOn_iff.1 hq' z (interior_subset hz)) x hx y hy hxy
  obtain ⟨C, hC⟩ := exists_abs_sub_le_of_log hk a b (max |κ₁| |κ₂|)
  refine ⟨C * max 1 (1 / c), fun δ hδ => ⟨fun {Λ} hΛ h => ?_, fun {Λ Λ' r r' m} hr hr' h t => ?_⟩⟩
  · obtain ⟨x, hx, hx'⟩ := exists_forall_mem_Icc hK.continuous hab.le hc hcd hcK hΛ fun t =>
      ⟨hKa.le.trans (h t).1, (h t).2.trans hKb.le⟩
    refine ⟨_, isRadiusOn_exp hδ fun t _ => (hx' t).hasDerivWithinAt, fun t => ?_⟩
    have h3 : (δ * Real.exp (x t)) ^ 2 / δ ^ 2 = Real.exp (x t) ^ 2 := by field_simp
    simpa only [h3] using hmem.2 (hsub (hx t))
  have hl {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ univ r) (t : ℝ) :
      HasDerivAt (fun t => Real.log (r t / δ)) (-(Λ t + K (Real.log (r t / δ)))) t :=
    (hr.hasDerivWithinAt_log hδ (mem_univ t)).hasDerivAt univ_mem
  have key {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ univ r) (h : ∀ t, r t ^ 2 / δ ^ 2 ∈ Ioo s₁ s₂)
      (hΛ : ∀ t, -Λ t ∈ Icc κ₁ κ₂) (t : ℝ) : Real.log (r t / δ) ∈ Icc a b := by
    have h3 (t : ℝ) : Real.log (r t / δ) ∈ Ioo x₁ x₂ := by
      rw [← hmem, Real.exp_log (div_pos (hr.pos t (mem_univ t)) hδ), div_pow]
      exact h t
    constructor
    · refine neg_le_neg_iff.1 (le_of_forall_le_neg (sub_pos.2 hKa) (fun t => (hl hr t).neg)
        (fun t => neg_le_neg (h3 t).1.le) (fun t ht => ?_) t)
      have h4 := hmono.monotoneOn (Ioo_subset_Icc_self (h3 t))
        (Ioo_subset_Icc_self (hsub ⟨le_rfl, hab.le⟩)) (neg_lt_neg_iff.1 ht).le
      linarith [(hΛ t).1]
    · refine le_of_forall_le_neg (sub_pos.2 hKb) (hl hr) (fun t => (h3 t).2.le) (fun t ht => ?_) t
      have h4 := hmono.monotoneOn (Ioo_subset_Icc_self (hsub ⟨hab.le, le_rfl⟩))
        (Ioo_subset_Icc_self (h3 t)) ht.le
      linarith [(hΛ t).2]
  have h3 := key hr (fun t => (h t).1) fun t => (h t).2.2.1
  have h3' := key hr' (fun t => (h t).2.1) fun t => (h t).2.2.2.1
  have hm := (abs_nonneg _).trans (h t).2.2.2.2
  have h4 : |Real.log (r t / δ) - Real.log (r' t / δ)| ≤ m / c := by
    rw [abs_le', neg_sub]
    exact ⟨sub_le_of_forall_mem_Icc hc (fun x hx y hy hxy => (hcK x hx y hy hxy).1) (hl hr) (hl hr')
      h3 h3' (fun t => (h t).2.2.2.2) t, sub_le_of_forall_mem_Icc hc
      (fun x hx y hy hxy => (hcK x hx y hy hxy).1) (hl hr') (hl hr) h3' h3
      (fun t => abs_sub_comm (Λ t) (Λ' t) ▸ (h t).2.2.2.2) t⟩
  have h5 := hC δ hδ (m := max 1 (1 / c) * m) (hr.pos t (mem_univ t)) (hr'.pos t (mem_univ t))
    (h3 t) (h3' t) (abs_le_max_abs_abs (h t).2.2.2.1.1 (h t).2.2.2.1.2 |> fun h => by simpa using h)
    ((h t).2.2.2.2.trans (le_mul_of_one_le_left hm (le_max_left _ _)))
    (h4.trans (by rw [div_eq_mul_one_div, mul_comm]; gcongr; exact le_max_right _ _))
  have h6 : C * max 1 (1 / c) * δ * m = C * δ * (max 1 (1 / c) * m) := by ring
  rwa [h6]

/-- **Radii which cross a hill** from an unstable value to a stable one: they depend on the rates in
a Lipschitz way. -/
theorem exists_forall_isRadiusOn_univ {s₁ s₀ s₂ l : ℝ} (h0 : 0 < s₁) (h1 : s₁ < s₀)
    (h2 : s₀ < s₂) (hks₁ : k s₁ = -l) (hks₂ : k s₂ = -l) (hd₁ : 0 < deriv k s₁)
    (hd₂ : deriv k s₂ < 0) (hgt : ∀ x ∈ Ioo s₁ s₂, -l < k x) {ν : ℝ} (hν : 0 < ν) :
    ∃ η > 0, ∃ C, ∀ δ > 0, ∀ {Λ Λ' r r' : ℝ → ℝ} {m : ℝ},
      IsRadiusOn k δ Λ univ r → IsRadiusOn k δ Λ' univ r' → r 0 ^ 2 / δ ^ 2 = s₀ →
      r' 0 ^ 2 / δ ^ 2 = s₀ →
      (∀ t, |Λ t - l| ≤ η ∧ |Λ' t - l| ≤ η ∧ |Λ t - Λ' t| ≤ m) →
      (∀ᶠ t in atBot, |r t ^ 2 / δ ^ 2 - s₂| < ν) ∧ (∀ᶠ t in atTop, |r t ^ 2 / δ ^ 2 - s₁| < ν) ∧
      ∀ t, r t ≤ C * δ ∧ |r t - r' t| ≤ C * δ * m ∧
        |(Λ t + k (r t ^ 2 / δ ^ 2)) * r t - (Λ' t + k (r' t ^ 2 / δ ^ 2)) * r' t| ≤ C * δ * m := by
  set K : ℝ → ℝ := fun x => k (Real.exp x ^ 2) with hKdef
  have hK : ContDiff ℝ 1 K := (hk.of_le (by norm_cast)).comp (Real.contDiff_exp.pow 2)
  have h0' := h0.trans h1
  have h0'' := h0'.trans h2
  have hlt {s t : ℝ} (hs : 0 < s) (hst : s < t) : Real.log s / 2 < Real.log t / 2 := by
    have := Real.log_lt_log hs hst
    linarith
  have hlim {s : ℝ} (hs : 0 < s) : ∃ ν' > 0, ν' ≤ 1 ∧ ∀ x, |x - Real.log s / 2| < ν' →
      |Real.exp x ^ 2 - s| < ν := by
    have h3 : ContinuousAt (fun x => Real.exp x ^ 2) (Real.log s / 2) := by fun_prop
    obtain ⟨r, hr, h4⟩ := Metric.continuousAt_iff.1 h3 ν hν
    refine ⟨min r 1, by positivity, min_le_right _ _, fun x hx => ?_⟩
    have h5 := h4 (show dist x _ < r from hx.trans_le (min_le_left _ _))
    rwa [exp_log_half_sq hs] at h5
  obtain ⟨ν₁, hν₁, hν₁', hlim₁⟩ := hlim h0
  obtain ⟨ν₂, hν₂, hν₂', hlim₂⟩ := hlim h0''
  obtain ⟨η₁, hη₁, C₁, H₁⟩ := exists_attracted hK (hlt h0 h1) (l := l)
    (by simp only [K, exp_log_half_sq h0, hks₁]) (by
      rw [hKdef, deriv_comp_exp hk, exp_log_half_sq h0]
      positivity) (fun x hx => hgt _ ⟨(lt_exp_sq_iff h0).2 hx.1,
        (exp_sq_lt_iff h0'').2 (hx.2.trans_lt (hlt h0' h2))⟩) hν₁
  obtain ⟨η₂, hη₂, C₂, H₂⟩ := exists_attracted (K := fun x => K (-x)) (hK.comp contDiff_neg)
    (neg_lt_neg (hlt h0' h2)) (l := l) (by simp only [K, neg_neg, exp_log_half_sq h0'', hks₂]) (by
      rw [deriv_comp_neg, neg_neg, hKdef, deriv_comp_exp hk, exp_log_half_sq h0'', neg_pos]
      exact mul_neg_of_neg_of_pos hd₂ (by positivity)) (fun x hx => hgt _
        ⟨(lt_exp_sq_iff h0).2 ((hlt h0 h1).trans_le (le_neg_of_le_neg hx.2)),
          (exp_sq_lt_iff h0'').2 (neg_lt.1 hx.1)⟩) hν₂
  obtain ⟨C, hC⟩ := exists_abs_sub_le_of_log hk (Real.log s₁ / 2 - 1) (Real.log s₂ / 2 + 1)
    (|l| + η₁)
  refine ⟨min η₁ η₂, by positivity, max (Real.exp (Real.log s₂ / 2 + 1))
    (C * max 1 (max C₁ C₂)), fun δ hδ {Λ Λ' r r' m} hr hr' h3 h3' hΛ => ?_⟩
  have h4 {r : ℝ} (hr : 0 < r) : Real.exp (Real.log (r / δ)) ^ 2 = r ^ 2 / δ ^ 2 := by
    rw [Real.exp_log (div_pos hr hδ), div_pow]
  have hm := (abs_nonneg _).trans (hΛ 0).2.2
  have key {Λ Λ' r r' : ℝ → ℝ} (hr : IsRadiusOn k δ Λ univ r) (hr' : IsRadiusOn k δ Λ' univ r')
      (h3 : r 0 ^ 2 / δ ^ 2 = s₀) (h3' : r' 0 ^ 2 / δ ^ 2 = s₀)
      (hΛ : ∀ t, |Λ t - l| ≤ min η₁ η₂ ∧ |Λ' t - l| ≤ min η₁ η₂ ∧ |Λ t - Λ' t| ≤ m) :
      (∀ᶠ t in atBot, |r t ^ 2 / δ ^ 2 - s₂| < ν) ∧ (∀ᶠ t in atTop, |r t ^ 2 / δ ^ 2 - s₁| < ν) ∧
      ∀ t, Real.log (r t / δ) ∈ Icc (Real.log s₁ / 2 - 1) (Real.log s₂ / 2 + 1) ∧
        |Real.log (r t / δ) - Real.log (r' t / δ)| ≤ max C₁ C₂ * m := by
    have hl {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ univ r) (t : ℝ) :
        HasDerivAt (fun t => Real.log (r t / δ)) (-(Λ t + K (Real.log (r t / δ)))) t :=
      (hr.hasDerivWithinAt_log hδ (mem_univ t)).hasDerivAt univ_mem
    have hl' {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ univ r) (t : ℝ) :
        HasDerivAt (fun t => -Real.log (r (-t) / δ)) (-(Λ (-t) + K (- -Real.log (r (-t) / δ)))) t :=
      ((hl hr (-t)).scomp t (hasDerivAt_neg t)).neg.congr_deriv (by simp)
    have h5 {r : ℝ → ℝ} (h : r 0 ^ 2 / δ ^ 2 = s₀) : Real.log (r 0 / δ) = Real.log s₀ / 2 := by
      rw [← h, ← div_pow, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
    have h6 := H₁ (fun t _ => (hl hr t).hasDerivWithinAt) (fun t _ => (hl hr' t).hasDerivWithinAt)
      (t₀ := 0) (m := m) (by rw [h5 h3]; exact ⟨(hlt h0 h1).le, le_rfl⟩)
      (by rw [h5 h3']; exact ⟨(hlt h0 h1).le, le_rfl⟩)
      (by rwa [h5 h3, h5 h3', sub_self, abs_zero])
      fun t _ => ⟨(hΛ t).1.trans (min_le_left _ _), (hΛ t).2.1.trans (min_le_left _ _), (hΛ t).2.2⟩
    have h7 := H₂ (fun t _ => (hl' hr t).hasDerivWithinAt)
      (fun t _ => (hl' hr' t).hasDerivWithinAt) (t₀ := 0) (m := m)
      (by rw [neg_zero, h5 h3]; exact ⟨(neg_lt_neg (hlt h0' h2)).le, le_rfl⟩)
      (by rw [neg_zero, h5 h3']; exact ⟨(neg_lt_neg (hlt h0' h2)).le, le_rfl⟩)
      (by rwa [neg_zero, h5 h3, h5 h3', sub_self, abs_zero]) fun t _ =>
        ⟨(hΛ _).1.trans (min_le_right _ _), (hΛ _).2.1.trans (min_le_right _ _), (hΛ _).2.2⟩
    refine ⟨?_, ?_, fun t => ?_⟩
    · refine (tendsto_neg_atBot_atTop.eventually h7.1).mono fun t ht => ?_
      rw [← h4 (hr.pos t (mem_univ t))]
      exact hlim₂ _ (by simpa [neg_add_eq_sub, abs_sub_comm] using ht)
    · refine h6.1.mono fun t ht => ?_
      rw [← h4 (hr.pos t (mem_univ t))]
      exact hlim₁ _ ht
    rcases le_total 0 t with ht | ht
    · obtain ⟨h8, h9⟩ := h6.2 t ht
      exact ⟨⟨by linarith [h8.1], by linarith [h8.2, hlt h0' h2]⟩,
        h9.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)⟩
    · obtain ⟨h8, h9⟩ := h7.2 (-t) (neg_nonneg.2 ht)
      rw [neg_neg] at h8 h9
      rw [neg_sub_neg, abs_sub_comm] at h9
      exact ⟨⟨by linarith [h8.2, hlt h0 h1], by linarith [h8.1]⟩,
        h9.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)⟩
  obtain ⟨h5, h6, h7⟩ := key hr hr' h3 h3' hΛ
  have h8 := (key hr' hr h3' h3 fun t => ⟨(hΛ t).2.1, (hΛ t).1,
    abs_sub_comm (Λ t) (Λ' t) ▸ (hΛ t).2.2⟩).2.2
  refine ⟨h5, h6, fun t => ?_⟩
  have h9 := hC δ hδ (m := max 1 (max C₁ C₂) * m) (hr.pos t (mem_univ t)) (hr'.pos t (mem_univ t))
    (h7 t).1 (h8 t).1 (l := Λ t) (l' := Λ' t) (by
      have h10 := abs_add_le (Λ' t - l) l
      rw [sub_add_cancel] at h10
      linarith [(hΛ t).2.1, min_le_left η₁ η₂])
    ((hΛ t).2.2.trans (le_mul_of_one_le_left hm (le_max_left _ _)))
    ((h7 t).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm))
  have h10 : C * δ * (max 1 (max C₁ C₂) * m) ≤ max (Real.exp (Real.log s₂ / 2 + 1))
      (C * max 1 (max C₁ C₂)) * δ * m := by
    refine le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ (C * max 1 (max C₁ C₂))) hδ.le) hm)
  refine ⟨?_, h9.1.trans h10, h9.2.trans h10⟩
  have h11 := Real.exp_le_exp.2 (h7 t).1.2
  rw [Real.exp_log (div_pos (hr.pos t (mem_univ t)) hδ), div_le_iff₀ hδ] at h11
  exact h11.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)

end SemilinearFlow

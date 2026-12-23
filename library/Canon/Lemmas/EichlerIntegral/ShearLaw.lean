/-
The law of modularity at lower shears singles out one boundary value of the half-integral power.
-/
import Canon.Lemmas.EichlerIntegral.Cocycle
import Canon.Lemmas.EichlerIntegral.HalfWeightValue
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The branch of a quantum modular law of half-integral weight

Let `f` be a periodic unbounded function on the rational numbers that is modular of weight `w / 2`
up to continuous functions, with the power `(c x + d) ^ (-w / 2)` continued from the lower half
plane.  Then `f` is continuous at no integral multiple of its period, and so the multipliers are
determined on both sides of the pole.  If `w` is odd, no multipliers serve the principal power,
whose sign differs left of the pole.

## Main definitions

* `EichlerIntegral.HasShearLaw`: the law at the lower shears `(1 0; n 1)`.

## Main results

* `EichlerIntegral.HasShearLaw.not_continuousAt_zero`: the function is not continuous at `0`.
* `EichlerIntegral.HasShearLaw.not_principal`: the principal power obeys no such law.
-/

noncomputable section

open Filter Topology Complex
open scoped MatrixGroups

namespace EichlerIntegral

/-- The lower shear `(1 0; n 1)`. -/
def shear (n : ℤ) : SL(2, ℤ) := ⟨!![1, 0; n, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The denominator of the lower shear. -/
theorem moebDen_shear {K : Type*} [Field K] (n : ℤ) (z : K) :
    moebDen (shear n) z = (n : K) * z + 1 := by
  simp [moebDen, shear]

/-- The image under the lower shear. -/
theorem moeb_shear {K : Type*} [Field K] (n : ℤ) (z : K) :
    moeb (shear n) z = z / ((n : K) * z + 1) := by
  rw [moeb, moebDen_shear]
  simp [shear]

/-- A lower shear by a multiple of `P` lies in the congruence subgroup of level `P`. -/
theorem shear_mem {P : ℕ} {n : ℤ} (hn : (P : ℤ) ∣ n) : shear n ∈ CongruenceSubgroup.Gamma P := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [shear, (ZMod.intCast_zmod_eq_zero_iff_dvd n P).2 hn]

/-- The powers of a lower shear. -/
theorem shear_pow (n : ℤ) (j : ℕ) : shear n ^ j = shear (n * j) := by
  induction j with
  | zero =>
    apply Matrix.SpecialLinearGroup.ext
    intro i l
    rw [pow_zero, Matrix.SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases l <;> simp [shear]
  | succ j ih =>
    apply Matrix.SpecialLinearGroup.ext
    intro i l
    rw [pow_succ, ih, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases l <;> simp [shear]
    ring

/-- The law of modularity of weight `w / 2` at the lower shears `(1 0; n 1)` by multiples of `P`: up
to a function that is continuous off the pole, `f x` is a multiple of
`(n x + 1) ^ (-w / 2) f (x / (n x + 1))`, the power continued from the lower half plane. -/
def HasShearLaw (w P : ℕ) (f : ℚ → ℂ) : Prop :=
  ∀ n : ℤ, (P : ℤ) ∣ n → ∃ (e : ℂ) (h : ℝ → ℂ), e ≠ 0 ∧
    (∀ r : ℝ, (n : ℝ) * r + 1 ≠ 0 → ContinuousAt h r) ∧
      ∀ x : ℚ, (n : ℝ) * x + 1 ≠ 0 →
        f x = h x + e * halfWeight (shear n) (x : ℂ) ^ w * f (x / ((n : ℚ) * x + 1))

variable {w P : ℕ} {f : ℚ → ℂ}

/-- A function that is modular on a principal congruence subgroup obeys the law of its shears. -/
theorem hasShearLaw_of_gamma {ε : SL(2, ℤ) → ℂ} (hε : ∀ γ, IsOfFinOrder (ε γ))
    (hmod : ∀ γ ∈ CongruenceSubgroup.Gamma P, ∃ h : ℝ → ℂ,
      AnalyticOnNhd ℝ h {y | moebDen γ y ≠ 0} ∧ ∀ x : ℚ, moebDen γ x ≠ 0 →
        f x - ε γ * halfWeight γ (x : ℂ) ^ w * f (moeb γ x) = h x) : HasShearLaw w P f := by
  intro n hn
  obtain ⟨h, hh, heq⟩ := hmod _ (shear_mem hn)
  refine ⟨ε (shear n), h, fun h0 => ?_, fun r hr => (hh r ?_).continuousAt, fun x hx => ?_⟩
  · simpa [h0] using (hε (shear n)).norm_eq_one
  · rwa [Set.mem_ofPred_eq, moebDen_shear]
  · have := heq x (by rw [moebDen_shear]; intro h0; apply hx; exact_mod_cast h0)
    rw [moeb_shear] at this
    linear_combination this

/-- The half-integral power is continuous off the pole, where it has no zero. -/
theorem continuousAt_halfWeight_shear (w : ℕ) {n : ℤ} {r : ℝ} (hr : (n : ℝ) * r + 1 ≠ 0) :
    ContinuousAt (fun r : ℝ => halfWeight (shear n) (r : ℂ) ^ w) r ∧
      halfWeight (shear n) (r : ℂ) ≠ 0 := by
  have hr' : moebDen (shear n) r ≠ 0 := by rwa [moebDen_shear]
  exact ⟨(analyticAt_halfWeight_real _ hr').continuousAt.pow w,
    halfWeight_ne_zero _ (by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 hr')⟩

/-- **No continuity at `0`:** a periodic unbounded function with the law agrees with no function
continuous at `0` on the rational numbers of a neighbourhood of `0`. -/
theorem HasShearLaw.not_continuousAt_zero (hf : HasShearLaw w P f) (hP : 0 < P)
    (hper : ∀ (x : ℚ) (k : ℤ), f (x + P * k) = f x) (hunb : ∀ B : ℝ, ∃ x, B < ‖f x‖)
    {g : ℝ → ℂ} (hg : ContinuousAt g 0) :
    ¬ ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x : ℚ, (x : ℝ) = r → f x = g r := by
  intro hev
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have h0 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x : ℚ, (x : ℝ) = r → ‖f x‖ ≤ ‖g 0‖ + 1 := by
    filter_upwards [hev, hg.norm.eventually_le_const (lt_add_one ‖g 0‖)] with r hr hr' x hx
    rw [hr x hx]; exact hr'
  -- near every real number the values are bounded
  have hbd : ∀ r₀ : ℝ, ∃ B : ℝ, ∀ᶠ r in 𝓝 r₀, ∀ x : ℚ, (x : ℝ) = r → ‖f x‖ ≤ B := by
    intro r₀
    rcases eq_or_ne r₀ 0 with rfl | hr₀
    · exact ⟨_, h0⟩
    obtain ⟨δ, hδ, hδ0⟩ := Metric.eventually_nhds_iff.1 h0
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 + |r₀| / δ) / |r₀|)
    rw [div_lt_iff₀ (abs_pos.2 hr₀)] at hk
    set n : ℤ := ((P * k : ℕ) : ℤ) with hn
    have hbig : |r₀| / δ < |(n : ℝ) * r₀ + 1| := by
      have h1 := abs_sub_abs_le_abs_add ((n : ℝ) * r₀) 1
      rw [abs_mul, abs_one, show |(n : ℝ)| = P * (k : ℝ) by simp [hn]] at h1
      have h2 : (k : ℝ) * |r₀| ≤ P * k * |r₀| :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left k.cast_nonneg hP1) (abs_nonneg r₀)
      linarith
    have hne : (n : ℝ) * r₀ + 1 ≠ 0 := fun h => by
      rw [h, abs_zero] at hbig
      exact absurd hbig (not_lt.2 (by positivity))
    have him : r₀ / ((n : ℝ) * r₀ + 1) ∈ Metric.ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, div_lt_iff₀ (abs_pos.2 hne)]
      rw [div_lt_iff₀ hδ] at hbig
      linarith
    obtain ⟨e, h, -, hcont, hlaw⟩ := hf n ⟨k, by simp [hn]⟩
    refine ⟨‖h r₀‖ + 1 + (‖e * halfWeight (shear n) (r₀ : ℂ) ^ w‖ + 1) * (‖g 0‖ + 1), ?_⟩
    have hm : ContinuousAt (fun r : ℝ => r / ((n : ℝ) * r + 1)) r₀ :=
      continuousAt_id.div (by fun_prop) hne
    filter_upwards [(hcont r₀ hne).norm.eventually_le_const (lt_add_one _),
      ((continuousAt_halfWeight_shear w hne).1.const_mul e).norm.eventually_le_const
        (lt_add_one _),
      hm.eventually_mem (Metric.isOpen_ball.mem_nhds him),
      (isOpen_ne_fun (by fun_prop : Continuous fun r : ℝ => (n : ℝ) * r + 1)
        continuous_const).mem_nhds hne] with r h1 h2 h3 h4 x hx
    subst hx
    rw [ofReal_ratCast] at h2
    have hval : ‖f (x / ((n : ℚ) * x + 1))‖ ≤ ‖g 0‖ + 1 :=
      hδ0 (Metric.mem_ball.1 h3) _ (by push_cast; rfl)
    rw [hlaw x h4]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul]
    exact mul_le_mul h2 hval (norm_nonneg _) (by positivity)
  -- so they are bounded on a period, hence everywhere
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).induction_on
    (p := fun s => ∃ B : ℝ, ∀ x : ℚ, (x : ℝ) ∈ s → ‖f x‖ ≤ B) ⟨0, by simp⟩
    (fun s t hst ⟨B, hB⟩ => ⟨B, fun x hx => hB x (hst hx)⟩)
    (fun s t ⟨B, hB⟩ ⟨C, hC⟩ => ⟨max B C, fun x hx => hx.elim
      (fun h => (hB x h).trans (le_max_left _ _)) fun h => (hC x h).trans (le_max_right _ _)⟩)
    fun r _ => by
      obtain ⟨B, hB⟩ := hbd r
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hB, B, fun x hx => hx x rfl⟩
  obtain ⟨x, hx⟩ := hunb B
  have hPq : (0 : ℚ) < P := Nat.cast_pos.2 hP
  refine hx.not_ge ?_
  rw [show x = (x - P * ⌊x / P⌋) + P * (⌊x / P⌋ : ℚ) by ring, hper]
  have h1 : (0 : ℚ) ≤ x - P * ⌊x / P⌋ := by
    have := (le_div_iff₀ hPq).1 (Int.floor_le (x / P))
    linarith
  have h2 : x - P * (⌊x / P⌋ : ℚ) ≤ P := by
    have := (div_lt_iff₀ hPq).1 (Int.lt_floor_add_one (x / P))
    linarith
  exact hB _ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **The branch is forced:** if `n` is a positive multiple of `P`, no constant `v` makes a periodic
unbounded function with the law obey that of the lower shear with the other boundary value of the
power, whose sign differs exactly left of the pole. -/
theorem HasShearLaw.not_flipped (hf : HasShearLaw w P f) (hP : 0 < P)
    (hper : ∀ (x : ℚ) (k : ℤ), f (x + P * k) = f x) (hunb : ∀ B : ℝ, ∃ x, B < ‖f x‖)
    {n : ℤ} (hn : (P : ℤ) ∣ n) (hn0 : 0 < n) (v : ℂ) (h J : ℝ → ℂ)
    (hh : ContinuousOn h {r : ℝ | (n : ℝ) * r + 1 ≠ 0})
    (hpos : ∀ r : ℝ, 0 < (n : ℝ) * r + 1 → J r = halfWeight (shear n) (r : ℂ) ^ w)
    (hneg : ∀ r : ℝ, (n : ℝ) * r + 1 < 0 → J r = -halfWeight (shear n) (r : ℂ) ^ w)
    (hlaw : ∀ x : ℚ, (n : ℝ) * x + 1 ≠ 0 →
      h x = f x - v * J x * f (x / ((n : ℚ) * x + 1))) : False := by
  obtain ⟨e, h', he, hcont, hlaw'⟩ := hf n hn
  -- a point over a multiple of `P` at which the two factors differ
  suffices key : ∀ (r₀ : ℝ) (m : ℤ) (σ : ℂ), (n : ℝ) * r₀ + 1 ≠ 0 →
      r₀ / ((n : ℝ) * r₀ + 1) = P * m →
      (∀ᶠ r in 𝓝 r₀, J r = σ * halfWeight (shear n) (r : ℂ) ^ w) → e = v * σ by
    have h1 := key 0 0 1 (by simp) (by simp) (by
      filter_upwards [((isOpen_lt continuous_const (by fun_prop :
        Continuous fun r : ℝ => (n : ℝ) * r + 1))).mem_nhds (by simp : (0 : ℝ) < n * 0 + 1)]
        with r hr
      rw [hpos r hr, one_mul])
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hP1 : (0 : ℝ) < P := by exact_mod_cast hP
    have hP2 : (2 : ℝ) ≤ P * (2 * n) := by
      have : (1 : ℝ) ≤ P := by exact_mod_cast hP
      nlinarith
    have hd : (1 : ℝ) - n * (P * 2) < 0 := by linarith
    have hr : (n : ℝ) * (P * 2 / (1 - n * (P * 2))) + 1 = 1 / (1 - n * (P * 2)) := by
      rw [mul_div, div_add_one hd.ne]; congr 1; ring
    have hr' : (n : ℝ) * (P * 2 / (1 - n * (P * 2))) + 1 < 0 := by
      rw [hr]; exact one_div_neg.2 hd
    have h2 := key (P * 2 / (1 - n * (P * 2))) 2 (-1) hr'.ne (by
      rw [hr, div_div_div_cancel_right₀ hd.ne, div_one]; norm_num) (by
      filter_upwards [((isOpen_lt (by fun_prop : Continuous fun r : ℝ => (n : ℝ) * r + 1)
        continuous_const)).mem_nhds hr'] with r hr'
      rw [hneg r hr', neg_one_mul])
    exact he (by linear_combination (h1 + h2) / 2)
  intro r₀ m σ hr₀ him hJ
  by_contra hne
  -- `f` is continuous over `r₀`, so also at `0`
  set H : ℝ → ℂ := fun r => (h r - h' r) / ((e - v * σ) * halfWeight (shear n) (r : ℂ) ^ w)
  have hH : ContinuousAt H r₀ :=
    ((hh.continuousAt ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hr₀)).sub
      (hcont r₀ hr₀)).div ((continuousAt_halfWeight_shear w hr₀).1.const_mul _)
        (mul_ne_zero (sub_ne_zero.2 hne) (pow_ne_zero w (continuousAt_halfWeight_shear w hr₀).2))
  set M : ℝ → ℝ := fun s => (s + P * m) / (1 - n * (s + P * m)) with hMdef
  have hden : (1 : ℝ) - n * (0 + P * m) ≠ 0 := by
    rw [zero_add, ← him]
    intro h0
    field_simp at h0
    exact one_ne_zero (by linarith : (1 : ℝ) = 0)
  have hM : ContinuousAt M 0 :=
    (continuousAt_id.add continuousAt_const).div (by fun_prop) hden
  have hM0 : M 0 = r₀ := by
    rw [hMdef]; simp only [zero_add]
    rw [← him, show (1 : ℝ) - n * (r₀ / (n * r₀ + 1)) = 1 / (n * r₀ + 1) by
      rw [mul_div, one_sub_div hr₀]; congr 1; ring, div_div_div_cancel_right₀ hr₀, div_one]
  refine hf.not_continuousAt_zero hP hper hunb (g := H ∘ M)
    (ContinuousAt.comp (hM0 ▸ hH) hM) ?_
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (1 : ℝ) - n * (s + P * m) ≠ 0 :=
    ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hden)
  have hev' : ∀ᶠ r in 𝓝 r₀, (n : ℝ) * r + 1 ≠ 0 ∧
      J r = σ * halfWeight (shear n) (r : ℂ) ^ w := by
    filter_upwards [(isOpen_ne_fun (by fun_prop : Continuous fun r : ℝ => (n : ℝ) * r + 1)
      continuous_const).mem_nhds hr₀, hJ] with r hr hr'
    exact ⟨hr, hr'⟩
  filter_upwards [hev, (hM0 ▸ hM.tendsto).eventually hev'] with s hs ⟨hMs, hJs⟩ y hy
  subst hy
  set x : ℚ := (y + P * m) / (1 - n * (y + P * m)) with hxdef
  have hx : (x : ℝ) = M y := by simp [hxdef, hMdef]
  have hs' : (1 : ℚ) - n * (y + P * m) ≠ 0 := by
    intro h0; apply hs; exact_mod_cast h0
  have hback : x / ((n : ℚ) * x + 1) = y + P * m := by
    rw [show (n : ℚ) * x + 1 = 1 / (1 - n * (y + P * m)) by
      rw [hxdef, mul_div, div_add_one hs']; congr 1; ring, hxdef, div_div_div_cancel_right₀ hs',
      div_one]
  rw [← hx] at hMs hJs
  have hw := (continuousAt_halfWeight_shear w hMs).2
  have h1 := hlaw x hMs
  have h2 := hlaw' x hMs
  rw [hback, hper] at h1 h2
  rw [hJs, ofReal_ratCast] at h1
  rw [ofReal_ratCast] at hw
  show f y = H (M y)
  rw [← hx]
  simp only [H, ofReal_ratCast]
  rw [eq_div_iff (mul_ne_zero (sub_ne_zero.2 hne) (pow_ne_zero w hw))]
  linear_combination -h1 - h2

/-- **The principal power serves no subgroup of finite index:** if `w` is odd and `f` is periodic
and unbounded with the law of weight `w / 2`, there are no such subgroup and constants `v` for which
`f` obeys the law with the principal power `(cx + d) ^ (-w / 2)` at every element with `0 < c`. -/
theorem HasShearLaw.not_principal (hf : HasShearLaw w P f) (hw : Odd w) (hP : 0 < P)
    (hper : ∀ (x : ℚ) (k : ℤ), f (x + P * k) = f x) (hunb : ∀ B : ℝ, ∃ x, B < ‖f x‖)
    (Γ : Subgroup SL(2, ℤ)) (hΓ : Γ.FiniteIndex) (v : Γ → ℂ) :
    ¬ ∀ γ : Γ, 0 < γ.1.1 1 0 → ∃ h : ℝ → ℂ,
      ContinuousOn h {x : ℝ | (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 ≠ 0} ∧
        ∀ x : ℚ, (γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1 ≠ 0 →
          h x = f x - v γ * (((γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 : ℝ) : ℂ) ^ (-((w / 2 : ℝ) : ℂ)) *
            f (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)) := by
  intro hall
  obtain ⟨k, hk, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero (shear P)
  rw [shear_pow] at hmem
  set n : ℤ := P * (k : ℤ) with hn
  have hn0 : 0 < n := by positivity
  obtain ⟨h, hh, heq⟩ := hall ⟨shear n, hmem⟩ (by simpa [shear] using hn0)
  have e00 : (shear n).1 0 0 = 1 := rfl
  have e01 : (shear n).1 0 1 = 0 := rfl
  have e10 : (shear n).1 1 0 = n := rfl
  have e11 : (shear n).1 1 1 = 1 := rfl
  simp only [e00, e01, e10, e11, Int.cast_one, Int.cast_zero, one_mul, add_zero] at hh heq
  have hJ : ∀ r : ℝ, (n : ℝ) * r + 1 ≠ 0 →
      halfWeight (shear n) (r : ℂ) ^ w = (if (n : ℝ) * r + 1 < 0 then -1 else 1) *
        (((n : ℝ) * r + 1 : ℝ) : ℂ) ^ (-((w / 2 : ℝ) : ℂ)) := by
    intro r hr
    rw [halfWeight_ofReal (shear n) (by rw [moebDen_shear]; exact hr), ← moebDen_ofReal,
      moebDen_shear, mul_pow, ← cpow_nat_mul,
      show (w : ℂ) * -(1 / 2 : ℂ) = -((w / 2 : ℝ) : ℂ) by push_cast; ring]
    simp only [show (shear n) 1 0 = n from rfl, hn0, true_and]
    split_ifs <;> simp [hw.neg_one_pow]
  refine hf.not_flipped hP hper hunb ⟨k, hn⟩ hn0 (v ⟨shear n, hmem⟩) h
    (fun r => (((n : ℝ) * r + 1 : ℝ) : ℂ) ^ (-((w / 2 : ℝ) : ℂ))) hh
    (fun r hr => ?_) (fun r hr => ?_) (fun x hx => heq x fun h0 => hx (by exact_mod_cast h0))
  · rw [hJ r hr.ne', if_neg hr.not_gt, one_mul]
  · rw [hJ r hr.ne, if_pos hr, neg_one_mul, neg_neg]

end EichlerIntegral

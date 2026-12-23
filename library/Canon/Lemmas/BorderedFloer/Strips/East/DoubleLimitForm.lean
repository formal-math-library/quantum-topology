/-
The limit of the exact forms on two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleLimit
import Canon.Lemmas.BorderedFloer.Strips.East.LimitForm

/-!
# The limit of a double sheet

Let `exp (i θ + doubleLog + G)` converge on the semicircles about the origin of both sheets, the
arguments at the ends of the outer one lying in a finite set.  Along a subsequence the exponent `c`
and the constant argument are constant up to turns, the exponents at the two punctures compare
with `c` with opposite signs unless both equal it, and away from the origin the outer sheet tends
to `exp (i θ + (a + b - c) log z + g₁)` and the inner one to
`exp (i (θ + (a - c) π) + K + c log w + g₂)`.

## Main results

* `BorderedFloer.Strips.East.exists_limit_double`: the limit of both sheets.
-/

open Set Filter Metric Complex SectorPuncture
open scoped ComplexConjugate Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

/-- Integral multiples of the period that converge are eventually constant. -/
theorem exists_eventually_eq_of_tendsto {N : ℕ → ℤ} {L : ℝ}
    (h : Tendsto (fun n => (N n : ℝ) * (2 * π)) atTop (𝓝 L)) :
    ∃ N₀ : ℤ, ∀ᶠ n in atTop, N n = N₀ := by
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 h π Real.pi_pos
  refine ⟨N n₀, eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩⟩
  have h1 := dist_triangle_right ((N n : ℝ) * (2 * π)) ((N n₀ : ℝ) * (2 * π)) L
  have h2 := hn₀ n hn
  have h3 := hn₀ n₀ le_rfl
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h4 : |((N n - N n₀ : ℤ) : ℝ)| < 1 := by
    push_cast
    refine lt_of_mul_lt_mul_right ?_ Real.two_pi_pos.le
    rw [one_mul]
    linarith
  have h5 : |N n - N n₀| < 1 := by exact_mod_cast h4
  have := abs_lt.1 h5
  omega

/-- Constant multiples of a uniformly convergent family. -/
theorem tendstoUniformlyOn_const_mul {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    {S : Set ℂ} (a : ℂ) (h : TendstoUniformlyOn F G l S) :
    TendstoUniformlyOn (fun n z => a * F n z) (fun z => a * G z) l S :=
  (uniformContinuous_id.const_mul' a).comp_tendstoUniformlyOn h

/-- The logarithms of `1 + s / z` tend to zero uniformly on a circle as `s` does. -/
theorem tendstoUniformlyOn_clog {ι : Type*} {l : Filter ι} {s : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : Tendsto s l (𝓝 0)) :
    TendstoUniformlyOn (fun n z => log (1 + (s n : ℂ) / z)) 0 l (sphere 0 r) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hc : ContinuousAt (fun w : ℂ => log (1 + w)) 0 :=
    (continuous_const.add continuous_id).continuousAt.clog (by simp [one_mem_slitPlane])
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.1 hc ε hε
  filter_upwards [Metric.tendsto_nhds.1 hs (δ * r) (by positivity)] with n hn z hz
  have h1 := hδs (x := (s n : ℂ) / z) (by
    rw [dist_zero_right, norm_div, norm_real, Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 hz,
      div_lt_iff₀ hr]
    simpa using hn)
  rw [dist_comm]
  simpa using h1

variable {p q θ γ : ℕ → ℝ} {G : ℕ → ℂ → ℂ} {a b r R : ℝ} {U₁ U₂ : ℂ → ℂ} {Φ : Set ℝ}

/-- The two parametrisations of a semicircle lie in the annulus. -/
theorem mem_annulus_of_semicircle {p q : ℝ} (hr : 0 < r) (hrR : r < R) (hp : 0 < p) (hq : 0 < q)
    (hpr : p < r) (hqr : q < r) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    z ∈ annulus (p * q / R) R ∧ -((p * q : ℝ) : ℂ) / z ∈ annulus (p * q / R) R := by
  have hR : 0 < R := hr.trans hrR
  have hpq : p * q < r * r := mul_lt_mul'' hpr hqr hp.le hq.le
  rw [mem_sphere_zero_iff_norm] at hz
  refine ⟨⟨?_, hz ▸ hrR⟩, ?_, ?_⟩
  · rw [hz, div_lt_iff₀ hR]
    exact hpq.trans (mul_lt_mul_of_pos_left hrR hr)
  · rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg (mul_pos hp hq).le, hz]
    exact div_lt_div_of_pos_left (mul_pos hp hq) hr hrR
  · rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg (mul_pos hp hq).le, hz, div_lt_iff₀ hr]
    exact hpq.trans (mul_lt_mul_of_pos_right hrR hr)

/-- **The limit of both sheets.** -/
theorem exists_limit_double (hr : 0 < r) (hrR : r < R) (hpos : ∀ n, 0 < p n ∧ 0 < q n)
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hG : ∀ n, DifferentiableOn ℂ (G n) (annulus (p n * q n / R) R) ∧
      ∀ z ∈ annulus (p n * q n / R) R, G n (conj z) = conj (G n z))
    (hΦ : Φ.Finite) (hargs : ∀ᶠ n in atTop, ∃ t ∈ Φ, ∃ t' ∈ Φ,
      exp ((θ n : ℂ) * I) = exp ((t : ℂ) * I) ∧
      exp (((θ n + π * (a + b - γ n) : ℝ) : ℂ) * I) = exp ((t' : ℂ) * I))
    (hU₁ : ContinuousOn U₁ (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hU₂ : ContinuousOn U₂ (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hne₁ : ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, U₁ z ≠ 0)
    (hne₂ : ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, U₂ z ≠ 0)
    (hout : TendstoUniformlyOn
      (fun n z => exp ((θ n : ℂ) * I + doubleLog (p n) (q n) a b (γ n) z + G n z)) U₁ atTop
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hin : TendstoUniformlyOn
      (fun n w => exp ((θ n : ℂ) * I + doubleLog (p n) (q n) a b (γ n)
        (-((p n * q n : ℝ) : ℂ) / w) + G n (-((p n * q n : ℝ) : ℂ) / w))) U₂ atTop
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    ∃ (ψ : ℕ → ℕ) (θ₀ c K : ℝ) (g₁ g₂ : ℂ → ℂ), StrictMono ψ ∧
      (∀ n, γ (ψ n) = c ∧ exp ((θ (ψ n) : ℂ) * I) = exp ((θ₀ : ℂ) * I)) ∧
      ((a - c) * (b - c) < 0 ∨ (a - c = 0 ∧ b - c = 0)) ∧
      Tendsto (fun n => (a - c) * Real.log (p (ψ n)) + (b - c) * Real.log (q (ψ n))) atTop (𝓝 K) ∧
      DifferentiableOn ℂ g₁ (ball 0 r) ∧ DifferentiableOn ℂ g₂ (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, g₁ (conj z) = conj (g₁ z) ∧ g₂ (conj z) = conj (g₂ z)) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
        Tendsto (fun n => exp ((θ (ψ n) : ℂ) * I +
          doubleLog (p (ψ n)) (q (ψ n)) a b (γ (ψ n)) z + G (ψ n) z)) atTop
          (𝓝 (exp ((θ₀ : ℂ) * I + ((a + b - c : ℝ) : ℂ) * upperLog z + g₁ z))) ∧
        Tendsto (fun n => exp ((θ (ψ n) : ℂ) * I +
          doubleLog (p (ψ n)) (q (ψ n)) a b (γ (ψ n)) (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z) +
          G (ψ n) (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z))) atTop
          (𝓝 (exp (((θ₀ + (a - c) * π : ℝ) : ℂ) * I + (K : ℂ) + (c : ℂ) * upperLog z + g₂ z))) := by
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  obtain ⟨hSc, hSp⟩ := isCompact_isPreconnected_semicircle hr.le
  have hS0 : ∀ z ∈ S, z ≠ 0 := fun z hz => norm_pos_iff.1 (by
    rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)
  have hsmall : ∀ᶠ n in atTop, p n < r ∧ q n < r :=
    (hp.eventually (gt_mem_nhds hr)).and (hq.eventually (gt_mem_nhds hr))
  have hGim : ∀ n, ∀ x : ℝ, (x : ℂ) ∈ annulus (p n * q n / R) R → (G n x).im = 0 := fun n x hx => by
    have := (hG n).2 _ hx
    rw [conj_ofReal] at this
    exact conj_eq_iff_im.1 this.symm
  have hinv : ∀ n, ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (-((p n * q n : ℝ) : ℂ) / z).im := fun n z hz => by
    have : 0 ≤ p n * q n * z.im / normSq z :=
      div_nonneg (mul_nonneg (mul_pos (hpos n).1 (hpos n).2).le hz) (normSq_nonneg z)
    simpa [Complex.div_im, neg_div] using this
  -- continuity of the exponents on the semicircle
  have hcont : ∀ᶠ n in atTop, ∀ c : ℝ,
      ContinuousOn (fun z => (θ n : ℂ) * I + doubleLog (p n) (q n) a b c z + G n z) S ∧
      ContinuousOn (fun z => (θ n : ℂ) * I +
        doubleLog (p n) (q n) a b c (-((p n * q n : ℝ) : ℂ) / z) +
        G n (-((p n * q n : ℝ) : ℂ) / z)) S := by
    filter_upwards [hsmall] with n ⟨hpr, hqr⟩ c
    obtain ⟨hp0, hq0⟩ := hpos n
    have hd : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → w ≠ p n → w ≠ -(q n : ℂ) →
        ContinuousAt (doubleLog (p n) (q n) a b c) w := fun w hw h0 h1 h2 => by
      refine ((((differentiableAt_upperLog (sub_ofReal_im_nonneg hw _)
        (sub_ne_zero.2 h1)).continuousAt.comp' (f := fun w : ℂ => w - (p n : ℂ))
          (by fun_prop)).const_mul _).add
        (((differentiableAt_upperLog (z := w + q n) (by simpa using hw)
          (fun e => h2 (eq_neg_of_add_eq_zero_left e))).continuousAt.comp'
          (f := fun w : ℂ => w + q n) (by fun_prop)).const_mul _)).sub
        ((differentiableAt_upperLog hw h0).continuousAt.const_mul _)
    have hnorm : ∀ {w : ℂ}, (‖w‖ < p n ∧ ‖w‖ < q n) ∨ (p n < ‖w‖ ∧ q n < ‖w‖) →
        w ≠ p n ∧ w ≠ -(q n : ℂ) := fun {w} h => by
      refine ⟨fun e => ?_, fun e => ?_⟩ <;>
        rw [e] at h <;> simp [abs_of_pos hp0, abs_of_pos hq0] at h
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨hm, -⟩ := mem_annulus_of_semicircle hr hrR hp0 hq0 hpr hqr hz.1
      obtain ⟨h1, h2⟩ := hnorm (w := z) (Or.inr (by
        rw [mem_sphere_zero_iff_norm.1 hz.1]; exact ⟨hpr, hqr⟩))
      exact ((continuousAt_const.add (hd z hz.2 (hS0 z hz) h1 h2)).add
        ((hG n).1.continuousOn.continuousAt ((isOpen_annulus _ _).mem_nhds hm))).continuousWithinAt
    · obtain ⟨-, hm⟩ := mem_annulus_of_semicircle hr hrR hp0 hq0 hpr hqr hz.1
      have hn : ‖-((p n * q n : ℝ) : ℂ) / z‖ = p n * q n / r := by
        rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg (mul_pos hp0 hq0).le,
          mem_sphere_zero_iff_norm.1 hz.1]
      obtain ⟨h1, h2⟩ := hnorm (w := -((p n * q n : ℝ) : ℂ) / z) (Or.inl (by
        rw [hn, div_lt_iff₀ hr, div_lt_iff₀ hr]
        exact ⟨mul_lt_mul_of_pos_left hqr hp0, by
          rw [mul_comm (p n)]; exact mul_lt_mul_of_pos_left hpr hq0⟩))
      have h0 : -((p n * q n : ℝ) : ℂ) / z ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
      have hinvc : ContinuousAt (fun z : ℂ => -((p n * q n : ℝ) : ℂ) / z) z :=
        continuousAt_const.div continuousAt_id (hS0 z hz)
      exact ((continuousAt_const.add ((hd _ (hinv n z hz.2) h0 h1 h2).comp' hinvc)).add
        (((hG n).1.continuousOn.continuousAt ((isOpen_annulus _ _).mem_nhds hm)).comp'
          hinvc)).continuousWithinAt
  obtain ⟨L₁, hL₁, hL₁e⟩ := exists_log_semicircle hr hU₁ hne₁
  obtain ⟨L₂, hL₂, hL₂e⟩ := exists_log_semicircle hr hU₂ hne₂
  obtain ⟨k₁, hk₁⟩ := exists_tendsto_log hSc hSp (hcont.mono fun n hn => (hn (γ n)).1) hL₁
    (hout.congr_right fun z hz => (hL₁e z hz).symm)
  obtain ⟨k₂, hk₂⟩ := exists_tendsto_log hSc hSp (hcont.mono fun n hn => (hn (γ n)).2) hL₂
    (hin.congr_right fun z hz => (hL₂e z hz).symm)
  -- the ends of the outer semicircle fix `γ`
  have hrS : ∀ x : ℝ, |x| = r → (x : ℂ) ∈ S := fun x hx =>
    ⟨by simp [hx], show (0 : ℝ) ≤ (x : ℂ).im by simp⟩
  have hθ : Tendsto (fun n => θ n - k₁ n * (2 * π)) atTop (𝓝 (L₁ r).im) := by
    refine ((continuous_im.tendsto _).comp (hk₁.tendsto_at (hrS r (abs_of_pos hr)))).congr' ?_
    filter_upwards [hsmall] with n ⟨hpr, hqr⟩
    have hm := (mem_annulus_of_semicircle hr hrR (hpos n).1 (hpos n).2 hpr hqr
      (hrS r (abs_of_pos hr)).1).1
    have h1 : (doubleLog (p n) (q n) a b (γ n) (r : ℂ)).im = 0 := by
      simp [doubleLog, upperLog_im_of_pos (z := (r : ℂ) - p n) (by simp) (by simpa using hpr),
        upperLog_im_of_pos (z := (r : ℂ) + q n) (by simp) (by simp; linarith [(hpos n).2]),
        upperLog_im_of_pos (z := (r : ℂ)) (by simp) (by simpa using hr)]
    simp [h1, hGim n r hm]
  have hθ' : Tendsto (fun n => θ n + π * (a + b - γ n) - k₁ n * (2 * π)) atTop
      (𝓝 (L₁ ((-r : ℝ) : ℂ)).im) := by
    refine ((continuous_im.tendsto _).comp
      (hk₁.tendsto_at (hrS (-r) (by rw [abs_neg, abs_of_pos hr])))).congr' ?_
    filter_upwards [hsmall] with n ⟨hpr, hqr⟩
    have hm := (mem_annulus_of_semicircle hr hrR (hpos n).1 (hpos n).2 hpr hqr
      (hrS (-r) (by rw [abs_neg, abs_of_pos hr])).1).1
    have h1 : (doubleLog (p n) (q n) a b (γ n) ((-r : ℝ) : ℂ)).im = π * (a + b - γ n) := by
      simp [doubleLog, upperLog_im_of_neg (z := -(r : ℂ) - p n) (by simp)
          (by simp; linarith [(hpos n).1]),
        upperLog_im_of_neg (z := -(r : ℂ) + q n) (by simp) (by simp; linarith),
        upperLog_im_of_neg (z := -(r : ℂ)) (by simp) (by simpa using hr)]
      ring
    simp only [Function.comp_apply, sub_im, add_im, h1, hGim n (-r) hm]
    simp
  set D := (L₁ ((-r : ℝ) : ℂ)).im - (L₁ r).im
  have hD : Tendsto (fun n => π * (a + b - γ n)) atTop (𝓝 D) :=
    (hθ'.sub hθ).congr fun n => by ring
  obtain ⟨⟨t, t'⟩, ht⟩ : ∃ x : ℝ × ℝ, ∃ᶠ n in atTop,
      exp ((θ n : ℂ) * I) = exp ((x.1 : ℂ) * I) ∧
      exp (((θ n + π * (a + b - γ n) : ℝ) : ℂ) * I) = exp ((x.2 : ℂ) * I) := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    obtain ⟨n, ⟨t, ht, t', ht', h1, h2⟩, hn⟩ := (hargs.and
      ((hΦ.prod hΦ).eventually_all.2 fun x _ => hno x)).exists
    exact hn (t, t') ⟨ht, ht'⟩ ⟨h1, h2⟩
  obtain ⟨ψ₀, hψ₀, hψ₀p⟩ := extraction_of_frequently_atTop ht
  have hint : ∀ n, ∃ N : ℤ, π * (a + b - γ (ψ₀ n)) = t' - t + N * (2 * π) := fun n => by
    obtain ⟨N₁, hN₁⟩ := exp_eq_exp_iff_exists_int.1 (hψ₀p n).1
    obtain ⟨N₂, hN₂⟩ := exp_eq_exp_iff_exists_int.1 (hψ₀p n).2
    have h1 : θ (ψ₀ n) = t + N₁ * (2 * π) := by simpa [mul_assoc] using congrArg im hN₁
    have h2 : θ (ψ₀ n) + π * (a + b - γ (ψ₀ n)) = t' + N₂ * (2 * π) := by
      simpa [mul_assoc] using congrArg im hN₂
    exact ⟨N₂ - N₁, by push_cast; linarith⟩
  choose N hN using hint
  obtain ⟨N₀, hN₀⟩ := exists_eventually_eq_of_tendsto (N := N) (L := D - (t' - t))
    (((hD.comp hψ₀.tendsto_atTop).sub_const (t' - t)).congr fun n => by
      simp only [Function.comp_apply, hN n]
      ring)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hN₀
  set c := a + b - (t' - t + N₀ * (2 * π)) / π with hcdef
  set ψ := fun n => ψ₀ (n + n₁)
  have hψ : StrictMono ψ := fun _ _ h => hψ₀ (Nat.add_lt_add_right h _)
  have hγ : ∀ n, γ (ψ n) = c := fun n => by
    have h1 := hN (n + n₁)
    rw [hn₁ _ (Nat.le_add_left _ _)] at h1
    rw [hcdef, ← h1, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    ring
  set θ₀ := (L₁ r).im
  have hθexp : ∀ n, exp ((θ (ψ n) : ℂ) * I) = exp ((θ₀ : ℂ) * I) := by
    have h1 : Tendsto (fun n => exp (((θ (ψ n) - k₁ (ψ n) * (2 * π) : ℝ) : ℂ) * I)) atTop
        (𝓝 (exp ((θ₀ : ℂ) * I))) :=
      ((continuous_exp.comp (continuous_ofReal.mul continuous_const)).tendsto θ₀).comp
        (hθ.comp hψ.tendsto_atTop)
    have h2 : ∀ n, exp (((θ (ψ n) - k₁ (ψ n) * (2 * π) : ℝ) : ℂ) * I) = exp ((t : ℂ) * I) :=
      fun n => by
        rw [← (hψ₀p (n + n₁)).1]
        refine exp_eq_exp_iff_exists_int.2 ⟨-k₁ (ψ n), ?_⟩
        push_cast
        ring
    have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h2 n).symm) h1
    exact fun n => ((hψ₀p (n + n₁)).1).trans h3
  -- everything along the subsequence
  have hpψ := hp.comp hψ.tendsto_atTop
  have hqψ := hq.comp hψ.tendsto_atTop
  have hk₁' : TendstoUniformlyOn (fun n z => (θ (ψ n) : ℂ) * I +
      doubleLog (p (ψ n)) (q (ψ n)) a b c z + G (ψ n) z - k₁ (ψ n) * (2 * π * I)) L₁ atTop S :=
    TendstoUniformlyOn.congr (fun u hu => hψ.tendsto_atTop.eventually (hk₁ u hu))
      (Eventually.of_forall fun n z _ => by simp only [hγ n])
  have hk₂' : TendstoUniformlyOn (fun n z => (θ (ψ n) : ℂ) * I +
      doubleLog (p (ψ n)) (q (ψ n)) a b c (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z) +
      G (ψ n) (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z) - k₂ (ψ n) * (2 * π * I)) L₂ atTop S :=
    TendstoUniformlyOn.congr (fun u hu => hψ.tendsto_atTop.eventually (hk₂ u hu))
      (Eventually.of_forall fun n z _ => by simp only [hγ n])
  -- the matching
  set up : ℂ → ℂ := fun z => (z.re : ℂ) + (|z.im| : ℝ) * I
  have hup : ∀ z ∈ sphere (0 : ℂ) r, up z ∈ S := fun z hz => by
    refine ⟨?_, show (0 : ℝ) ≤ (up z).im by simp [up]⟩
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [← hz, Complex.norm_def, Complex.norm_def, normSq_apply, normSq_apply]
    simp [up, abs_mul_abs_self]
  have hupS : ∀ z ∈ S, up z = z := fun z hz => by
    simp [up, abs_of_nonneg (show (0 : ℝ) ≤ z.im from hz.2), re_add_im]
  have hℓ : ∀ L : ℂ → ℂ, ContinuousOn L S → ContinuousOn (fun z => (L (up z)).re) (sphere 0 r) :=
    fun L hL => continuous_re.comp_continuousOn (hL.comp (by fun_prop) hup)
  have hre : ∀ {F : ℕ → ℂ → ℂ} {L : ℂ → ℂ}, TendstoUniformlyOn F L atTop S →
      TendstoUniformlyOn (fun n z => (F n z).re) (fun z => (L (up z)).re) atTop S :=
    fun {F L} h => (reCLM.uniformContinuous.comp_tendstoUniformlyOn h).congr_right
      fun z hz => by simp [hupS z hz]
  obtain ⟨K, hK⟩ := exists_tendsto_matching (G := fun n => G (ψ n)) (p := p ∘ ψ) (q := q ∘ ψ)
    (a := a) (b := b) (c := c) hr hrR (Eventually.of_forall fun n => hpos _) hpψ hqψ
    (Eventually.of_forall fun n => hG _) (hℓ L₁ hL₁) (hℓ L₂ hL₂) (fun z _ => by simp [up])
    (fun z _ => by simp [up])
    ((hre hk₁').congr (Eventually.of_forall fun n z _ => by simp))
    ((hre hk₂').congr (Eventually.of_forall fun n z _ => by simp))
  simp only [Function.comp_apply] at hK
  have hsigns := matching_signs (p := p ∘ ψ) (q := q ∘ ψ) (Eventually.of_forall fun n => hpos _)
    hpψ hqψ hK
  -- the outer regular part
  have hdl : TendstoUniformlyOn (fun n z => doubleLog (p (ψ n)) (q (ψ n)) a b c z)
      (fun z => ((a + b - c : ℝ) : ℂ) * upperLog z) atTop S := by
    have hqn : Tendsto (fun n => -q (ψ n)) atTop (𝓝 0) := by simpa using hqψ.neg
    have h1 := ((tendstoUniformlyOn_const_mul (a : ℂ)
      (tendstoUniformlyOn_upperLog_sub hr hpψ)).add (tendstoUniformlyOn_const_mul (b : ℂ)
      (tendstoUniformlyOn_upperLog_sub hr hqn))).sub
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ z _ =>
          (dist_self ((c : ℂ) * upperLog z)).trans_lt hε :
        TendstoUniformlyOn (fun _ z => (c : ℂ) * upperLog z) (fun z => (c : ℂ) * upperLog z)
          atTop S)
    refine (h1.congr (Eventually.of_forall fun n z _ => ?_)).congr_right fun z _ => ?_
    · simp [doubleLog]
    · simp only [Pi.add_apply, Pi.sub_apply]
      push_cast
      ring
  set P₁ : ℂ → ℂ := fun z => L₁ z - ((a + b - c : ℝ) : ℂ) * upperLog z - (θ₀ : ℂ) * I
  have hG₁ : TendstoUniformlyOn (fun n => G (ψ n)) P₁ atTop S := by
    have h1 := (hk₁'.sub hdl).sub ((((continuous_ofReal.tendsto θ₀).comp
      (hθ.comp hψ.tendsto_atTop)).mul_const I).tendstoUniformlyOn_const S)
    refine (h1.congr (Eventually.of_forall fun n z _ => ?_)).congr_right fun z _ => ?_
    · simp only [Pi.sub_apply, Function.comp_apply]
      push_cast
      ring
    · simp [P₁]
  -- the inner regular part
  set G' : ℕ → ℂ → ℂ := fun n w => G (ψ n) (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / w)
  have hG' : ∀ n, DifferentiableOn ℂ (G' n) (annulus (p (ψ n) * q (ψ n) / R) R) ∧
      ∀ z ∈ annulus (p (ψ n) * q (ψ n) / R) R, G' n (conj z) = conj (G' n z) := fun n => by
    obtain ⟨hp0, hq0⟩ := hpos (ψ n)
    have hR : 0 < R := hr.trans hrR
    have hz0 : ∀ z ∈ annulus (p (ψ n) * q (ψ n) / R) R, z ≠ 0 := fun z hz =>
      norm_pos_iff.1 ((div_pos (mul_pos hp0 hq0) hR).trans hz.1)
    have hmaps : ∀ z ∈ annulus (p (ψ n) * q (ψ n) / R) R,
        -((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z ∈ annulus (p (ψ n) * q (ψ n) / R) R := fun z hz => by
      have hpq := mul_pos hp0 hq0
      have hzp : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      refine ⟨?_, ?_⟩ <;>
        rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg hpq.le]
      · exact div_lt_div_of_pos_left hpq hzp hz.2
      · rw [div_lt_iff₀ hzp, ← div_lt_iff₀' hR]
        exact hz.1
    refine ⟨(hG _).1.comp (fun z hz => (differentiableAt_const _).div differentiableAt_id
      (hz0 z hz) |>.differentiableWithinAt) hmaps, fun z hz => ?_⟩
    show G _ _ = conj (G _ _)
    rw [show -((p (ψ n) * q (ψ n) : ℝ) : ℂ) / conj z =
      conj (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z) by rw [map_div₀, map_neg, conj_ofReal]]
    exact (hG _).2 _ (hmaps z hz)
  have hlog0 : ∀ {s : ℕ → ℝ}, Tendsto s atTop (𝓝 0) → ∀ e : ℂ,
      TendstoUniformlyOn (fun n z => e * log (1 + (s n : ℂ) / z)) (fun _ => 0) atTop S :=
    fun {s} hs e => ((tendstoUniformlyOn_const_mul e
      ((tendstoUniformlyOn_clog hr hs).mono inter_subset_left))).congr_right fun z _ => by simp
  have hpn : Tendsto (fun n => -p (ψ n)) atTop (𝓝 0) := by simpa using hpψ.neg
  set P₂ : ℂ → ℂ := fun z => L₂ z - (c : ℂ) * upperLog z - ((L₂ r).im : ℂ) * I - (K : ℂ)
  have hswap : ∀ᶠ n in atTop, ∀ w : ℂ, 0 ≤ w.im → ‖w‖ = r →
      doubleLog (p (ψ n)) (q (ψ n)) a b c (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / w) =
        (((a - c) * Real.log (p (ψ n)) + (b - c) * Real.log (q (ψ n)) : ℝ) : ℂ) +
          ((a - c) * π : ℝ) * I + (c : ℂ) * upperLog w +
          a * log (1 + (q (ψ n) : ℂ) / w) + b * log (1 + ((-p (ψ n) : ℝ) : ℂ) / w) := by
    filter_upwards [hψ.tendsto_atTop.eventually hsmall] with n ⟨hpr, hqr⟩ w hw hwn
    rw [doubleLog_swap a b c (hpos _).1 (hpos _).2 hw (hwn ▸ hpr) (hwn ▸ hqr), ofReal_neg,
      neg_div, ← sub_eq_add_neg]
  -- the arguments at the point `r` on the inner sheet
  have hη : Tendsto (fun n => θ (ψ n) + (a - c) * π - k₂ (ψ n) * (2 * π)) atTop
      (𝓝 (L₂ r).im) := by
    refine ((continuous_im.tendsto _).comp (hk₂'.tendsto_at (hrS r (abs_of_pos hr)))).congr' ?_
    filter_upwards [hψ.tendsto_atTop.eventually hsmall, hswap] with n ⟨hpr, hqr⟩ hs
    have hm := (mem_annulus_of_semicircle hr hrR (hpos (ψ n)).1 (hpos (ψ n)).2 hpr hqr
      (hrS r (abs_of_pos hr)).1).1
    have hGi : (G' n r).im = 0 := by
      have := (hG' n).2 _ hm
      rw [conj_ofReal] at this
      exact conj_eq_iff_im.1 this.symm
    have him : ∀ s : ℝ, |s| < r → (log (1 + (s : ℂ) / r)).im = 0 := fun s hs => by
      rw [← ofReal_div, ← ofReal_one, ← ofReal_add, log_im, arg_ofReal_of_nonneg]
      have := neg_abs_le (s / r)
      have h2 : |s / r| < 1 := by rwa [abs_div, abs_of_pos hr, div_lt_one hr]
      linarith
    simp only [G'] at hGi
    simp only [Function.comp_apply]
    rw [hs r (by simp) (by simp [abs_of_pos hr])]
    simp only [sub_im, add_im, hGi, mul_im, him (q (ψ n)) (by rwa [abs_of_pos (hpos _).2]),
      him (-p (ψ n)) (by rwa [abs_neg, abs_of_pos (hpos _).1]),
      upperLog_im_of_pos (z := (r : ℂ)) (by simp) (by simpa using hr)]
    simp
  have hG₂ : TendstoUniformlyOn G' P₂ atTop S := by
    have hc : TendstoUniformlyOn (fun _ z => (c : ℂ) * upperLog z)
        (fun z => (c : ℂ) * upperLog z) (atTop : Filter ℕ) S :=
      Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ z _ =>
        (dist_self _).trans_lt hε
    have h1 := (((hk₂'.sub hc).sub (hlog0 hqψ a)).sub (hlog0 hpn b)).sub
      ((((continuous_ofReal.tendsto _).comp hη).mul_const I |>.add
        ((continuous_ofReal.tendsto _).comp hK)).tendstoUniformlyOn_const S)
    refine (h1.congr ?_).congr_right fun z _ => ?_
    · filter_upwards [hswap] with n hs z hz
      simp only [Pi.sub_apply, Function.comp_apply, G']
      rw [hs z hz.2 (mem_sphere_zero_iff_norm.1 hz.1)]
      push_cast
      ring
    · simp only [Pi.sub_apply, P₂]
      ring
  -- bounds and limits
  have hbound : ∀ (F : ℕ → ℂ → ℂ) (P : ℂ → ℂ), ContinuousOn P S → TendstoUniformlyOn F P atTop S →
      (∀ n, ∀ z ∈ annulus (p (ψ n) * q (ψ n) / R) R, F n (conj z) = conj (F n z)) →
      ∃ C, ∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) r, ‖F n z‖ ≤ C := fun F P hP hF hFs => by
    obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hP
    refine ⟨C + 1, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hF 1 one_pos,
      hψ.tendsto_atTop.eventually hsmall] with n hn ⟨hpr, hqr⟩ z hz
    have hb : ∀ z ∈ S, ‖F n z‖ ≤ C + 1 := fun z hz => by
      have h1 := hn z hz
      rw [dist_eq_norm] at h1
      linarith [norm_le_norm_add_norm_sub' (F n z) (P z), hC z hz, norm_sub_rev (P z) (F n z)]
    rcases le_total 0 z.im with h | h
    · exact hb z ⟨hz, h⟩
    · have hm := (mem_annulus_of_semicircle hr hrR (hpos (ψ n)).1 (hpos (ψ n)).2 hpr hqr
        (show conj z ∈ sphere (0 : ℂ) r by simpa using hz)).1
      rw [show z = conj (conj z) from (conj_conj z).symm, hFs n _ hm, norm_conj]
      exact hb _ ⟨by simpa using hz, show (0 : ℝ) ≤ (conj z).im by simpa using h⟩
  have hlogS : ∀ e : ℂ, ContinuousOn (fun z => e * upperLog z) S := fun e z hz =>
    ((differentiableAt_upperLog hz.2 (hS0 z hz)).continuousAt.const_mul e).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hbound (fun n => G (ψ n)) P₁ ((hL₁.sub (hlogS _)).sub continuousOn_const)
    hG₁ fun n => (hG _).2
  obtain ⟨C₂, hC₂⟩ := hbound G' P₂ (((hL₂.sub (hlogS _)).sub continuousOn_const).sub
    continuousOn_const) hG₂ fun n => (hG' n).2
  have hpq0 : Tendsto (fun n => p (ψ n) * q (ψ n)) atTop (𝓝 0) := by simpa using hpψ.mul hqψ
  have hρ : Tendsto (fun n => p (ψ n) * q (ψ n) / r) atTop (𝓝 0) := by
    simpa using hpq0.div_const r
  have hlt : ∀ n, p (ψ n) * q (ψ n) / R < p (ψ n) * q (ψ n) / r := fun n =>
    div_lt_div_of_pos_left (mul_pos (hpos _).1 (hpos _).2) hr hrR
  have hρ0 : ∀ n, 0 ≤ p (ψ n) * q (ψ n) / R := fun n =>
    div_nonneg (mul_pos (hpos _).1 (hpos _).2).le (hr.trans hrR).le
  have hflip : ∀ n, ∀ z : ℂ, ‖z‖ = p (ψ n) * q (ψ n) / r →
      ‖-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z‖ = r ∧
        -((p (ψ n) * q (ψ n) : ℝ) : ℂ) / (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z) = z :=
          fun n z hz => by
    have hpq := mul_pos (hpos (ψ n)).1 (hpos (ψ n)).2
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ div_pos hpq hr)
    refine ⟨?_, ?_⟩
    · rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg hpq.le, hz, div_div_eq_mul_div,
        mul_comm, mul_div_assoc, div_self hpq.ne', mul_one]
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (neg_ne_zero.2 (ofReal_ne_zero.2 hpq.ne'))]
  obtain ⟨g₁, -, hg₁d, hg₁s, -, hg₁u⟩ := exists_limit_annulus (G := fun n => G (ψ n)) (L := P₁)
    (ρ := fun n => p (ψ n) * q (ψ n) / R) (ρ' := fun n => p (ψ n) * q (ψ n) / r) (C := C₂)
    hr hrR (Eventually.of_forall hlt) hρ (Eventually.of_forall hρ0)
    (Eventually.of_forall fun n => hG _) (hC₂.mono fun n hn z hz => by
      obtain ⟨h1, h2⟩ := hflip n z (mem_sphere_zero_iff_norm.1 hz)
      have := hn _ (mem_sphere_zero_iff_norm.2 h1)
      simp only [G', h2] at this
      exact this) hG₁
  obtain ⟨g₂, -, hg₂d, hg₂s, -, hg₂u⟩ := exists_limit_annulus (G := G') (L := P₂)
    (ρ := fun n => p (ψ n) * q (ψ n) / R) (ρ' := fun n => p (ψ n) * q (ψ n) / r) (C := C₁)
    hr hrR (Eventually.of_forall hlt) hρ (Eventually.of_forall hρ0)
    (Eventually.of_forall hG') (hC₁.mono fun n hn z hz => by
      obtain ⟨h1, -⟩ := hflip n z (mem_sphere_zero_iff_norm.1 hz)
      exact hn _ (mem_sphere_zero_iff_norm.2 h1)) hG₂
  refine ⟨ψ, θ₀, c, K, g₁, g₂, hψ, fun n => ⟨hγ n, hθexp n⟩, hsigns, hK, hg₁d, hg₂d,
    fun z hz => ⟨hg₁s z (ball_subset_closedBall hz), hg₂s z (ball_subset_closedBall hz)⟩,
    fun z hz hz0 => ?_⟩
  have hzr : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz.1).le
  have hz1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hg1 := (hg₁u _ hz1).tendsto_at (x := z) ⟨le_rfl, hzr⟩
  have hg2 := (hg₂u _ hz1).tendsto_at (x := z) ⟨le_rfl, hzr⟩
  have hlog : ∀ {s : ℕ → ℝ}, Tendsto s atTop (𝓝 0) →
      Tendsto (fun n => log (1 + (s n : ℂ) / z)) atTop (𝓝 0) := fun {s} hs => by
    have := (tendstoUniformlyOn_clog hz1 hs).tendsto_at (x := z) (by simp)
    simpa using this
  constructor
  · have h1 : Tendsto (fun n => exp (doubleLog (p (ψ n)) (q (ψ n)) a b c z + G (ψ n) z)) atTop
        (𝓝 (exp (((a + b - c : ℝ) : ℂ) * upperLog z + g₁ z))) := by
      refine (continuous_exp.tendsto _).comp (Tendsto.add ?_ hg1)
      have h2 : Tendsto (fun n => ((a + b - c : ℝ) : ℂ) * upperLog z +
          a * log (1 + ((-p (ψ n) : ℝ) : ℂ) / z) + b * log (1 + (q (ψ n) : ℂ) / z)) atTop
          (𝓝 (((a + b - c : ℝ) : ℂ) * upperLog z + a * 0 + b * 0)) :=
        (tendsto_const_nhds.add ((hlog hpn).const_mul _)).add ((hlog hqψ).const_mul _)
      rw [mul_zero, mul_zero, add_zero, add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hpψ.eventually (gt_mem_nhds hz1), hqψ.eventually (gt_mem_nhds hz1)]
        with n hpn hqn
      simp only [Function.comp_apply] at hpn hqn
      rw [doubleLog_eq a b c hz.2 (by rwa [abs_of_pos (hpos _).1])
        (by rwa [abs_of_pos (hpos _).2]), ofReal_neg, neg_div, ← sub_eq_add_neg]
    rw [add_assoc, exp_add]
    refine (h1.const_mul (exp ((θ₀ : ℂ) * I))).congr fun n => ?_
    rw [hγ n, ← hθexp n, ← exp_add, add_assoc]
  · have h1 : Tendsto (fun n => exp (doubleLog (p (ψ n)) (q (ψ n)) a b c
        (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z) + G' n z)) atTop
        (𝓝 (exp ((K : ℂ) + ((a - c) * π : ℝ) * I + (c : ℂ) * upperLog z + g₂ z))) := by
      refine (continuous_exp.tendsto _).comp (Tendsto.add ?_ hg2)
      have h2 : Tendsto (fun n =>
          (((a - c) * Real.log (p (ψ n)) + (b - c) * Real.log (q (ψ n)) : ℝ) : ℂ) +
          ((a - c) * π : ℝ) * I + (c : ℂ) * upperLog z + a * log (1 + (q (ψ n) : ℂ) / z) +
          b * log (1 + ((-p (ψ n) : ℝ) : ℂ) / z)) atTop
          (𝓝 ((K : ℂ) + ((a - c) * π : ℝ) * I + (c : ℂ) * upperLog z + a * 0 + b * 0)) :=
        (((((continuous_ofReal.tendsto K).comp hK).add_const _).add_const _).add
          ((hlog hqψ).const_mul _)).add ((hlog hpn).const_mul _)
      rw [mul_zero, mul_zero, add_zero, add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hpψ.eventually (gt_mem_nhds hz1), hqψ.eventually (gt_mem_nhds hz1)]
        with n hpn hqn
      simp only [Function.comp_apply] at hpn hqn
      rw [doubleLog_swap a b c (hpos _).1 (hpos _).2 hz.2 hpn hqn, ofReal_neg, neg_div,
        ← sub_eq_add_neg]
    rw [show (((θ₀ + (a - c) * π : ℝ) : ℂ) * I + (K : ℂ) + (c : ℂ) * upperLog z + g₂ z) =
        (θ₀ : ℂ) * I + ((K : ℂ) + ((a - c) * π : ℝ) * I + (c : ℂ) * upperLog z + g₂ z) by
      push_cast; ring, exp_add]
    refine (h1.const_mul (exp ((θ₀ : ℂ) * I))).congr fun n => ?_
    simp only [G']
    rw [hγ n, ← hθexp n, ← exp_add, add_assoc]

end BorderedFloer.Strips.East

/-
The matching condition of a limit in which two sheets merge.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleCover
import Canon.Lemmas.BorderedFloer.Strips.East.Matching
import Canon.Lemmas.RiemannSurface.SectorLogarithmAnnulus
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The matching condition in the limit

On two merging sheets the mean of the real part of a holomorphic function over a circle does not
depend on the radius in the annulus.  So where the moduli of the surface projection converge on the
outer semicircles of both sheets, the difference `(a - c) log p + (b - c) log q` of the constants
of the two sheets converges, and as `p` and `q` tend to zero the two exponents have opposite signs
unless both vanish.

## Main results

* `BorderedFloer.Strips.East.exists_tendsto_matching`: the difference converges.
* `BorderedFloer.Strips.East.matching_signs`: the signs.
-/

open Set Filter Metric Complex SectorPuncture Real
open scoped ComplexConjugate Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

variable {ι : Type*} {l : Filter ι}

/-- The mean of a uniform limit of continuous functions is the limit of the means. -/
theorem tendsto_circleAverage {f : ι → ℂ → ℝ} {g : ℂ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ᶠ n in l, ContinuousOn (f n) (sphere 0 r)) (hg : ContinuousOn g (sphere 0 r))
    (h : TendstoUniformlyOn f g l (sphere 0 r)) :
    Tendsto (fun n => circleAverage (f n) 0 r) l (𝓝 (circleAverage g 0 r)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)] with n hn hd
  have hsub : CircleIntegrable (f n - g) 0 r := (hn.sub hg).circleIntegrable hr
  rw [Real.dist_eq, ← circleAverage_sub (hn.circleIntegrable hr) (hg.circleIntegrable hr)]
  refine (abs_circleAverage_le_circleAverage_abs.trans (circleAverage_mono_on_of_le_circle
    (a := ε / 2) hsub.abs fun x hx => ?_)).trans_lt (by linarith)
  rw [abs_of_nonneg hr] at hx
  have := hd x hx
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

/-- **The mean of the real part of a holomorphic function on an annulus does not depend on the
radius.** -/
theorem circleAverage_re_eq {G : ℂ → ℂ} {r₁ r₂ r r' : ℝ} (hG : DifferentiableOn ℂ G (annulus r₁ r₂))
    (h0 : 0 < r') (h1 : r₁ < r') (hle : r' ≤ r) (h2 : r < r₂) :
    circleAverage (fun z => (G z).re) 0 r = circleAverage (fun z => (G z).re) 0 r' := by
  have hsub : closedBall (0 : ℂ) r \ ball 0 r' ⊆ annulus r₁ r₂ := fun z hz => by
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨h1.trans_le hz.2, hz.1.trans_lt h2⟩
  have hint : ∀ s, r' ≤ s → s ≤ r → CircleIntegrable G 0 s := fun s hs hs' =>
    ((hG.continuousOn.mono hsub).mono fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      simp [hz, hs, hs']).circleIntegrable (h0.le.trans hs)
  have havg : circleAverage G 0 r = circleAverage G 0 r' := by
    rw [circleAverage_eq_circleIntegral (h0.trans_le hle).ne',
      circleAverage_eq_circleIntegral h0.ne',
      circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable h0 hle
        countable_empty (hG.continuousOn.mono hsub) fun z hz =>
          hG.differentiableAt ((isOpen_annulus r₁ r₂).mem_nhds (hsub
            ⟨ball_subset_closedBall hz.1.1, fun e => hz.1.2 (ball_subset_closedBall e)⟩))]
  have key := fun s (hs : r' ≤ s) (hs' : s ≤ r) =>
    Complex.reCLM.circleAverage_comp_comm (hint s hs hs')
  simp only [Function.comp_def, reCLM_apply] at key
  rw [key r hle le_rfl, key r' le_rfl hle, havg]

/-- The mean over the small circle is that over the large one of the function read through
`w ↦ -s / w`, for a function invariant under conjugation. -/
theorem circleAverage_neg_div {f : ℂ → ℝ} {r s : ℝ} (hr : r ≠ 0)
    (hf : ∀ z ∈ sphere (0 : ℂ) |s / r|, f (conj z) = f z) :
    circleAverage (fun w => f (-(s : ℂ) / w)) 0 r = circleAverage f 0 (s / r) := by
  rw [circleAverage_eq_integral_add (f := f) π, circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show f (-(s : ℂ) / circleMap 0 r θ) = f (circleMap 0 (s / r) (θ + π))
  rw [← hf _ (circleMap_mem_sphere' _ _ _)]
  congr 1
  simp only [circleMap, zero_add, map_mul, conj_ofReal, ← exp_conj, map_add, conj_I, ofReal_add]
  rw [show ((θ : ℂ) + π) * -I = -((θ : ℂ) * I) +
    -((π : ℂ) * I) by ring, Complex.exp_add, Complex.exp_neg,
    Complex.exp_neg, exp_pi_mul_I]
  have := ofReal_ne_zero.2 hr
  push_cast
  field_simp

variable {p q : ι → ℝ} {G : ι → ℂ → ℂ} {a b c r R : ℝ} {ℓ₁ ℓ₂ : ℂ → ℝ}

/-- The real part of the singular part is a combination of logarithms of moduli. -/
theorem doubleLog_re (p q a b c : ℝ) (z : ℂ) :
    (doubleLog p q a b c z).re =
      a * Real.log ‖z - p‖ + b * Real.log ‖z + q‖ - c * Real.log ‖z‖ := by
  simp [doubleLog, upperLog_re]

/-- A function of the moduli on a full circle from its values on the upper semicircle. -/
theorem tendstoUniformlyOn_sphere {f : ι → ℂ → ℝ} {g : ℂ → ℝ} {r : ℝ}
    (hf : ∀ᶠ n in l, ∀ z ∈ sphere (0 : ℂ) r, f n (conj z) = f n z)
    (hg : ∀ z ∈ sphere (0 : ℂ) r, g (conj z) = g z)
    (h : TendstoUniformlyOn f g l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    TendstoUniformlyOn f g l (sphere 0 r) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε, hf] with n hn hfn z hz
  rcases le_total 0 z.im with hi | hi
  · exact hn z ⟨hz, hi⟩
  · rw [← hfn z hz, ← hg z hz]
    exact hn _ ⟨by simpa using hz, show (0 : ℝ) ≤ (conj z).im by simpa using hi⟩

/-- The logarithms of moduli near one tend to zero uniformly on a circle. -/
theorem tendstoUniformlyOn_log_norm {s : ι → ℝ} (hr : 0 < r) (hs : Tendsto s l (𝓝 0)) :
    TendstoUniformlyOn (fun n z => Real.log ‖1 + (s n : ℂ) / z‖) 0 l (sphere 0 r) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hc : ContinuousAt (fun w : ℂ => Real.log ‖1 + w‖) 0 :=
    ((continuous_const.add continuous_id).norm.continuousAt).log (by simp)
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.1 hc ε hε
  filter_upwards [Metric.tendsto_nhds.1 hs (δ * r) (by positivity)] with n hn z hz
  have hw : dist ((s n : ℂ) / z) 0 < δ := by
    rw [dist_zero_right, norm_div, norm_real, mem_sphere_zero_iff_norm.1 hz, div_lt_iff₀ hr]
    simpa using hn
  simpa [dist_comm] using hδs hw

/-- **The difference of the constants of the two sheets converges.** -/
theorem exists_tendsto_matching (hr : 0 < r) (hrR : r < R)
    (hpos : ∀ᶠ n in l, 0 < p n ∧ 0 < q n) (hp : Tendsto p l (𝓝 0)) (hq : Tendsto q l (𝓝 0))
    (hG : ∀ᶠ n in l, DifferentiableOn ℂ (G n) (annulus (p n * q n / R) R) ∧
      ∀ z ∈ annulus (p n * q n / R) R, G n (conj z) = conj (G n z))
    (hℓ₁ : ContinuousOn ℓ₁ (sphere 0 r)) (hℓ₂ : ContinuousOn ℓ₂ (sphere 0 r))
    (hs₁ : ∀ z ∈ sphere (0 : ℂ) r, ℓ₁ (conj z) = ℓ₁ z)
    (hs₂ : ∀ z ∈ sphere (0 : ℂ) r, ℓ₂ (conj z) = ℓ₂ z)
    (hout : TendstoUniformlyOn (fun n z => (doubleLog (p n) (q n) a b c z + G n z).re) ℓ₁ l
      (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hin : TendstoUniformlyOn (fun n w =>
      (doubleLog (p n) (q n) a b c (-((p n * q n : ℝ) : ℂ) / w) +
      G n (-((p n * q n : ℝ) : ℂ) / w)).re) ℓ₂ l (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im})) :
    ∃ K, Tendsto (fun n => (a - c) * Real.log (p n) + (b - c) * Real.log (q n)) l (𝓝 K) := by
  set κ := fun n => (a - c) * Real.log (p n) + (b - c) * Real.log (q n) with hκ
  have hsmall : ∀ᶠ n in l, (0 < p n ∧ 0 < q n) ∧ p n < r ∧ q n < r :=
    hpos.and ((hp.eventually (gt_mem_nhds hr)).and (hq.eventually (gt_mem_nhds hr)))
  have hneg : Tendsto (fun n => -p n) l (𝓝 0) := by simpa using hp.neg
  -- the two error terms
  set P := fun n z => a * Real.log ‖1 + ((-p n : ℝ) : ℂ) / z‖ + b * Real.log ‖1 + (q n : ℂ) / z‖
  set P' := fun n z => a * Real.log ‖1 + (q n : ℂ) / z‖ + b * Real.log ‖1 + ((-p n : ℝ) : ℂ) / z‖
  have hP : ∀ f g : ι → ℂ → ℝ, TendstoUniformlyOn f 0 l (sphere 0 r) →
      TendstoUniformlyOn g 0 l (sphere 0 r) →
      TendstoUniformlyOn (fun n z => a * f n z + b * g n z) 0 l (sphere 0 r) := fun f g hf hg => by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    set C := |a| + |b| + 1
    have hC : 0 < C := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hf (ε / C) (by positivity),
      Metric.tendstoUniformlyOn_iff.1 hg (ε / C) (by positivity)] with n h1 h2 z hz
    have h3 := h1 z hz
    have h4 := h2 z hz
    simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at h3 h4 ⊢
    calc |a * f n z + b * g n z| ≤ |a * f n z| + |b * g n z| := abs_add_le _ _
      _ ≤ |a| * (ε / C) + |b| * (ε / C) := by
        rw [abs_mul, abs_mul]
        gcongr
      _ < ε := by
        rw [← add_mul, mul_div_assoc', div_lt_iff₀ hC, mul_comm]
        exact (mul_lt_mul_iff_right₀ hε).2 (lt_add_one _)
  have hPt : TendstoUniformlyOn P 0 l (sphere 0 r) :=
    hP _ _ (tendstoUniformlyOn_log_norm hr hneg) (tendstoUniformlyOn_log_norm hr hq)
  have hPt' : TendstoUniformlyOn P' 0 l (sphere 0 r) :=
    hP _ _ (tendstoUniformlyOn_log_norm hr hq) (tendstoUniformlyOn_log_norm hr hneg)
  -- real parts on the two circles
  have hlog : ∀ n, p n < r → q n < r → 0 < p n → 0 < q n → ∀ z ∈ sphere (0 : ℂ) r,
      ((doubleLog (p n) (q n) a b c z).re = (a + b - c) * Real.log r + P n z) ∧
      ((doubleLog (p n) (q n) a b c (-((p n * q n : ℝ) : ℂ) / z)).re =
        κ n + c * Real.log r + P' n z) := by
    intro n hpr hqr hp0 hq0 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hr)
    have hne : ∀ s : ℝ, |s| < r → ‖1 + (s : ℂ) / z‖ ≠ 0 := fun s hs e => by
      have h1 : (s : ℂ) / z = -1 := by linear_combination (norm_eq_zero.1 e)
      have h2 := congrArg norm h1
      rw [norm_div, norm_real, Real.norm_eq_abs, hz, norm_neg, norm_one,
        div_eq_one_iff_eq hr.ne'] at h2
      linarith
    have h1 := hne (q n) (by rwa [abs_of_pos hq0])
    have h2 := hne (-p n) (by rwa [abs_neg, abs_of_pos hp0])
    constructor
    · rw [doubleLog_re, show z - (p n : ℂ) = z * (1 + ((-p n : ℝ) : ℂ) / z) by
          field_simp; push_cast; ring,
        show z + (q n : ℂ) = z * (1 + (q n : ℂ) / z) by field_simp, norm_mul, norm_mul, hz,
        Real.log_mul hr.ne' h2, Real.log_mul hr.ne' h1]
      simp only [P]
      ring
    · have hsq : (p n * q n : ℝ) / r ≠ 0 := by positivity
      rw [doubleLog_re, show -((p n * q n : ℝ) : ℂ) / z - (p n : ℂ) =
          -(p n : ℂ) * (1 + (q n : ℂ) / z) by push_cast; ring,
        show -((p n * q n : ℝ) : ℂ) / z + (q n : ℂ) =
          (q n : ℂ) * (1 + ((-p n : ℝ) : ℂ) / z) by push_cast; ring,
        norm_mul, norm_mul, norm_div, norm_neg, norm_neg, norm_real, norm_real, norm_real, hz,
        Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hq0.le,
        Real.norm_of_nonneg (mul_pos hp0 hq0).le, Real.log_mul hp0.ne' h1, Real.log_mul hq0.ne' h2,
        Real.log_div (mul_pos hp0 hq0).ne' hr.ne', Real.log_mul hp0.ne' hq0.ne', hκ]
      simp only [P']
      ring
  have hev : ∀ᶠ n in l, (0 < p n ∧ 0 < q n) ∧ p n < r ∧ q n < r ∧
      DifferentiableOn ℂ (G n) (annulus (p n * q n / R) R) ∧
      (∀ z ∈ annulus (p n * q n / R) R, G n (conj z) = conj (G n z)) ∧
      0 < p n * q n / r ∧ p n * q n / R < p n * q n / r ∧ p n * q n / r < r := by
    filter_upwards [hsmall, hG] with n ⟨⟨hp0, hq0⟩, hpr, hqr⟩ ⟨hd, hs⟩
    refine ⟨⟨hp0, hq0⟩, hpr, hqr, hd, hs, by positivity,
      div_lt_div_of_pos_left (mul_pos hp0 hq0) hr hrR, ?_⟩
    rw [div_lt_iff₀ hr]
    exact mul_lt_mul'' hpr hqr hp0.le hq0.le
  -- both functions on the whole circles
  set M₁ := fun n z => (G n z).re
  set M₂ := fun n w => (G n (-((p n * q n : ℝ) : ℂ) / w)).re
  have hmemr : ∀ n, p n * q n / R < r → ∀ z ∈ sphere (0 : ℂ) r,
      z ∈ annulus (p n * q n / R) R := fun n hn z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ hn, hz ▸ hrR⟩
  have hmems : ∀ n, 0 < p n → 0 < q n → p n * q n / R < p n * q n / r → p n * q n / r < r →
      ∀ w ∈ sphere (0 : ℂ) r, -((p n * q n : ℝ) : ℂ) / w ∈ annulus (p n * q n / R) R := by
    intro n hp0 hq0 hn hn' w hw
    rw [mem_sphere_zero_iff_norm] at hw
    show _ < _ ∧ _
    rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg (mul_pos hp0 hq0).le, hw]
    exact ⟨hn, hn'.trans hrR⟩
  have hT₁ : TendstoUniformlyOn M₁ (fun z => ℓ₁ z - (a + b - c) * Real.log r) l (sphere 0 r) := by
    refine tendstoUniformlyOn_sphere ?_ (fun z hz => by rw [hs₁ z hz]) ?_
    · filter_upwards [hev] with n ⟨_, _, _, _, hs, _, h1, h2⟩ z hz
      simp only [M₁, hs z (hmemr n (h1.trans h2) z hz), conj_re]
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [hev, Metric.tendstoUniformlyOn_iff.1 hout (ε / 2) (half_pos hε),
        Metric.tendstoUniformlyOn_iff.1 hPt (ε / 2) (half_pos hε)]
        with n ⟨⟨hp0, hq0⟩, hpr, hqr, _⟩ h1 h2 z hz
      have h3 := h1 z hz
      have h4 := h2 z hz.1
      simp only [Pi.zero_apply, Real.dist_eq, add_re, (hlog n hpr hqr hp0 hq0 z hz.1).1,
        zero_sub, abs_neg] at h3 h4 ⊢
      rw [abs_lt] at h3 h4 ⊢
      constructor <;> simp only [M₁] <;> linarith
  have hT₂ : TendstoUniformlyOn (fun n w => M₂ n w + κ n) (fun z => ℓ₂ z - c * Real.log r) l
      (sphere 0 r) := by
    refine tendstoUniformlyOn_sphere ?_ (fun z hz => by rw [hs₂ z hz]) ?_
    · filter_upwards [hev] with n ⟨⟨hp0, hq0⟩, _, _, _, hs, _, h1, h2⟩ z hz
      have hmem := hmems n hp0 hq0 h1 h2 z hz
      simp only [M₂]
      rw [show -((p n * q n : ℝ) : ℂ) / conj z = conj (-((p n * q n : ℝ) : ℂ) / z) by
        rw [map_div₀, map_neg, conj_ofReal], hs _ hmem, conj_re]
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [hev, Metric.tendstoUniformlyOn_iff.1 hin (ε / 2) (half_pos hε),
        Metric.tendstoUniformlyOn_iff.1 hPt' (ε / 2) (half_pos hε)]
        with n ⟨⟨hp0, hq0⟩, hpr, hqr, _⟩ h1 h2 z hz
      have h3 := h1 z hz
      have h4 := h2 z hz.1
      simp only [Pi.zero_apply, Real.dist_eq, add_re, (hlog n hpr hqr hp0 hq0 z hz.1).2,
        zero_sub, abs_neg] at h3 h4 ⊢
      rw [abs_lt] at h3 h4 ⊢
      constructor <;> simp only [M₂] <;> linarith
  have hcont : ∀ᶠ n in l, ContinuousOn (M₁ n) (sphere 0 r) ∧
      ContinuousOn (M₂ n) (sphere 0 r) := by
    filter_upwards [hev] with n ⟨⟨hp0, hq0⟩, _, _, hd, _, _, h1, h2⟩
    refine ⟨continuous_re.comp_continuousOn (hd.continuousOn.mono (hmemr n (h1.trans h2))),
      continuous_re.comp_continuousOn (hd.continuousOn.comp (continuousOn_const.div continuousOn_id
        fun w hw => ne_zero_of_mem_sphere hr.ne' ⟨w, hw⟩) (hmems n hp0 hq0 h1 h2))⟩
  have hA := tendsto_circleAverage hr.le (hcont.mono fun n hn => hn.1)
    (hℓ₁.sub continuousOn_const) hT₁
  have hB := tendsto_circleAverage hr.le
    (hcont.mono fun n hn => hn.2.add continuousOn_const) (hℓ₂.sub continuousOn_const) hT₂
  refine ⟨_, (hB.sub hA).congr' ?_⟩
  filter_upwards [hev, hcont] with n ⟨⟨hp0, hq0⟩, _, _, hd, hs, h0, h1, h2⟩ ⟨_, hc2⟩
  have heq : circleAverage (M₂ n) 0 r = circleAverage (M₁ n) 0 r := by
    simp only [M₁, M₂]
    rw [circleAverage_neg_div (f := fun z => (G n z).re) hr.ne' fun z hz => ?_,
      circleAverage_re_eq hd h0 h1 h2.le hrR]
    rw [abs_of_pos h0, mem_sphere_zero_iff_norm] at hz
    rw [hs z ⟨hz ▸ h1, hz ▸ h2.trans hrR⟩, conj_re]
  rw [circleAverage_add (hc2.circleIntegrable hr.le) (circleIntegrable_const _ _ _),
    circleAverage_const, heq, hκ]
  ring

/-- **The signs of the exponents**: as `p` and `q` tend to zero they are opposite, unless both
exponents vanish. -/
theorem matching_signs [l.NeBot] {α β : ℝ} (hpos : ∀ᶠ n in l, 0 < p n ∧ 0 < q n)
    (hp : Tendsto p l (𝓝 0)) (hq : Tendsto q l (𝓝 0)) {K : ℝ}
    (hK : Tendsto (fun n => α * Real.log (p n) + β * Real.log (q n)) l (𝓝 K)) :
    α * β < 0 ∨ (α = 0 ∧ β = 0) := by
  have key : ∀ α' β' K' : ℝ,
      Tendsto (fun n => α' * Real.log (p n) + β' * Real.log (q n)) l (𝓝 K') →
      0 ≤ α' → 0 ≤ β' → α' + β' ≤ 0 := by
    intro α' β' K' hK' hα hβ
    by_contra hlt
    obtain ⟨δ, hδ, hne⟩ := exists_forall_matching_ne hα hβ (not_le.1 hlt) (|K'| + 1)
    obtain ⟨n, ⟨hp0, hq0⟩, hpn, hqn, hn⟩ := (hpos.and ((hp.eventually (gt_mem_nhds hδ)).and
      ((hq.eventually (gt_mem_nhds hδ)).and
        (Metric.tendsto_nhds.1 hK' 1 one_pos)))).exists
    refine hne (p n) ⟨hp0, hpn⟩ (q n) ⟨hq0, hqn⟩ _ ?_ rfl
    rw [Real.dist_eq] at hn
    linarith [abs_sub_abs_le_abs_sub (α' * Real.log (p n) + β' * Real.log (q n)) K']
  by_contra! h
  obtain ⟨hmul, h0⟩ := h
  rcases le_or_gt 0 α with hα | hα <;> rcases le_or_gt 0 β with hβ | hβ
  · exact h0 (by linarith [key α β K hK hα hβ]) (by linarith [key α β K hK hα hβ])
  · rcases hα.lt_or_eq with hα' | rfl
    · exact (mul_neg_of_pos_of_neg hα' hβ).not_ge hmul
    · have := key 0 (-β) (-K) (by simpa using hK.neg) le_rfl (by linarith)
      linarith
  · rcases hβ.lt_or_eq with hβ' | rfl
    · exact (mul_neg_of_neg_of_pos hα hβ').not_ge hmul
    · have := key (-α) 0 (-K) (by simpa using hK.neg) (by linarith) le_rfl
      linarith
  · have := key (-α) (-β) (-K) (hK.neg.congr fun n => by ring) (by linarith) (by linarith)
    linarith

end BorderedFloer.Strips.East

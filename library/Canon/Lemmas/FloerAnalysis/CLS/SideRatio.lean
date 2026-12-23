/-
The ratio of the forms of the two side points of a closed curve and its argument along it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.TRI.DivisorPencil

/-!
# The two side points of a curve

Let `p` be the point of a closed curve `c` at the angle `θ`, with velocity `v`, and let
`κ = ε i v` for a small positive `ε`.  The ratio `R` of the forms of `κ` and `-κ` at `p` has a
simple zero at the point left of the curve and a simple pole at the one on the right.  It has
positive real part away from `p`, and along `c` it turns once counterclockwise each time the
angle passes `θ`: a continuous argument of it along `c` is `arg R + 2 π (⌈(φ - θ) / 2 π⌉ - 1)`.

## Main results

* `FloerAnalysis.continuousAt_pencilRatio`: the ratio is continuous off the two points.
* `FloerAnalysis.re_pencilRatio_pos`: away from `p` it has positive real part.
* `FloerAnalysis.eventually_sideRatio`: the argument along the curve.
-/

noncomputable section

open Set Filter Metric Topology Complex HeegaardFloer HeegaardFloer.DivisorLift
open scoped Manifold ContDiff Real

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The quotient of the forms of `κ` and of `-κ` about `p`. -/
def pencilRatio (p : S) (κ : ℂ) (s : S) : ℂ :=
  pencilForm p κ s / pencilForm p (-κ) s

/-- The coordinate about `p` of a point of the chart at `p`. -/
theorem pencilForm_of_mem {p : S} (κ : ℂ) {s : S} (hs : s ∈ (chartAt ℂ p).source) :
    pencilForm p κ s = (chartAt ℂ p s - chartAt ℂ p p) -
      κ * ((max (radius p - ‖chartAt ℂ p s - chartAt ℂ p p‖) 0 : ℝ) : ℂ) := by
  simp [pencilForm, pointPair, hs]

/-- Outside the chart at `p` every form is one. -/
theorem pencilForm_of_notMem {p : S} (κ : ℂ) {s : S} (hs : s ∉ (chartAt ℂ p).source) :
    pencilForm p κ s = 1 := by
  simp [pencilForm, pointPair, hs]

/-- Away from `p`, for small `κ`, the ratio has positive real part. -/
theorem re_pencilRatio_pos {p : S} {κ : ℂ} {ρ : ℝ} (hκ : ‖κ‖ * radius p < ρ) {s : S}
    (hs : s ∈ (chartAt ℂ p).source → ρ ≤ ‖chartAt ℂ p s - chartAt ℂ p p‖) :
    pencilForm p κ s ≠ 0 ∧ pencilForm p (-κ) s ≠ 0 ∧ 0 < (pencilRatio p κ s).re := by
  by_cases h : s ∈ (chartAt ℂ p).source
  · rw [pencilRatio, pencilForm_of_mem κ h, pencilForm_of_mem (-κ) h, neg_mul, sub_neg_eq_add]
    set x := chartAt ℂ p s - chartAt ℂ p p
    set a := κ * ((max (radius p - ‖x‖) 0 : ℝ) : ℂ)
    have hlt : ‖a‖ < ‖x‖ := by
      refine lt_of_le_of_lt ?_ (hκ.trans_le (hs h))
      rw [norm_mul, Complex.norm_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left
        (max_le (by linarith [norm_nonneg x]) (radius_pos p).le) (norm_nonneg κ)
    have h1 : x - a ≠ 0 := fun e => by rw [sub_eq_zero.1 e] at hlt; exact lt_irrefl _ hlt
    have h2 : x + a ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_left e, norm_neg] at hlt
      exact lt_irrefl _ hlt
    refine ⟨h1, h2, ?_⟩
    rw [div_re, ← add_div]
    refine div_pos ?_ (normSq_pos.2 h2)
    have hsq : normSq a < normSq x := by
      rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
      gcongr
    simp only [normSq_apply] at hsq
    simp only [sub_re, sub_im, add_re, add_im]
    nlinarith
  · simp [pencilRatio, pencilForm_of_notMem _ h]

/-- The ratio is continuous away from its pole. -/
theorem continuousAt_pencilRatio [T2Space S] {p : S} {κ : ℂ} {s : S}
    (h : pencilForm p (-κ) s ≠ 0) : ContinuousAt (pencilRatio p κ) s := by
  by_cases hs : s ∈ (chartAt ℂ p).source
  · have hc : ∀ μ : ℂ, ContinuousAt (pencilForm p μ) s := fun μ => by
      have := (continuousOn_pointPair p).continuousAt ((chartAt ℂ p).open_source.mem_nhds hs)
      exact (continuousAt_fst.comp this).sub (continuousAt_const.mul (continuousAt_snd.comp this))
    exact (hc κ).div (hc (-κ)) h
  · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    have hcore : s ∉ core p := fun hc => hs (core_subset p hc)
    filter_upwards [(isClosed_core p).isOpen_compl.mem_nhds hcore] with y hy
    by_cases hys : y ∈ (chartAt ℂ p).source
    · have hr := radius_lt_of_notMem_core p hys hy
      rw [pencilRatio, pencilForm_of_mem κ hys, pencilForm_of_mem (-κ) hys,
        max_eq_right (by linarith)]
      have : chartAt ℂ p y - chartAt ℂ p p ≠ 0 :=
        norm_pos_iff.1 ((radius_pos p).trans hr)
      simp [this]
    · simp [pencilRatio, pencilForm_of_notMem _ hys]

/-- A closed set that misses `p` stays some distance away in the chart at `p`. -/
theorem exists_pos_le_dist_of_isClosed {p : S} {K : Set S} (hK : IsClosed K) (hp : p ∉ K) :
    ∃ ρ > 0, ∀ s ∈ K, s ∈ (chartAt ℂ p).source → ρ ≤ ‖chartAt ℂ p s - chartAt ℂ p p‖ := by
  have hmem : (chartAt ℂ p).symm ⁻¹' Kᶜ ∈ 𝓝 (chartAt ℂ p p) := by
    refine ((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds ?_
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact hK.isOpen_compl.mem_nhds hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ρ, hρ, fun s hs hsrc => ?_⟩
  by_contra hlt
  have := hball (show chartAt ℂ p s ∈ ball (chartAt ℂ p p) ρ by
    rw [mem_ball, dist_eq_norm]
    exact not_le.1 hlt)
  rw [mem_preimage, (chartAt ℂ p).left_inv hsrc] at this
  exact this hs

/-- Off the integers the ceiling is locally constant. -/
theorem eventually_ceil_eq {φ θ : ℝ} (h : ∀ j : ℤ, φ ≠ θ + j * (2 * π)) :
    ∀ᶠ ψ in 𝓝 φ, ⌈(ψ - θ) / (2 * π)⌉ = ⌈(φ - θ) / (2 * π)⌉ := by
  set x := (φ - θ) / (2 * π) with hx
  have hne : x ≠ (⌈x⌉ : ℝ) := fun e => h ⌈x⌉ (by
    rw [← e, hx]
    field_simp
    ring)
  have hmem : x ∈ Ioo ((⌈x⌉ : ℝ) - 1) ⌈x⌉ :=
    ⟨by linarith [Int.ceil_lt_add_one x], lt_of_le_of_ne (Int.le_ceil x) hne⟩
  have hc : ContinuousAt (fun ψ : ℝ => (ψ - θ) / (2 * π)) φ := by fun_prop
  filter_upwards [hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem)] with ψ hψ
  exact Int.ceil_eq_iff.2 ⟨hψ.1, hψ.2.le⟩

/-- Between two numbers that are no integer translates, ceilings differ as floors do. -/
theorem ceil_sub_ceil_eq_crossCount {θ s t : ℝ} (hs : ∀ j : ℤ, s ≠ θ + j * (2 * π))
    (ht : ∀ j : ℤ, t ≠ θ + j * (2 * π)) :
    ⌈(t - θ) / (2 * π)⌉ - ⌈(s - θ) / (2 * π)⌉ = crossCount θ s t := by
  have key : ∀ φ : ℝ, (∀ j : ℤ, φ ≠ θ + j * (2 * π)) →
      ⌈(φ - θ) / (2 * π)⌉ = ⌊(φ - θ) / (2 * π)⌋ + 1 := fun φ hφ => by
    refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩
    · push_cast
      rw [add_sub_cancel_right]
      refine lt_of_le_of_ne (Int.floor_le _) fun e => hφ ⌊(φ - θ) / (2 * π)⌋ ?_
      rw [e]
      field_simp
      ring
    · push_cast
      exact (Int.lt_floor_add_one _).le
  rw [key t ht, key s hs, crossCount]
  ring

variable [RiemannSurface S]

/-- Near the angle `θ` the coordinate of the curve about its point there lies in the disc and its
component along the velocity has the sign of the difference of the angles. -/
theorem eventually_curve_coord {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ)) (θ : ℝ)
    (hv : velocity c (Circle.exp θ) ≠ 0) :
    ∀ᶠ τ in 𝓝 (0 : ℝ),
      c (Circle.exp (θ + τ)) ∈ (chartAt ℂ (c (Circle.exp θ))).source ∧
      ‖chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp (θ + τ))) -
        chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp θ))‖ < radius (c (Circle.exp θ)) ∧
      (τ ≠ 0 → 0 < τ * ((chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp (θ + τ))) -
        chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp θ))) / velocity c (Circle.exp θ)).re) := by
  set p := c (Circle.exp θ) with hp
  set v := velocity c (Circle.exp θ)
  set x : ℝ → ℂ := fun τ => chartAt ℂ p (c (Circle.exp (θ + τ))) - chartAt ℂ p p with hx
  have hcont : ContinuousAt (fun τ : ℝ => c (Circle.exp (θ + τ))) 0 :=
    (hc.continuous.comp (continuous_const.add continuous_id)).continuousAt
  have hsrc : ∀ᶠ τ in 𝓝 (0 : ℝ), c (Circle.exp (θ + τ)) ∈ (chartAt ℂ p).source :=
    hcont.preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (by simp [hp]))
  have hd : HasDerivAt x v 0 := by
    refine HasDerivAt.comp_const_add
      (f := fun φ : ℝ => chartAt ℂ p (c (Circle.exp φ)) - chartAt ℂ p p) θ 0 ?_
    rw [add_zero]
    exact (CurveFamily.hasDerivAt_velocity hc θ).sub_const _
  have hx0 : x 0 = 0 := by simp [hx, hp]
  have hball : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖x τ‖ < radius p :=
    hd.continuousAt.norm.eventually (eventually_lt_nhds (by simpa [hx0] using radius_pos p))
  have hz : HasDerivAt (fun τ => (x τ / v).re) 1 0 := by
    have h := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd.div_const v)
    simpa [div_self hv, Function.comp_def] using h
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.1 hz).def one_half_pos
  filter_upwards [hsrc, hball, hlo] with τ h1 h2 h3
  refine ⟨h1, h2, fun hτ => ?_⟩
  simp only [zero_add, hx0, zero_div, Complex.zero_re, sub_zero, smul_eq_mul, mul_one,
    Real.norm_eq_abs] at h3
  rcases lt_or_gt_of_ne hτ with h | h
  · rw [abs_of_neg h] at h3
    exact mul_pos_of_neg_of_neg h (by linarith [(abs_le.1 h3).2])
  · rw [abs_of_pos h] at h3
    exact mul_pos h (by linarith [(abs_le.1 h3).1])

omit [RiemannSurface S] in
/-- On the short piece of the curve through `p` the ratio is real only at `p`. -/
theorem sideRatio_im {p : S} {v : ℂ} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) {s : S}
    (hs : s ∈ (chartAt ℂ p).source) (hr : ‖chartAt ℂ p s - chartAt ℂ p p‖ < radius p)
    {τ : ℝ} (hτ : 0 < τ * ((chartAt ℂ p s - chartAt ℂ p p) / v).re) :
    pencilForm p (ε * (I * v)) s ≠ 0 ∧ pencilForm p (-(ε * (I * v))) s ≠ 0 ∧
      τ * (pencilRatio p (ε * (I * v)) s).im < 0 := by
  rw [pencilRatio, pencilForm_of_mem _ hs, pencilForm_of_mem _ hs,
    max_eq_left (by linarith : (0 : ℝ) ≤ radius p - ‖chartAt ℂ p s - chartAt ℂ p p‖)]
  set x := chartAt ℂ p s - chartAt ℂ p p
  set z := x / v with hz
  set a := ε * (radius p - ‖x‖) with ha
  have ha0 : 0 < a := mul_pos hε (by linarith)
  have hxz : x = v * z := by rw [hz, mul_div_cancel₀ _ hv]
  have e1 : x - ε * (I * v) * ((radius p - ‖x‖ : ℝ) : ℂ) = v * (z - a * I) := by
    rw [mul_sub, ← hxz, ha, Complex.ofReal_mul]
    ring
  have e2 : x - -(ε * (I * v)) * ((radius p - ‖x‖ : ℝ) : ℂ) = v * (z + a * I) := by
    rw [mul_add, ← hxz, ha, Complex.ofReal_mul]
    ring
  have hre : z.re ≠ 0 := fun e => by simp [e] at hτ
  have h1 : z - a * I ≠ 0 := fun e => hre (by simpa using congrArg Complex.re e)
  have h2 : z + a * I ≠ 0 := fun e => hre (by simpa using congrArg Complex.re e)
  rw [e1, e2, mul_div_mul_left _ _ hv]
  refine ⟨mul_ne_zero hv h1, mul_ne_zero hv h2, ?_⟩
  have him : ((z - a * I) / (z + a * I)).im = -(2 * a * z.re) / normSq (z + a * I) := by
    rw [div_im]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [him, mul_div_assoc', div_neg_iff]
  exact Or.inr ⟨by nlinarith, normSq_pos.2 h2⟩

omit [RiemannSurface S] in
/-- At the point itself the ratio is `-1`. -/
theorem sideRatio_self (p : S) {κ : ℂ} (hκ : κ ≠ 0) :
    pencilForm p κ p ≠ 0 ∧ pencilForm p (-κ) p ≠ 0 ∧ pencilRatio p κ p = -1 := by
  have hr := radius_pos p
  have h : ((radius p : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [pencilRatio, pencilForm_of_mem κ (mem_chart_source ℂ p),
    pencilForm_of_mem (-κ) (mem_chart_source ℂ p), sub_self, norm_zero, sub_zero,
    max_eq_left hr.le]
  refine ⟨by simp [hκ, h], by simp [hκ, h], ?_⟩
  field_simp
  ring

/-- For small positive `ε` and `κ = ε i v`: the two points of `±κ` are off the closed set `K` and
off the curve, the ratio has positive real part on `K`, and along the curve it has the argument
`arg R + 2 π (⌈(φ - θ) / 2 π⌉ - 1)`. -/
theorem eventually_sideRatio {c : Circle → S} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ)) (θ : ℝ)
    (hv : velocity c (Circle.exp θ) ≠ 0) {K : Set S} (hK : IsClosed K)
    (hpK : c (Circle.exp θ) ∉ K) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ κ : ℂ, κ = ε * (I * velocity c (Circle.exp θ)) →
      (∀ s ∈ K ∪ range c, pencilForm (c (Circle.exp θ)) κ s ≠ 0 ∧
        pencilForm (c (Circle.exp θ)) (-κ) s ≠ 0) ∧
      (∀ s ∈ K, 0 < (pencilRatio (c (Circle.exp θ)) κ s).re) ∧
      Continuous (fun φ : ℝ => (pencilRatio (c (Circle.exp θ)) κ (c (Circle.exp φ))).arg +
        2 * π * ((⌈(φ - θ) / (2 * π)⌉ - 1 : ℤ) : ℝ)) := by
  set p := c (Circle.exp θ) with hp
  set v := velocity c (Circle.exp θ)
  obtain ⟨δ₀, hδ₀, hloc⟩ := Metric.eventually_nhds_iff.1 (eventually_curve_coord hc θ hv)
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδπ : δ < π := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hcc : Continuous fun φ : ℝ => c (Circle.exp φ) := hc.continuous
  set K' := K ∪ (fun φ : ℝ => c (Circle.exp φ)) '' Icc (θ + δ) (θ + 2 * π - δ) with hK'
  have hK'c : IsClosed K' := hK.union ((isCompact_Icc.image hcc).isClosed)
  have hpK' : p ∉ K' := by
    rintro (h | ⟨φ, hφ, he⟩)
    · exact hpK h
    · obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hinj he)
      have h1 : (0 : ℝ) < j := by
        by_contra hh
        nlinarith [hφ.1, not_lt.1 hh, Real.pi_pos]
      have h2 : (j : ℝ) < 1 := by
        by_contra hh
        nlinarith [hφ.2, not_lt.1 hh, Real.pi_pos]
      norm_cast at h1 h2
      omega
  obtain ⟨ρ, hρ, hfar⟩ := exists_pos_le_dist_of_isClosed hK'c hpK'
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖(ε : ℂ) * (I * v)‖ * radius p < ρ := by
    have hcont : Continuous fun ε : ℝ => ‖(ε : ℂ) * (I * v)‖ * radius p := by fun_prop
    exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds |>.eventually
      (eventually_lt_nhds hρ)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hε0 κ hκdef
  subst hκdef
  set κ : ℂ := ε * (I * v) with hκ
  have hε0 : 0 < ε := hε0
  have hκ0 : κ ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hε0.ne') (mul_ne_zero I_ne_zero hv)
  have far : ∀ s ∈ K', pencilForm p κ s ≠ 0 ∧ pencilForm p (-κ) s ≠ 0 ∧
      0 < (pencilRatio p κ s).re := fun s hs => re_pencilRatio_pos hε (hfar s hs)
  have periodic : ∀ (φ : ℝ) (j : ℤ), Circle.exp φ = Circle.exp (φ - j * (2 * π)) :=
    fun φ j => Circle.exp_eq_exp.2 ⟨j, by ring⟩
  have near : ∀ (φ : ℝ) (j : ℤ), |φ - θ - j * (2 * π)| < δ →
      pencilForm p κ (c (Circle.exp φ)) ≠ 0 ∧ pencilForm p (-κ) (c (Circle.exp φ)) ≠ 0 ∧
      (φ - θ - j * (2 * π) = 0 → pencilRatio p κ (c (Circle.exp φ)) = -1) ∧
      (φ - θ - j * (2 * π) ≠ 0 →
        (φ - θ - j * (2 * π)) * (pencilRatio p κ (c (Circle.exp φ))).im < 0) := fun φ j h => by
    set τ := φ - θ - j * (2 * π) with hτ
    rw [periodic φ j, show φ - j * (2 * π) = θ + τ by rw [hτ]; ring]
    by_cases h0 : τ = 0
    · obtain ⟨h1, h2, h3⟩ := sideRatio_self p hκ0
      rw [h0, add_zero]
      exact ⟨h1, h2, fun _ => h3, fun hh => absurd rfl hh⟩
    · obtain ⟨hs, hr, hsign⟩ :=
        hloc (show dist τ 0 < δ₀ by
          rw [Real.dist_eq, sub_zero]; exact h.trans_le (min_le_left _ _))
      obtain ⟨h1, h2, h3⟩ := sideRatio_im hv hε0 hs hr (hsign h0)
      exact ⟨h1, h2, fun hh => absurd hh h0, fun _ => h3⟩
  have cases : ∀ φ : ℝ, (∃ j : ℤ, |φ - θ - j * (2 * π)| < δ) ∨
      ((∀ j : ℤ, φ ≠ θ + j * (2 * π)) ∧ c (Circle.exp φ) ∈ K') := fun φ => by
    by_cases hj : ∃ j : ℤ, |φ - θ - j * (2 * π)| < δ
    · exact Or.inl hj
    · refine Or.inr ⟨fun j e => hj ⟨j, by rw [e]; simpa using hδ⟩, ?_⟩
      simp only [not_exists, not_lt] at hj
      set j := ⌊(φ - θ) / (2 * π)⌋ with hjdef
      have hlo : (j : ℝ) * (2 * π) ≤ φ - θ := by
        rw [← le_div_iff₀ (by positivity)]
        exact Int.floor_le _
      have hhi : φ - θ < ((j : ℝ) + 1) * (2 * π) := by
        rw [← div_lt_iff₀ (by positivity)]
        exact Int.lt_floor_add_one _
      have h1 := hj j
      have h2 := hj (j + 1)
      rw [abs_of_nonneg (by linarith)] at h1
      rw [abs_of_neg (by push_cast; linarith)] at h2
      push_cast at h2
      exact Or.inr ⟨φ - j * (2 * π), ⟨by linarith, by linarith⟩,
        congrArg c (periodic φ j).symm⟩
  have forms : ∀ φ : ℝ, pencilForm p κ (c (Circle.exp φ)) ≠ 0 ∧
      pencilForm p (-κ) (c (Circle.exp φ)) ≠ 0 := fun φ => by
    rcases cases φ with ⟨j, hj⟩ | ⟨-, h⟩
    · exact ⟨(near φ j hj).1, (near φ j hj).2.1⟩
    · exact ⟨(far _ h).1, (far _ h).2.1⟩
  refine ⟨fun s hs => ?_, fun s hs => (far s (Or.inl hs)).2.2, ?_⟩
  · rcases hs with hs | ⟨σ, rfl⟩
    · exact ⟨(far s (Or.inl hs)).1, (far s (Or.inl hs)).2.1⟩
    · obtain ⟨φ, rfl⟩ := Circle.exp_surjective σ
      exact forms φ
  rw [continuous_iff_continuousAt]
  intro φ
  set R : ℝ → ℂ := fun ψ => pencilRatio p κ (c (Circle.exp ψ)) with hR
  have hRc : ContinuousAt R φ :=
    ContinuousAt.comp (g := pencilRatio p κ) (continuousAt_pencilRatio (forms φ).2) hcc.continuousAt
  have regular : (∀ j : ℤ, φ ≠ θ + j * (2 * π)) → R φ ∈ slitPlane →
      ContinuousAt (fun ψ : ℝ => (R ψ).arg + 2 * π * ((⌈(ψ - θ) / (2 * π)⌉ - 1 : ℤ) : ℝ)) φ := by
    intro hne hsl
    refine (((continuousAt_arg hsl).comp hRc).add (continuousAt_const
      (y := 2 * π * ((⌈(φ - θ) / (2 * π)⌉ - 1 : ℤ) : ℝ)))).congr ?_
    filter_upwards [eventually_ceil_eq hne] with ψ hψ
    simp [hψ]
  rcases cases φ with ⟨j, hj⟩ | ⟨hne, h⟩
  · by_cases hτ : φ - θ - j * (2 * π) = 0
    · have hR1 : R φ = -1 := (near φ j hj).2.2.1 hτ
      have hneg : ContinuousAt (fun ψ => (-R ψ).arg + π + 2 * π * ((j : ℝ) - 1)) φ := by
        have : -R φ ∈ slitPlane := by simp [hR1]
        exact ((ContinuousAt.comp (g := Complex.arg) (f := fun ψ => -R ψ) (continuousAt_arg this)
          hRc.neg).add continuousAt_const).add continuousAt_const
      refine hneg.congr ?_
      have hcont : ContinuousAt (fun ψ : ℝ => |ψ - θ - j * (2 * π)|) φ := by fun_prop
      filter_upwards [hcont.eventually (eventually_lt_nhds hj)] with ψ hψ
      have hb := abs_lt.1 hψ
      have hjr : ∀ r : ℝ, (ψ - θ) / (2 * π) ≤ r ↔ ψ - θ ≤ r * (2 * π) := fun r =>
        div_le_iff₀ (by positivity)
      have hjl : ∀ r : ℝ, r < (ψ - θ) / (2 * π) ↔ r * (2 * π) < ψ - θ := fun r =>
        lt_div_iff₀ (by positivity)
      obtain ⟨-, -, h0, hsign⟩ := near ψ j hψ
      rcases lt_trichotomy (ψ - θ - j * (2 * π)) 0 with hl | he | hg
      · have hceil : ⌈(ψ - θ) / (2 * π)⌉ = j := Int.ceil_eq_iff.2
          ⟨(hjl _).2 (by linarith), (hjr _).2 (by linarith)⟩
        have him : 0 < (R ψ).im :=
          (mul_neg_iff.1 (hsign hl.ne)).elim (fun h => absurd h.1 (not_lt.2 hl.le)) fun h => h.2
        rw [hceil, arg_neg_eq_arg_sub_pi_of_im_pos him]
        push_cast
        ring
      · have hceil : ⌈(ψ - θ) / (2 * π)⌉ = j := Int.ceil_eq_iff.2
          ⟨(hjl _).2 (by linarith [Real.pi_pos]), (hjr _).2 (by linarith)⟩
        have h1 : R ψ = -1 := h0 he
        simp only [hR] at h1
        rw [hceil, h1, hR]
        simp only [h1, neg_neg, arg_one, arg_neg_one]
        push_cast
        ring
      · have hceil : ⌈(ψ - θ) / (2 * π)⌉ = j + 1 := Int.ceil_eq_iff.2
          ⟨(hjl _).2 (by push_cast; linarith), (hjr _).2 (by push_cast; linarith)⟩
        have him : (R ψ).im < 0 := by
          have := hsign hg.ne'
          exact (mul_neg_iff.1 this).elim (fun h => h.2) fun h => absurd h.1 (not_lt.2 hg.le)
        rw [hceil, arg_neg_eq_arg_add_pi_of_im_neg him]
        push_cast
        ring
    · refine regular (fun i e => ?_) (mem_slitPlane_iff.2 (Or.inr fun him => ?_))
      · have h1 : |((i - j : ℤ) : ℝ) * (2 * π)| < δ := by
          rw [e] at hj
          convert hj using 2
          push_cast
          ring
        rcases eq_or_ne (i - j) 0 with h0 | h0
        · obtain rfl : i = j := by omega
          exact hτ (by rw [e]; ring)
        · have h2 : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast Int.one_le_abs h0
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at h1
          nlinarith [Real.pi_pos]
      · have := (near φ j hj).2.2.2 hτ
        simp only [hR] at him
        rw [him, mul_zero] at this
        exact lt_irrefl _ this
  · exact regular hne (mem_slitPlane_iff.2 (Or.inl (far _ h).2.2))

end FloerAnalysis

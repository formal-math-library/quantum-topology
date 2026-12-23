/-
The turning of a simple closed curve of the plane, told by the side of its exterior.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Canon.Lemmas.Teichmuller.Umlaufsatz

/-!
# The turning of a simple curve, with its sign

A regular simple closed curve of the plane has a tangent which turns once, forwards if the
exterior lies to the right of the curve.  At a lowest point the secants give one turn with the
sign of the velocity there, and just inside of such a point the curve goes around once, whereas
it goes around no point that is joined to infinity in the complement.

## Main results

* `FloerAnalysis.SpinClass.winds_deriv_of_min`: one turn at a curve leaving its lowest point to
  the right.
* `FloerAnalysis.SpinClass.winds_deriv_of_right`: one turn, if a connected set reaching infinity
  lies on the right.
-/

open Set Metric Filter Function PoleDegree ComplexConjugate Teichmuller.Umlaufsatz unitInterval
open scoped Real Topology

noncomputable section

namespace FloerAnalysis

namespace SpinClass

variable {η : ℝ → ℂ}

/-- Moving the start of a loop does not change its turns. -/
theorem winds_shift {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ θ, g θ ≠ 0)
    (hp : Periodic g (2 * π)) (c : ℝ) {n : ℤ} (h : Winds (fun θ => g (θ + c)) n) : Winds g n := by
  have hc : Continuous fun θ => g (θ + c) := hg.comp (by fun_prop)
  obtain ⟨m, hm⟩ := exists_winds hg h0 hp
  have h' := winds_of_homotopy (G := fun τ θ => g (θ + τ * c))
    (hg.comp (by fun_prop)).continuousOn (fun τ _ θ => h0 _)
    (fun τ _ θ => by
      show g (θ + 2 * π + τ * c) = _
      rw [show θ + 2 * π + τ * c = θ + τ * c + 2 * π by ring, hp]) (n := m) (by simpa using hm)
  have e : m = n := Winds.unique (by simpa using h') h
  exact e ▸ hm

/-- Along a path in the closed upper half-plane, up to a constant factor, a logarithm increases as
the principal one does. -/
theorem log_increase {g Λ : I → ℂ} (hg : Continuous g) (hΛ : Continuous Λ) (h0 : ∀ b, g b ≠ 0)
    (him : ∀ b, 0 ≤ (g b).im) (u : ℂ) (he : ∀ b, Complex.exp (Λ b) = u * g b) :
    Λ 1 - Λ 0 = Complex.log (g 1) - Complex.log (g 0) := by
  have hl : Continuous fun b => Complex.log (g b) :=
    ContinuousLog.continuousOn_log_upper.comp_continuous hg fun b => ⟨him b, h0 b⟩
  have h := congrFun (Complex.eq_of_forall_exp_eq_exp hΛ
    (hl.add (continuous_const (y := Λ 0 - Complex.log (g 0)))) (fun b => by
      simp only [Pi.add_apply]
      rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (h0 b), Complex.exp_log (h0 0), he, he]
      field_simp [h0 0]) (x₀ := 0) (by simp)) 1
  rw [h]
  simp only [Pi.add_apply]
  ring

/-- The secants of a simple closed curve have a continuous logarithm on the square. -/
theorem exists_secant_log {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hreg : ∀ t, deriv c t ≠ 0)
    (hper : Periodic c 1) (hinj : InjOn c (Ico 0 1)) :
    ∃ Λ : I × I → ℂ, Continuous Λ ∧ ∀ p : I × I,
      Complex.exp (Λ p) = secant c (min (p.1 : ℝ) p.2) (max (p.1 : ℝ) p.2) := by
  set P : ℝ → I := projIcc 0 1 zero_le_one with hP
  have hPc : Continuous fun x => (P x : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have h1 : Continuous fun q : ℝ × ℝ => (min (P q.1 : ℝ) (P q.2), max (P q.1 : ℝ) (P q.2)) :=
    ((hPc.comp continuous_fst).min (hPc.comp continuous_snd)).prodMk
      ((hPc.comp continuous_fst).max (hPc.comp continuous_snd))
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuous_log
    (fun q : ℝ × ℝ => secant c (min (P q.1 : ℝ) (P q.2)) (max (P q.1 : ℝ) (P q.2)))
    ((continuous_secant hc).comp h1) fun q =>
      secant_ne_zero hc hreg hper hinj (le_min (P q.1).2.1 (P q.2).2.1) min_le_max
        (max_le (P q.1).2.2 (P q.2).2.2)
  refine ⟨fun p => l ((p.1 : ℝ), (p.2 : ℝ)), hl.comp (by fun_prop), fun p => ?_⟩
  rw [hle]
  simp [hP]

/-- **Hopf's theorem with its sign at a lowest point.**  A regular simple closed curve which
leaves its lowest point to the right has a tangent making one turn forwards. -/
theorem winds_deriv_of_min (hη : ContDiff ℝ 1 η) (hreg : ∀ θ, deriv η θ ≠ 0)
    (hper : Periodic η (2 * π)) (hinj : InjOn η (Ico 0 (2 * π)))
    (hmin : ∀ θ, (η 0).im ≤ (η θ).im) (ha : 0 < (deriv η 0).re) : Winds (deriv η) 1 := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set c : ℝ → ℂ := fun t => η (2 * π * t) with hcdef
  have hc : ContDiff ℝ 1 c := hη.comp (by fun_prop)
  have hcper : Periodic c 1 := fun t => by
    simp only [hcdef]
    rw [mul_add, mul_one, hper]
  have hcd : ∀ t, deriv c t = (2 * π) • deriv η (2 * π * t) := fun t =>
    ((hη.differentiable one_ne_zero).differentiableAt.hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * π))).deriv
  have hcreg : ∀ t, deriv c t ≠ 0 := fun t => by
    rw [hcd]
    exact smul_ne_zero h2π.ne' (hreg _)
  have hcinj : InjOn c (Ico 0 1) := fun s hs t ht e => by
    have := hinj (x₁ := 2 * π * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      (x₂ := 2 * π * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ e
    exact mul_left_cancel₀ h2π.ne' this
  have hcmin : ∀ t, (c 0).im ≤ (c t).im := fun t => by simpa [hcdef] using hmin (2 * π * t)
  -- the velocity at the lowest point is a positive real number
  set a := deriv c 0 with hadef
  obtain ⟨r, hr, har⟩ : ∃ r : ℝ, 0 < r ∧ a = r := by
    refine ⟨a.re, ?_, Complex.ext (by simp) (by simpa using deriv_im_eq_zero_of_min hc hcmin)⟩
    rw [hadef, hcd]
    simpa using mul_pos h2π ha
  have hlog : Complex.log (-a) - Complex.log a = π * Complex.I := by
    rw [har, ← Complex.ofReal_neg]
    refine Complex.ext ?_ ?_
    · simp [Complex.log_re]
    · rw [Complex.sub_im, Complex.log_im, Complex.log_im,
        Complex.arg_ofReal_of_neg (neg_neg_iff_pos.2 hr), Complex.arg_ofReal_of_nonneg hr.le]
      simp
  obtain ⟨Λ, hΛ, hexp⟩ := exists_secant_log hc hcreg hcper hcinj
  have hne0 : ∀ b : I, secant c 0 b ≠ 0 := fun b =>
    secant_ne_zero hc hcreg hcper hcinj le_rfl b.2.1 b.2.2
  have hne1 : ∀ b : I, secant c b 1 ≠ 0 := fun b =>
    secant_ne_zero hc hcreg hcper hcinj b.2.1 b.2.2 le_rfl
  have h01 : secant c 0 1 = -a := by simpa using secant_add_one hcper 0
  have h00 : secant c 0 0 = a := secant_self c 0
  have h11 : secant c 1 1 = a := by
    rw [secant_self]
    simpa using deriv_periodic hcper 0
  have hfirst : Λ (0, 1) - Λ (0, 0) = π * Complex.I := by
    rw [log_increase (g := fun b : I => secant c 0 b) (Λ := fun b : I => Λ (0, b))
      ((continuous_secant hc).comp (by fun_prop : Continuous fun b : I => ((0 : ℝ), (b : ℝ))))
      (hΛ.comp (by fun_prop)) hne0 (fun b => secant_im_nonneg hc hcper hcmin b.2.1 b.2.2) 1
      fun b => by
        rw [hexp, one_mul, Icc.coe_zero, min_eq_left b.2.1, max_eq_right b.2.1]]
    simp only [Icc.coe_zero, Icc.coe_one, h00, h01]
    exact hlog
  have hsecond : Λ (1, 1) - Λ (0, 1) = π * Complex.I := by
    rw [log_increase (g := fun b : I => -secant c b 1) (Λ := fun b : I => Λ (b, 1))
      ((continuous_secant hc).comp (by fun_prop : Continuous fun b : I => ((b : ℝ), (1 : ℝ)))).neg
      (hΛ.comp (by fun_prop)) (fun b => neg_ne_zero.2 (hne1 b))
      (fun b => by
        rw [Complex.neg_im]
        exact neg_nonneg.2 (secant_im_nonpos hc hcper hcmin b.2.1 b.2.2)) (-1)
      fun b => by
        rw [hexp, neg_mul_neg, one_mul, Icc.coe_one, min_eq_left b.2.2, max_eq_right b.2.2]]
    simp only [Icc.coe_zero, Icc.coe_one, h01, h11, neg_neg]
    linear_combination hlog
  -- compare with a logarithm of the velocity
  obtain ⟨n, L, hL, hLe, hLn⟩ := exists_winds (hη.continuous_deriv le_rfl) hreg fun θ => by
    have h2 := deriv_comp_add_const η (2 * π) θ
    rw [show (fun x => η (x + 2 * π)) = η from funext hper] at h2
    exact h2.symm
  refine ⟨L, hL, hLe, ?_⟩
  have hdiag := Complex.eq_of_forall_exp_eq_exp (f := fun b : I => Λ (b, b))
    (g := fun b : I => L (2 * π * b) + (Λ (0, 0) - L 0)) (hΛ.comp (by fun_prop))
    ((hL.comp (by fun_prop)).add continuous_const) (fun b => by
      rw [Complex.exp_add, Complex.exp_sub, hexp, hexp, hLe, hLe]
      simp only [min_self, max_self, secant_self, Icc.coe_zero, hcd, mul_zero, Complex.real_smul]
      field_simp [hreg 0]) (x₀ := 0) (by simp)
  have hend : L (2 * π) - L 0 = 2 * π * Complex.I := by
    have := congrFun hdiag 1
    simp only [Icc.coe_one, mul_one] at this
    linear_combination (-1 : ℂ) * this + hfirst + hsecond
  rw [hend]
  simp

/-- The turns of a loop around the points off it: a locally constant number, zero far away. -/
theorem exists_turns (hη : Continuous η) (hper : Periodic η (2 * π)) :
    ∃ N : ℂ → ℤ, (∀ p, p ∉ range η → Winds (fun θ => η θ - p) (N p)) ∧
      (∀ p, p ∉ range η → ∀ᶠ q in 𝓝 p, N q = N p) ∧ ∃ R, ∀ p, R < ‖p‖ → N p = 0 := by
  classical
  have hex : ∀ p, p ∉ range η → ∃ n, Winds (fun θ => η θ - p) n := fun p hp =>
    exists_winds (hη.sub continuous_const) (fun θ => sub_ne_zero.2 fun e => hp ⟨θ, e⟩)
      fun θ => by simp [hper θ]
  have hcl : IsClosed (range η) := by
    have h : range η = η '' Icc 0 (2 * π) :=
      (range_subset_iff.2 fun θ => by
        obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ (by positivity) θ
        exact ⟨y, Ico_subset_Icc_self hy, e.symm⟩).antisymm (image_subset_range _ _)
    rw [h]
    exact (isCompact_Icc.image hη).isClosed
  set N : ℂ → ℤ := fun p => if hp : p ∉ range η then (hex p hp).choose else 0 with hN
  have hNs : ∀ p, p ∉ range η → Winds (fun θ => η θ - p) (N p) := fun p hp => by
    simp only [hN, dif_pos hp]
    exact (hex p hp).choose_spec
  refine ⟨N, hNs, fun p hp => ?_, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl p hp
    filter_upwards [ball_mem_nhds p hδ] with q hq
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, η θ - (p + τ • (q - p)) ≠ 0 := fun τ hτ θ e =>
      hball ((convex_ball p δ).add_smul_sub_mem (mem_ball_self hδ) hq hτ)
        ⟨θ, sub_eq_zero.1 e⟩
    have h := winds_of_homotopy (G := fun τ θ => η θ - (p + τ • (q - p)))
      (Continuous.continuousOn (by fun_prop)) hseg (fun τ _ θ => by simp [hper θ])
      (n := N p) (by simpa using hNs p hp)
    exact ((hNs q (hball hq)).unique (by simpa using h))
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      hη.continuousOn
    have hall : ∀ θ, ‖η θ‖ ≤ C := fun θ => by
      obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ (by positivity) θ
      exact e ▸ hC y (Ico_subset_Icc_self hy)
    refine ⟨C, fun p hp => ?_⟩
    have hp' : p ∉ range η := fun ⟨θ, e⟩ => absurd (e ▸ hall θ) (not_le.2 hp)
    have h := winds_of_homotopy (G := fun τ θ => τ • η θ - p) (n := 0)
      (Continuous.continuousOn (by fun_prop))
      (fun τ hτ θ e => by
        have h1 : ‖τ • η θ‖ ≤ 1 * C := by
          rw [norm_smul, Real.norm_of_nonneg hτ.1]
          exact mul_le_mul hτ.2 (hall θ) (norm_nonneg _) zero_le_one
        rw [sub_eq_zero.1 e] at h1
        linarith)
      (fun τ _ θ => by simp [hper θ])
      ⟨fun _ => Complex.log (-p), continuous_const, fun θ => by
        have : -p ≠ 0 := neg_ne_zero.2 fun e => by
          rw [e, norm_zero] at hp
          linarith [(norm_nonneg (η 0)).trans (hall 0)]
        simp [Complex.exp_log this], by simp⟩
    exact (hNs p hp').unique (by simpa using h)

/-- A loop which stays off the upward ray from `p` on one arc and off the downward ray on the
rest, and changes sides in between, goes around `p`. -/
theorem turns_ne_zero_of_arcs (hη : Continuous η) (hper : Periodic η (2 * π)) {p : ℂ} {h : ℝ}
    (hnear : ∀ θ ∈ Icc (-h) h, (η θ - p).re ≠ 0 ∨ (η θ - p).im < 0)
    (hfar : ∀ θ ∈ Icc h (2 * π - h), (η θ - p).re ≠ 0 ∨ 0 < (η θ - p).im)
    (hA : (η h - p).re < 0) (hB : 0 < (η (-h) - p).re) (hh : -h ≤ h) (hhπ : h ≤ 2 * π - h)
    {n : ℤ} (hn : Winds (fun θ => η θ - p) n) : n ≠ 0 := by
  obtain ⟨L, hL, hLe, hLn⟩ := hn
  have hperL : ∀ θ, L (θ + 2 * π) = L θ + n * (2 * π * Complex.I) := fun θ => by
    refine congrFun (Complex.eq_of_forall_exp_eq_exp (f := fun θ => L (θ + 2 * π))
      (g := fun θ => L θ + n * (2 * π * Complex.I)) (hL.comp (by fun_prop))
      (hL.add continuous_const) (fun θ => ?_) (x₀ := 0) ?_) θ
    · rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hLe, hLe]
      simp only [hper θ]
    · rw [zero_add]
      linear_combination hLn
  have harc : ∀ {u v : ℝ} {μ : ℂ}, u ≤ v →
      (∀ θ ∈ Icc u v, μ * (η θ - p) ∈ Complex.slitPlane) →
      (L v - L u).im = Complex.arg (μ * (η v - p)) - Complex.arg (μ * (η u - p)) := by
    intro u v μ huv hslit
    have hpre : PreconnectedSpace (Icc u v) := Subtype.preconnectedSpace isPreconnected_Icc
    have hne : ∀ θ ∈ Icc u v, μ * (η θ - p) ≠ 0 := fun θ hθ =>
      Complex.slitPlane_ne_zero (hslit θ hθ)
    have h1 : μ ≠ 0 := fun e => hne u (left_mem_Icc.2 huv) (by simp [e])
    have h2 : η u - p ≠ 0 := fun e => hne u (left_mem_Icc.2 huv) (by simp [e])
    have he := Complex.eq_of_forall_exp_eq_exp (f := fun θ : Icc u v => L θ)
      (g := fun θ : Icc u v => Complex.log (μ * (η θ - p)) +
        (L u - Complex.log (μ * (η u - p)))) (hL.comp continuous_subtype_val)
      (((continuous_const.mul ((hη.comp continuous_subtype_val).sub
        continuous_const)).clog fun θ => hslit θ θ.2).add continuous_const)
      (fun θ => by
        rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (hne θ θ.2),
          Complex.exp_log (hne u (left_mem_Icc.2 huv)), hLe, hLe]
        field_simp) (x₀ := ⟨u, left_mem_Icc.2 huv⟩) (by simp)
    rw [Complex.sub_im, show L v = _ from congrFun he ⟨v, right_mem_Icc.2 huv⟩]
    simp [Complex.log_im]
    ring
  have h1 := harc (μ := Complex.I) hh fun θ hθ => by
    rw [Complex.mem_slitPlane_iff]
    rcases hnear θ hθ with e | e
    · exact Or.inr (by simpa using e)
    · exact Or.inl (by simpa using e)
  have h2 := harc (μ := -Complex.I) hhπ fun θ hθ => by
    rw [Complex.mem_slitPlane_iff]
    rcases hfar θ hθ with e | e
    · exact Or.inr (by simpa [sub_eq_zero, eq_comm] using e)
    · exact Or.inl (by simpa using e)
  rw [show η (2 * π - h) = η (-h) by rw [← hper (-h)]; ring_nf] at h2
  have ha : Complex.arg (Complex.I * (η h - p)) = Complex.arg (-Complex.I * (η h - p)) - π := by
    have := Complex.arg_neg_eq_arg_sub_pi_of_im_pos
      (x := -Complex.I * (η h - p)) (by simpa using hA)
    rwa [← neg_mul, neg_neg] at this
  have hb : Complex.arg (-Complex.I * (η (-h) - p)) =
      Complex.arg (Complex.I * (η (-h) - p)) - π := by
    have := Complex.arg_neg_eq_arg_sub_pi_of_im_pos
      (x := Complex.I * (η (-h) - p)) (by simpa using hB)
    rwa [← neg_mul] at this
  rintro rfl
  have hz := hperL (-h)
  rw [show -h + 2 * π = 2 * π - h by ring, Int.cast_zero, zero_mul, add_zero] at hz
  rw [hz, Complex.sub_im] at h2
  rw [Complex.sub_im] at h1
  linarith [Real.pi_pos]

/-- Just above a lowest point which the curve leaves to the left it goes around once. -/
theorem turns_ne_zero_of_min (hη : ContDiff ℝ 1 η) (hper : Periodic η (2 * π))
    (hinj : InjOn η (Ico 0 (2 * π))) (hmin : ∀ θ, (η 0).im ≤ (η θ).im)
    (ha : (deriv η 0).re < 0) {ρ : ℝ → ℂ} {k : ℂ} (hρ : HasDerivAt ρ k 0) (hρ0 : ρ 0 = η 0)
    (hk : 0 < k.im) :
    ∀ᶠ l in 𝓝[>] 0, ∀ n, Winds (fun θ => η θ - ρ l) n → n ≠ 0 := by
  set a := deriv η 0 with hadef
  have hd : HasDerivAt η a 0 := (hη.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have haim : a.im = 0 := by
    have hd' : HasDerivAt (fun t => (η t).im) a.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    exact (show IsLocalMin (fun t => (η t).im) 0 from Eventually.of_forall hmin).hasDerivAt_eq_zero
      hd'
  set ε : ℝ := k.im / (4 * (|k.re| + k.im)) with hεdef
  have hεpos : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := by
    rw [hεdef, div_le_iff₀ (by positivity)]
    linarith [abs_nonneg k.re]
  -- a short arc about the lowest point
  obtain ⟨h, hh, hhπ, hbound⟩ : ∃ h : ℝ, 0 < h ∧ h < π ∧
      ∀ θ ∈ Icc (-h) h, ‖η θ - η 0 - θ • a‖ ≤ ε * |a.re| * |θ| := by
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1
      (hd.isLittleO.def (mul_pos hεpos (abs_pos.2 ha.ne)))
    refine ⟨min (δ / 2) 1, by positivity, (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]),
      fun θ hθ => ?_⟩
    have hθ' : |θ| ≤ δ / 2 := (abs_le.2 hθ).trans (min_le_left _ _)
    simpa [Real.norm_eq_abs] using hδb (y := θ) (by simpa [Real.dist_eq] using by linarith)
  obtain ⟨m, hm, hfar⟩ : ∃ m > 0, ∀ θ ∈ Icc h (2 * π - h), m ≤ ‖η θ - η 0‖ := by
    obtain ⟨θ₀, hθ₀, hle⟩ := (isCompact_Icc (a := h) (b := 2 * π - h)).exists_isMinOn
      (nonempty_Icc.2 (by linarith)) ((hη.continuous.sub continuous_const).norm.continuousOn)
    refine ⟨‖η θ₀ - η 0‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_), fun θ hθ => hle hθ⟩
    have := hinj ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩ ⟨le_rfl, by positivity⟩ e
    linarith [hθ₀.1]
  -- a point close by on the inner side
  have hev1 : ∀ᶠ l in 𝓝[>] (0 : ℝ), ‖ρ l - η 0 - l • k‖ ≤ k.im / 4 * |l| := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    simpa [hρ0, Real.norm_eq_abs] using hρ.isLittleO.def (by positivity : 0 < k.im / 4)
  have hev2 : ∀ᶠ l in 𝓝[>] (0 : ℝ), ‖ρ l - η 0‖ < min (m / 2) (h * |a.re| / 2) := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have ht : Tendsto (fun l => ‖ρ l - η 0‖) (𝓝 0) (𝓝 0) := by
      simpa [hρ0] using (hρ.continuousAt.sub (continuousAt_const (y := η 0))).norm.tendsto
    exact ht.eventually (gt_mem_nhds (lt_min (by positivity)
      (div_pos (mul_pos hh (abs_pos.2 ha.ne)) two_pos)))
  filter_upwards [hev1, hev2, self_mem_nhdsWithin] with l hl1 hl2 (hl0 : 0 < l) n hn
  set p := ρ l
  rw [abs_of_pos hl0] at hl1
  have hpre : |(p - η 0).re| ≤ (|k.re| + k.im / 4) * l := by
    have h1 : |(p - η 0 - l • k).re| ≤ k.im / 4 * l := (Complex.abs_re_le_norm _).trans hl1
    rw [Complex.sub_re, Complex.smul_re, smul_eq_mul] at h1
    have h2 := abs_add_le ((p - η 0).re - l * k.re) (l * k.re)
    rw [sub_add_cancel, abs_mul, abs_of_pos hl0] at h2
    nlinarith
  have hpim : (k.im - k.im / 4) * l ≤ (p - η 0).im := by
    have h1 : |(p - η 0 - l • k).im| ≤ k.im / 4 * l := (Complex.abs_im_le_norm _).trans hl1
    rw [Complex.sub_im, Complex.smul_im, smul_eq_mul] at h1
    linarith [(abs_le.1 h1).1]
  have hnearq : ∀ θ ∈ Icc (-h) h, (η θ - p).re ≠ 0 ∨ (η θ - p).im < 0 := fun θ hθ => by
    refine or_iff_not_imp_left.2 fun e => ?_
    rw [not_not] at e
    have hb := hbound θ hθ
    have h1 : |(η θ - η 0 - θ • a).re| ≤ ε * |a.re| * |θ| := (Complex.abs_re_le_norm _).trans hb
    have h2 : |(η θ - η 0 - θ • a).im| ≤ ε * |a.re| * |θ| := (Complex.abs_im_le_norm _).trans hb
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      haim, mul_zero, sub_zero] at h1 h2 e hpre hpim ⊢
    have h3 : |θ| * |a.re| - ε * |a.re| * |θ| ≤ |p.re - (η 0).re| := by
      have h4 := abs_sub_abs_le_abs_sub (θ * a.re) ((η θ).re - (η 0).re)
      rw [abs_sub_comm (θ * a.re), abs_mul] at h4
      have h5 : (η θ).re - (η 0).re = p.re - (η 0).re := by linarith
      rw [h5] at h1 h4
      linarith
    have h6 : |a.re| * |θ| ≤ 2 * |p.re - (η 0).re| := by
      nlinarith [mul_nonneg (abs_nonneg a.re) (abs_nonneg θ)]
    have h7 : ε * |a.re| * |θ| ≤ 2 * ε * ((|k.re| + k.im / 4) * l) := by nlinarith
    have h8 : 2 * ε * (|k.re| + k.im / 4) ≤ k.im / 2 := by
      rw [hεdef, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg k.re]
    nlinarith [(abs_le.1 h2).2]
  have hfarq : ∀ θ ∈ Icc h (2 * π - h), (η θ - p).re ≠ 0 ∨ 0 < (η θ - p).im := fun θ hθ => by
    refine or_iff_not_imp_left.2 fun e => ?_
    rw [not_not, Complex.sub_re, sub_eq_zero] at e
    by_contra hc
    rw [Complex.sub_im, not_lt, sub_nonpos] at hc
    have hre : |(η θ - η 0).re| ≤ ‖p - η 0‖ := by
      rw [Complex.sub_re, e, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have him : |(η θ - η 0).im| ≤ ‖p - η 0‖ := by
      rw [Complex.sub_im, abs_of_nonneg (by linarith [hmin θ])]
      have h' := (le_abs_self _).trans (Complex.abs_im_le_norm (p - η 0))
      rw [Complex.sub_im] at h'
      linarith
    linarith [Complex.norm_le_abs_re_add_abs_im (η θ - η 0), hfar θ hθ,
      min_le_left (m / 2) (h * |a.re| / 2)]
  have hends : (η h - p).re < 0 ∧ 0 < (η (-h) - p).re := by
    have hp2 : |(p - η 0).re| < h * |a.re| / 2 :=
      (Complex.abs_re_le_norm _).trans_lt (hl2.trans_le (min_le_right _ _))
    have h1 := (Complex.abs_re_le_norm _).trans (hbound h ⟨by linarith, le_rfl⟩)
    have h2 := (Complex.abs_re_le_norm _).trans (hbound (-h) ⟨le_rfl, by linarith⟩)
    simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, abs_neg, abs_of_pos hh,
      abs_of_neg ha] at h1 h2 hp2 ⊢
    have := mul_le_mul_of_nonneg_right hε4 (mul_nonneg (neg_nonneg.2 ha.le) hh.le)
    constructor <;>
      linarith [(abs_le.1 h1).1, (abs_le.1 h1).2, (abs_le.1 h2).1, (abs_le.1 h2).2,
        (abs_lt.1 hp2).1, (abs_lt.1 hp2).2]
  exact turns_ne_zero_of_arcs hη.continuous hper hnearq hfarq hends.1 hends.2 (by linarith)
    (by linarith) hn

/-- **The turning of a simple closed curve.**  If a connected set which reaches infinity lies
off the curve and contains points just to the right of each of its points, the tangent makes one
turn forwards. -/
theorem winds_deriv_of_right (hη : ContDiff ℝ 1 η) (hreg : ∀ θ, deriv η θ ≠ 0)
    (hper : Periodic η (2 * π)) (hinj : InjOn η (Ico 0 (2 * π))) {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [T1Space X] (x₀ : X) {f : X → ℂ} (hf : ∀ x ≠ x₀, ContinuousAt f x)
    (hoff : ∀ x ≠ x₀, f x ∉ range η) (hinf : ∀ R, ∀ᶠ x in 𝓝 x₀, x ≠ x₀ → R < ‖f x‖)
    (hright : ∀ θ, ∃ (ρ : ℝ → ℂ) (k : ℂ), HasDerivAt ρ k 0 ∧ ρ 0 = η θ ∧
      (conj (deriv η θ) * k).im < 0 ∧ ∀ᶠ l in 𝓝[>] 0, ∃ x ≠ x₀, f x = ρ l) :
    Winds (deriv η) 1 := by
  classical
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨θ₀, -, hθ₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.2 h2π.le) (Complex.continuous_im.comp hη.continuous).continuousOn
  have hglob : ∀ θ, (η θ₀).im ≤ (η θ).im := fun θ => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ h2π θ
    exact e ▸ hθ₀ (Ico_subset_Icc_self hy)
  set ζ : ℝ → ℂ := fun θ => η (θ + θ₀) with hζ
  have hζd : ∀ θ, deriv ζ θ = deriv η (θ + θ₀) := fun θ => deriv_comp_add_const η θ₀ θ
  have hζc : ContDiff ℝ 1 ζ := hη.comp (by fun_prop)
  have hζp : Periodic ζ (2 * π) := fun θ => by
    simp only [hζ]
    rw [add_right_comm, hper]
  have hζi : InjOn ζ (Ico 0 (2 * π)) := fun s hs t ht e => by
    have hfun : ∀ u, toIcoMod h2π 0 u = u - toIcoDiv h2π 0 u • (2 * π) := fun u =>
      (self_sub_toIcoDiv_zsmul h2π 0 u).symm
    have i1 := toIcoMod_mem_Ico h2π 0 (s + θ₀)
    have i2 := toIcoMod_mem_Ico h2π 0 (t + θ₀)
    rw [zero_add] at i1 i2
    have e' := hinj i1 i2 (by rw [hfun, hfun, hper.sub_zsmul_eq, hper.sub_zsmul_eq]; exact e)
    rw [hfun, hfun, zsmul_eq_mul, zsmul_eq_mul] at e'
    by_contra hne
    have hq : ((toIcoDiv h2π 0 (s + θ₀) - toIcoDiv h2π 0 (t + θ₀) : ℤ) : ℝ) * (2 * π) = s - t := by
      push_cast
      linarith
    have hlt : |s - t| < 2 * π := abs_sub_lt_iff.2 ⟨by linarith [hs.2, ht.1],
      by linarith [hs.1, ht.2]⟩
    rw [← hq, abs_mul, abs_of_pos h2π] at hlt
    have hq0 : toIcoDiv h2π 0 (s + θ₀) - toIcoDiv h2π 0 (t + θ₀) ≠ 0 := fun h0 => by
      rw [h0] at hq
      exact hne (by simpa [sub_eq_zero] using hq.symm)
    have h1 : (1 : ℝ) ≤ |((toIcoDiv h2π 0 (s + θ₀) - toIcoDiv h2π 0 (t + θ₀) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hq0
    nlinarith
  have hζm : ∀ θ, (ζ 0).im ≤ (ζ θ).im := fun θ => by
    simpa [hζ] using hglob (θ + θ₀)
  have hderper : Periodic (deriv η) (2 * π) := fun θ => by
    have h := deriv_comp_add_const η (2 * π) θ
    rw [show (fun x => η (x + 2 * π)) = η from funext hper] at h
    exact h.symm
  rcases lt_trichotomy (deriv ζ 0).re 0 with hneg | hzero | hpos
  · exfalso
    obtain ⟨ρ, k, hρ, hρ0, hside, hsmall⟩ := hright θ₀
    have hd : HasDerivAt ζ (deriv ζ 0) 0 := (hζc.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have haim : (deriv ζ 0).im = 0 :=
      (show IsLocalMin (fun t => (ζ t).im) 0 from Eventually.of_forall hζm).hasDerivAt_eq_zero
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd)
    have hz0 : deriv ζ 0 = deriv η θ₀ := by simpa using hζd 0
    have hk : 0 < k.im := by
      rw [← hz0] at hside
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, haim, neg_zero, zero_mul,
        add_zero] at hside
      nlinarith
    obtain ⟨N, hN, hNloc, R, hR⟩ := exists_turns hζc.continuous hζp
    have hrange : range ζ = range η := (Equiv.addRight θ₀).surjective.range_comp η
    set G : X → ℤ := fun x => if x = x₀ then 0 else N (f x) with hG
    have hlc : IsLocallyConstant G := (IsLocallyConstant.iff_eventually_eq G).2 fun x => by
      by_cases hx : x = x₀
      · subst hx
        filter_upwards [hinf R] with y hy
        by_cases hyx : y = x
        · rw [hyx]
        · simp only [hG, if_neg hyx, if_pos rfl]
          exact hR _ (hy hyx)
      · have h1 := (hf x hx).eventually (hNloc (f x) (hrange ▸ hoff x hx))
        filter_upwards [h1, eventually_ne_nhds hx] with y hy hyx
        simp only [hG, if_neg hx, if_neg hyx]
        exact hy
    obtain ⟨l, hl, x, hx, hxl⟩ :=
      ((turns_ne_zero_of_min hζc hζp hζi hζm hneg hρ (by simpa [hζ] using hρ0) hk).and hsmall).exists
    have hgx := hlc.apply_eq_of_preconnectedSpace x x₀
    simp only [hG, if_neg hx, if_pos rfl] at hgx
    exact hl 0 (by rw [← hxl, ← hgx]; exact hN _ (hrange ▸ hoff x hx)) rfl
  · exfalso
    have hd : HasDerivAt ζ (deriv ζ 0) 0 := (hζc.differentiable one_ne_zero).differentiableAt.hasDerivAt
    exact hreg θ₀ (by
      rw [← zero_add θ₀, ← hζd]
      exact Complex.ext hzero
        ((show IsLocalMin (fun t => (ζ t).im) 0 from Eventually.of_forall hζm).hasDerivAt_eq_zero
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd)))
  · have h := winds_deriv_of_min hζc (fun θ => hζd θ ▸ hreg _) hζp hζi hζm hpos
    rw [show deriv ζ = fun θ => deriv η (θ + θ₀) from funext hζd] at h
    exact winds_shift (hη.continuous_deriv le_rfl) hreg hderper θ₀ h

end SpinClass

end FloerAnalysis

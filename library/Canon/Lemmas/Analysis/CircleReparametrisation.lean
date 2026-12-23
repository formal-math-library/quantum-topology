/-
A parametrisation of the circle extends to a diffeomorphism of the plane onto itself.
-/
import Canon.Lemmas.Manifold.CircleAngle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parametrisations of the circle

A smooth periodic regular curve that runs once around the unit circle is the restriction of a
smooth injective map of the plane that keeps the norm, has bijective differential and is radial
near the circle.

## Main results

* `Complex.contDiffAt_periodic_arg`: a periodic function of the argument is smooth off the origin.
* `Complex.exists_reparametrisation`: the extension.
-/

open Set Metric Function Filter
open scoped ContDiff Topology Real

namespace Complex

/-- A smooth function, periodic in a real variable, becomes smooth off the origin when the
argument is put for that variable. -/
theorem contDiffAt_periodic_arg_prod {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : ℝ × V → F} (hP : ContDiff ℝ ∞ P)
    (hp : ∀ v, Periodic (fun t => P (t, v)) (2 * π)) {q : ℂ × V} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun r : ℂ × V => P (arg r.1, r.2)) q := by
  set z := q.1
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => arg z + (log (w / z)).im) z := by
    refine contDiffAt_const.add ?_
    have ha : AnalyticAt ℂ (fun w : ℂ => log (w / z)) z := by
      refine (analyticAt_clog ?_).comp (analyticAt_id.fun_div analyticAt_const hq)
      simp [hq]
    exact imCLM.contDiff.contDiffAt.comp z (ha.contDiffAt.restrict_scalars ℝ)
  refine (hP.contDiffAt.comp q ((h1.comp q contDiffAt_fst).prodMk
      contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds (x := q)
    (show q.1 ≠ 0 from hq)] with r hr
  have h2 : (arg z + (log (r.1 / z)).im : Real.Angle) = (arg r.1 : Real.Angle) := by
    rw [log_im, arg_div_coe_angle hr hq]
    abel
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h2
  obtain ⟨k, hk⟩ := h2
  simp only [comp_apply]
  rw [eq_add_of_sub_eq hk, show 2 * π * k + arg r.1 = arg r.1 + k * (2 * π) by ring]
  exact ((hp r.2).int_mul k (arg r.1)).symm

/-- A smooth periodic function of the argument is smooth off the origin. -/
theorem contDiffAt_periodic_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : ℝ → F}
    (hP : ContDiff ℝ ∞ P) (hp : Periodic P (2 * π)) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => P (arg w)) z :=
  ContDiffAt.comp (f := fun w : ℂ => (w, (0 : ℝ))) (g := fun r : ℂ × ℝ => P (arg r.1)) z
    (contDiffAt_periodic_arg_prod (hP.comp contDiff_fst) (fun _ => hp) (q := (z, 0)) hz)
    (contDiffAt_id.prodMk contDiffAt_const)

/-- The angle of a regular curve that runs once around the circle. -/
theorem exists_angle_lift {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (h1 : ∀ t, ‖γ t‖ = 1)
    (hper : Periodic γ (2 * π)) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hd : ∀ t, deriv γ t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ (t + 2 * π) = φ t + 2 * π) ∧
      (∀ t, 0 < deriv φ t) ∧ ∀ t, γ t = exp ((σ * φ t : ℝ) * I) := by
  obtain ⟨Θ, -, hΘe, hΘi⟩ := Manifold.exists_angle_of_norm_eq_one (hγ.of_le (by simp)) h1
  have hdγ : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  set c : ℝ → ℝ := fun t => (starRingEnd ℂ (γ t) * deriv γ t).im with hc
  have hcs : ContDiff ℝ ∞ c :=
    imCLM.contDiff.comp ((conjCLE.toContinuousLinearMap.contDiff.comp hγ).mul hdγ)
  set φ₀ : ℝ → ℝ := fun t => 2 * π * Θ t with hφ₀
  have hφd : ∀ t, HasDerivAt φ₀ (c t) t := by
    intro t
    have e : φ₀ = fun t => 2 * π * Θ 0 + ∫ s in (0 : ℝ)..t, c s := funext fun s => by
      have h := hΘi 0 s
      rw [sub_eq_iff_eq_add] at h
      simp only [φ₀, h, hc, mul_add]
      field_simp
      ring
    rw [e]
    exact ((hcs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hφs : ContDiff ℝ ∞ φ₀ := contDiff_infty_iff_deriv.2
    ⟨fun t => (hφd t).differentiableAt, by
      rw [show deriv φ₀ = c from funext fun t => (hφd t).deriv]; exact hcs⟩
  have hφe : ∀ t, γ t = exp ((φ₀ t : ℂ) * I) := fun t => by
    rw [hΘe t]
    congr 1
    simp [φ₀]
  have hc0 : ∀ t, c t ≠ 0 := by
    intro t h
    apply hd t
    have h2 : HasDerivAt γ (exp ((φ₀ t : ℂ) * I) * ((c t : ℂ) * I)) t := by
      rw [show γ = fun t => exp ((φ₀ t : ℂ) * I) from funext hφe]
      exact ((hφd t).ofReal_comp.mul_const I).cexp
    rw [h2.deriv, h]
    simp
  -- the sign of the speed
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t, 0 < σ * c t := by
    rcases (hc0 0).lt_or_gt with h | h
    · refine ⟨-1, .inr rfl, fun t => ?_⟩
      by_contra hle
      simp only [neg_one_mul, not_lt, neg_nonpos] at hle
      obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcs.continuous.continuousOn
        (Set.mem_uIcc.2 (Or.inl ⟨h.le, hle⟩))
      exact hc0 s hs
    · refine ⟨1, .inl rfl, fun t => ?_⟩
      by_contra hle
      simp only [one_mul, not_lt] at hle
      obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcs.continuous.continuousOn
        (Set.mem_uIcc.2 (Or.inr ⟨hle, h.le⟩))
      exact hc0 s hs
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set φ : ℝ → ℝ := fun t => σ * φ₀ t with hφ
  have hd' : ∀ t, HasDerivAt φ (σ * c t) t := fun t => (hφd t).const_mul σ
  have hγe : ∀ t, γ t = exp ((σ * φ t : ℝ) * I) := fun t => by
    rw [hφe t, hφ, ← mul_assoc, hσσ, one_mul]
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [(hd' t).deriv]; exact hpos t
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hd' t).continuousAt
  -- one turn
  have hcper : Periodic c (2 * π) := fun t => by
    have h := deriv_comp_add_const (f := γ) (2 * π) t
    rw [show (fun x => γ (x + 2 * π)) = γ from funext hper] at h
    simp only [hc, hper t, h]
  have hconst : ∀ t, φ (t + 2 * π) - φ t = φ (0 + 2 * π) - φ 0 := fun t =>
    is_const_of_deriv_eq_zero (f := fun s => φ (s + 2 * π) - φ s)
      (fun s => (((hd' _).comp_add_const s (2 * π)).sub (hd' s)).differentiableAt)
      (fun s => by
        refine (((hd' _).comp_add_const s (2 * π)).fun_sub (hd' s)).deriv.trans ?_
        rw [hcper s, sub_self]) t 0
  obtain ⟨k, hk⟩ : ∃ k : ℤ, φ (0 + 2 * π) - φ 0 = k * (2 * π) := by
    have h := hper 0
    rw [hγe, hγe, exp_eq_exp_iff_exists_int] at h
    obtain ⟨m, hm⟩ := h
    have hm2 := congrArg im hm
    simp at hm2
    rcases hσ with rfl | rfl
    · exact ⟨m, by simp only [zero_add]; linarith⟩
    · exact ⟨-m, by simp only [zero_add, Int.cast_neg]; linarith⟩
  have hkpos : (0 : ℝ) < k := by
    have h := hmono (show (0 : ℝ) < 0 + 2 * π by positivity)
    nlinarith [Real.pi_pos]
  have hk1 : k = 1 := by
    have hk0 : 1 ≤ k := by exact_mod_cast hkpos
    by_contra hne
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 0 + 2 * π by positivity)
      hφc.continuousOn (show φ 0 + 2 * π ∈ Ioo (φ 0) (φ (0 + 2 * π)) from
        ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
    obtain ⟨m, hm⟩ := hinj t 0 (by
      rw [hγe, hγe, ht, exp_eq_exp_iff_exists_int]
      rcases hσ with rfl | rfl
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨-1, by push_cast; ring⟩)
    rw [sub_zero] at hm
    subst hm
    rw [zero_add] at ht1
    have hm0 : (0 : ℝ) < m := pos_of_mul_pos_left ht0 (by positivity)
    have hm1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    have : m < 1 := by exact_mod_cast hm1
    omega
  subst hk1
  exact ⟨σ, hσ, φ, contDiff_const.mul hφs, fun t => by
    have := hconst t
    push_cast at hk
    linarith, fun t => by rw [(hd' t).deriv]; exact hpos t, hγe⟩

/-- A regular curve that runs once around the circle extends to an injective norm-keeping smooth
map of the plane with injective differential that is radial near the circle. -/
theorem exists_reparametrisation {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (h1 : ∀ t, ‖γ t‖ = 1)
    (hper : Periodic γ (2 * π)) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hd : ∀ t, deriv γ t ≠ 0) :
    ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧ Injective h ∧ (∀ z, ‖h z‖ = ‖z‖) ∧
      (∀ z, Injective (fderiv ℝ h z)) ∧ (∀ t : ℝ, h (exp (t * I)) = γ t) ∧
      ∀ z, ‖z‖ = 1 → fderiv ℝ h z z = h z := by
  obtain ⟨σ, hσ, φ, hφ, hφp, hφd, hγe⟩ := exists_angle_lift hγ h1 hper hinj hd
  set q : ℝ → ℝ := fun t => φ t - t with hq
  have hqs : ContDiff ℝ ∞ q := hφ.sub contDiff_id
  have hqp : Periodic q (2 * π) := fun t => by simp only [q, hφp]; ring
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (4 * ‖z‖ ^ 2 - 1) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
        contDiff_const)
  set g : ℂ → ℂ := fun z => z * exp ((χ z * q (arg z) : ℝ) * I) with hg
  have hgn : ∀ z, ‖g z‖ = ‖z‖ := fun z => by rw [hg, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hg0 : ∀ᶠ z in 𝓝 (0 : ℂ), g z = z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    rw [mem_ball_zero_iff] at hz
    have : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z])
    simp [g, this]
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact contDiffAt_id.congr_of_eventuallyEq hg0
    · exact contDiffAt_id.mul (((ofRealCLM.contDiff.contDiffAt.comp z
        (hχs.contDiffAt.mul (contDiffAt_periodic_arg hqs hqp hz))).mul contDiffAt_const).cexp)
  -- polar form
  have hpol : ∀ (r θ : ℝ), 0 < r →
      g (r * exp (θ * I)) = r * exp ((θ + χ (r * exp (θ * I)) * q θ : ℝ) * I) := by
    intro r θ hr
    obtain ⟨k, hk⟩ : ∃ k : ℤ, arg (r * exp (θ * I)) = θ + k * (2 * π) := by
      rw [arg_real_mul _ hr, arg_exp_mul_I, toIocMod]
      exact ⟨-toIocDiv Real.two_pi_pos (-π) θ, by rw [zsmul_eq_mul]; push_cast; ring⟩
    have hq' : q (arg (r * exp (θ * I))) = q θ := by rw [hk]; exact hqp.int_mul k θ
    simp only [g, hq', mul_assoc]
    rw [← exp_add]
    push_cast
    ring_nf
  have hgd : ∀ z, Injective (fderiv ℝ g z) := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [EventuallyEq.fderiv_eq (f₁ := g) (f := id) hg0, fderiv_id]
      exact injective_id
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hG := (hgs.differentiable (by simp) z).hasFDerivAt
    set r := ‖z‖
    set θ := arg z
    have hr : 0 < r := norm_pos_iff.2 hz
    have hzp : (r : ℂ) * exp (θ * I) = z := norm_mul_exp_arg_mul_I z
    have hgz : g z = r * exp ((θ + χ z * q θ : ℝ) * I) := by rw [← hzp, hpol r θ hr, hzp]
    -- the angular and the radial derivative
    have hχc : ∀ s : ℝ, χ (r * exp ((s : ℂ) * I)) = χ z := fun s => by
      simp [χ, r, norm_exp_ofReal_mul_I]
    have h2 : fderiv ℝ g z (z * I) = g z * ((1 + χ z * deriv q θ : ℝ) * I) := by
      have hl : HasDerivAt (fun s : ℝ => (r : ℂ) * exp ((s : ℂ) * I)) (z * I) θ := by
        refine (((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp.const_mul (r : ℂ)).congr_deriv ?_
        rw [← hzp]; simp; ring
      have ha := hG.comp_hasDerivAt_of_eq θ hl hzp.symm
      have hb : HasDerivAt (fun s : ℝ => (r : ℂ) * exp ((s + χ z * q s : ℝ) * I))
          (g z * ((1 + χ z * deriv q θ : ℝ) * I)) θ := by
        refine (((((hasDerivAt_id θ).add ((hqs.differentiable (by simp) θ).hasDerivAt.const_mul
          (χ z))).ofReal_comp.mul_const I).cexp.const_mul (r : ℂ))).congr_deriv ?_
        rw [hgz]
        simp
        ring
      refine ha.unique (hb.congr_of_eventuallyEq (.of_eq (funext fun s => ?_)))
      rw [comp_apply, hpol r s hr, hχc]
    obtain ⟨a, h3⟩ : ∃ a : ℝ, fderiv ℝ g z z = g z * ((1 : ℂ) + (a : ℂ) * I) := by
      have hl : HasDerivAt (fun s : ℝ => ((s * r : ℝ) : ℂ) * exp (θ * I)) z 1 := by
        refine (((hasDerivAt_id (1 : ℝ)).mul_const r).ofReal_comp.mul_const (exp (θ *
            I))).congr_deriv ?_
        simp [hzp]
      have ha := hG.comp_hasDerivAt_of_eq 1 hl (by simp [hzp])
      have hχd : DifferentiableAt ℝ (fun s : ℝ => χ (((s * r : ℝ) : ℂ) * exp (θ * I))) 1 :=
        (hχs.differentiable (by simp) _).comp 1 hl.differentiableAt
      have hb := (((hasDerivAt_id (1 : ℝ)).mul_const r).ofReal_comp.mul
        ((((hχd.hasDerivAt).mul_const (q θ)).const_add θ).ofReal_comp.mul_const I).cexp)
      refine ⟨deriv (fun s : ℝ => χ (((s * r : ℝ) : ℂ) * exp (θ * I))) 1 * q θ,
        ha.unique ((hb.congr_deriv ?_).congr_of_eventuallyEq ?_)⟩
      · rw [hgz]
        simp [hzp]
        ring
      · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
        rw [comp_apply, hpol (s * r) θ (mul_pos hs hr)]
        rfl
    -- decompose
    set w := v / z
    have hvw : v = w.re • z + w.im • (z * I) := by
      rw [real_smul, real_smul]
      calc v = w * z := (div_mul_cancel₀ v hz).symm
        _ = ((w.re : ℂ) + w.im * I) * z := by rw [re_add_im]
        _ = _ := by ring
    have hgne : g z ≠ 0 := by rw [← norm_ne_zero_iff, hgn]; exact hr.ne'
    rw [hvw, map_add, map_smul, map_smul, h2, h3, real_smul, real_smul] at hv
    replace hv : g z * ((w.re : ℂ) + ((w.re * a + w.im * (1 + χ z * deriv q θ) : ℝ) : ℂ) * I) = 0
        := by
      rw [← hv]; push_cast; ring
    rw [mul_eq_zero, or_iff_right hgne, Complex.ext_iff] at hv
    simp at hv
    have hpos : 0 < 1 + χ z * deriv q θ := by
      have hq' : deriv q θ = deriv φ θ - 1 := by
        rw [hq, ((hφ.differentiable (by simp) θ).hasDerivAt.fun_sub (hasDerivAt_id' θ)).deriv]
      rw [hq']
      have hc0 : 0 ≤ χ z := Real.smoothTransition.nonneg _
      have hc1 : χ z ≤ 1 := Real.smoothTransition.le_one _
      rcases hc1.lt_or_eq with hlt | heq <;> nlinarith [hφd θ]
    obtain ⟨hre, him⟩ := hv
    rw [hre, zero_mul, zero_add, mul_eq_zero, or_iff_left hpos.ne'] at him
    rw [hvw, hre, him]
    simp
  have hgi : Injective g := by
    intro z w e
    have hn : ‖z‖ = ‖w‖ := by rw [← hgn z, e, hgn]
    rcases eq_or_ne z 0 with rfl | hz
    · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
    set r := ‖z‖
    have hr : 0 < r := norm_pos_iff.2 hz
    have hzp : (r : ℂ) * exp (arg z * I) = z := norm_mul_exp_arg_mul_I z
    have hwp : (r : ℂ) * exp (arg w * I) = w := by rw [hn]; exact norm_mul_exp_arg_mul_I w
    rw [← hzp, ← hwp, hpol _ _ hr, hpol _ _ hr, hzp, hwp,
      show χ w = χ z by simp [χ, r, ← hn]] at e
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (by simpa using hr.ne') e)
    have hk' := congrArg im hk
    simp at hk'
    have hmono : StrictMono fun θ => θ + χ z * q θ := strictMono_of_deriv_pos fun θ => by
      rw [((hasDerivAt_id' θ).fun_add ((hqs.differentiable (by simp) θ).hasDerivAt.const_mul
        (χ z))).deriv, hq, ((hφ.differentiable (by simp) θ).hasDerivAt.fun_sub (hasDerivAt_id'
            θ)).deriv]
      have hc0 : 0 ≤ χ z := Real.smoothTransition.nonneg _
      have hc1 : χ z ≤ 1 := Real.smoothTransition.le_one _
      rcases hc1.lt_or_eq with hlt | heq <;> nlinarith [hφd θ]
    have he : arg z = arg w + k * (2 * π) := hmono.injective (by
      simp only [hqp.int_mul k (arg w)]; linarith)
    rw [← hzp, ← hwp, he]
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  -- mirror if the curve runs backwards
  obtain ⟨m, hmn, hme⟩ : ∃ m : ℂ ≃L[ℝ] ℂ, (∀ z, ‖m z‖ = ‖z‖) ∧
      ∀ x : ℝ, m (exp (x * I)) = exp ((σ * x : ℝ) * I) := by
    rcases hσ with rfl | rfl
    · exact ⟨.refl ℝ ℂ, fun _ => rfl, fun x => by simp⟩
    · refine ⟨conjCLE, fun z => norm_conj z, fun x => ?_⟩
      rw [conjCLE_apply, ← exp_conj]
      simp
  have hmd : ∀ z, fderiv ℝ (fun z => m (g z)) z = (m : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g z) := fun z =>
    (m.hasFDerivAt.comp z (hgs.differentiable (by simp) z).hasFDerivAt).fderiv
  refine ⟨fun z => m (g z), m.contDiff.comp hgs, m.injective.comp hgi, fun z => by rw [hmn, hgn],
    fun z => ?_, fun t => ?_, fun z hz => ?_⟩
  · rw [hmd]
    exact m.injective.comp (hgd z)
  · have := hpol 1 t one_pos
    rw [ofReal_one, one_mul, one_mul] at this
    show m (g _) = _
    rw [this, hme, hγe, show χ (exp ((t : ℂ) * I)) = 1 from
      Real.smoothTransition.one_of_one_le (by simp [norm_exp_ofReal_mul_I]; norm_num)]
    simp [q]
  · rw [hmd]
    show m (fderiv ℝ g z z) = m (g z)
    have hl : HasDerivAt (fun s : ℝ => s • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have ha := (hgs.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 1 hl
      (one_smul ℝ z).symm
    have hb : HasDerivAt (fun s : ℝ => s • g z) (g z) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (g z)
    refine congrArg m (ha.unique (hb.congr_of_eventuallyEq ?_))
    filter_upwards [lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with s hs
    have hs0 : 0 < s := by linarith
    have hχ1 : χ (s • z) = 1 ∧ χ z = 1 := by
      constructor <;> refine Real.smoothTransition.one_of_one_le ?_
      · rw [norm_smul, Real.norm_of_nonneg hs0.le, hz, mul_one]
        nlinarith
      · rw [hz]; norm_num
    simp only [comp_apply, g, hχ1, real_smul, arg_real_mul _ hs0]
    rw [show χ ((s : ℂ) * z) = 1 by simpa [real_smul] using hχ1.1]
    ring

end Complex

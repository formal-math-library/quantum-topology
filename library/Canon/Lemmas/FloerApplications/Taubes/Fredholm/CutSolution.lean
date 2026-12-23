/-
Solutions of the Cauchy-Riemann equation on the cylinder that are cut off far out.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SlowTurn
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CylinderBound
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.AxisEnd

/-!
# Solutions that are cut off

Let `A` be a nondegenerate loop of symmetric maps. For a function `g` with compact support on the
cylinder the equation `∂ₛ f + i ∂ₜ f + A f = g` has functions `f` with compact support as solutions,
up to an error that is small in square means. The supports are only longer by a fixed length.

## Main result

* `FarFloer.Taubes.exists_cut_solution`
-/

open Complex EmbeddedContact.Ends Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

/-- Slow cut-offs of an interval. -/
private theorem exists_slow_cut : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b T : ℝ, 0 < T → ∃ φ : ℝ → ℝ,
    ContDiff ℝ ∞ φ ∧ (∀ s, φ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, |deriv φ s| ≤ C / T) ∧
      (∀ s, a - T / 3 ≤ s → s ≤ b + T / 3 → φ s = 1) ∧ ∀ s, s < a - T ∨ b + T < s → φ s = 0 := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_slow_le
  have h0 : ∀ T x, slowCos T x ∈ Icc (0 : ℝ) 1 := fun T x => by
    have h1 := Real.smoothTransition.nonneg (3 * x / T - 1)
    have h2 := Real.smoothTransition.le_one (3 * x / T - 1)
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by rw [slowAngle]; nlinarith [Real.pi_pos],
      by rw [slowAngle]; nlinarith [Real.pi_pos]⟩, (le_abs_self _).trans (abs_slowCos_le T x)⟩
  refine ⟨2 * C, by positivity, fun a b T hT =>
    ⟨fun s => slowCos T (s - b) * slowCos T (a - s), ?_, fun s => ?_, fun s => ?_,
      fun s h1 h2 => ?_, fun s hs => ?_⟩⟩
  · exact ((contDiff_slowCos T).comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_slowCos T).comp (contDiff_const.sub contDiff_id))
  · exact ⟨mul_nonneg (h0 _ _).1 (h0 _ _).1, mul_le_one₀ (h0 _ _).2 (h0 _ _).1 (h0 _ _).2⟩
  · have hd (x : ℝ) := ((contDiff_slowCos T).differentiable (by simp) x).hasDerivAt
    rw [(((hd (s - b)).comp_sub_const s b).fun_mul ((hd (a - s)).comp_const_sub a s)).deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, mul_div_assoc, two_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_slowCos_le T _)).trans
      (h T hT _).1) ((mul_le_of_le_one_left (abs_nonneg _) (abs_slowCos_le T _)).trans (h T hT _).1)
  · simp only []
    rw [slowCos_of_le hT (by linarith), slowCos_of_le hT (by linarith), one_mul]
  · rcases hs with hs | hs
    · simp only []
      rw [slowCos_of_ge (x := a - s) hT (by linarith), mul_zero]
    · simp only []
      rw [slowCos_of_ge (x := s - b) hT (by linarith), zero_mul]

/-- The square mean of a function on the cylinder that is cut off by a function of the height. -/
private theorem exists_integral_sq_mul_le {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : ℝ → ℝ → ℂ} {φ : ℝ → ℝ} {R : ℝ},
      IsPeriodicField f → IsPeriodicField g → cylinderOperator (fun _ => A) f = g →
      ContDiff ℝ ∞ φ → (∀ s, R ≤ |s| → φ s = 0) → (∀ s t, φ s * g s t = g s t) →
        ∫ s, φ s ^ 2 * ∫ t in (0 : ℝ)..1, ‖f s t‖ ^ 2 ≤
          C * ∫ s, (deriv φ s ^ 2 * (∫ t in (0 : ℝ)..1, ‖f s t‖ ^ 2) +
            ∫ t in (0 : ℝ)..1, ‖g s t‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_integral_sq_le hA hn
  refine ⟨2 * |C|, by positivity, fun {f g φ R} hf hg hfg hφ hR hφg => ?_⟩
  have hh := GaugeAnalysis.isPeriodicField_axis_mul hφ hf
  have hD (s t : ℝ) : cylinderOperator (fun _ => A) (fun s t => (φ s : ℂ) * f s t) s t =
      (deriv φ s : ℝ) * f s t + g s t := by
    have h : A t (φ s * f s t) = φ s * A t (f s t) := (A t).map_smul (φ s) (f s t)
    change dbarField (fun s t => (φ s : ℂ) * f s t) s t + A t (φ s * f s t) = _
    rw [GaugeAnalysis.dbarField_axis_mul hφ hf, ← hφg, ← hfg, h, add_assoc, ← mul_add]
    rfl
  have hc {u : ℝ × ℝ → ℝ} (hu : Continuous u) : Continuous fun s => ∫ t in (0 : ℝ)..1, u (s, t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => u (s, t)) hu 0 1
  have hcs {u : ℝ → ℝ} (hu : Continuous u) (h0 : ∀ s, R < |s| → u s = 0) : Integrable u :=
    hu.integrable_of_hasCompactSupport (.of_support_subset_isCompact (isCompact_Icc (a := -R)
      (b := R)) fun s hs => abs_le.1 (le_of_not_gt fun h => hs (h0 s h)))
  have hφ0 (s : ℝ) (hs : R < |s|) : φ =ᶠ[𝓝 s] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx
    exact hR x (le_of_lt hx)
  have hg0 (s t : ℝ) (hs : R < |s|) : g s t = 0 := by rw [← hφg, hR s hs.le, ofReal_zero, zero_mul]
  have h1 := hC (fun q => φ q.1 * f q.1 q.2) hh.smooth hh.periodic
    ⟨R, fun s t hs => by rw [hR s hs, ofReal_zero, zero_mul]⟩
  have h2 (s : ℝ) : φ s ^ 2 * ∫ t in (0 : ℝ)..1, ‖f s t‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ‖(φ s : ℂ) * f s t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  set u : ℝ × ℝ → ℝ := fun q => ‖(φ q.1 : ℂ) * f q.1 q.2‖ ^ 2 +
    ‖fderiv ℝ (fun q : ℝ × ℝ => (φ q.1 : ℂ) * f q.1 q.2) q‖ ^ 2
  have hu : Continuous u := (hh.continuous.norm.pow 2).add
    ((hh.smooth.continuous_fderiv (by simp)).norm.pow 2)
  refine (integral_mono_of_nonneg (g := fun s => ∫ t in (0 : ℝ)..1, u (s, t))
    (.of_forall fun s => ?_) (hcs (hc hu) fun s hs => ?_)
    (.of_forall fun s => ?_)).trans (h1.trans ?_)
  · exact mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _)
  · refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
    have h : (fun q : ℝ × ℝ => (φ q.1 : ℂ) * f q.1 q.2) =ᶠ[𝓝 (s, t)] fun _ => 0 := by
      filter_upwards [(hφ0 s hs).comp_tendsto continuousAt_fst] with q hq
      rw [show φ q.1 = 0 from hq, ofReal_zero, zero_mul]
    simp only [u]
    rw [h.fderiv_eq, hR s hs.le]
    simp
  · rw [h2]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hh.continuous_right s).norm.pow 2 |>.intervalIntegrable 0 1)
      ((hu.comp (Continuous.prodMk_right s)).intervalIntegrable 0 1) fun t _ =>
        le_add_of_nonneg_right (sq_nonneg _)
  · have h3 (s : ℝ) : ∫ t in (0 : ℝ)..1,
        ‖fderiv ℝ (fun q : ℝ × ℝ => (φ q.1 : ℂ) * f q.1 q.2) (s, t) (1, 0) +
          I * fderiv ℝ (fun q : ℝ × ℝ => (φ q.1 : ℂ) * f q.1 q.2) (s, t) (0, 1) +
            A t (φ s * f s t)‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖(deriv φ s : ℝ) * f s t + g s t‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← hD, ← (hh.hasDerivAt_fst s t).deriv, ← (hh.hasDerivAt_snd s t).deriv]
      rfl
    have hd0 (s : ℝ) (hs : R < |s|) : deriv φ s = 0 :=
      (hφ0 s hs).deriv_eq.trans (deriv_const s 0)
    have hif (s : ℝ) : IntervalIntegrable (fun t => ‖f s t‖ ^ 2) volume 0 1 :=
      ((hf.continuous_right s).norm.pow 2).intervalIntegrable 0 1
    have hig (s : ℝ) : IntervalIntegrable (fun t => ‖g s t‖ ^ 2) volume 0 1 :=
      ((hg.continuous_right s).norm.pow 2).intervalIntegrable 0 1
    simp only [h3]
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg fun s =>
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _)).trans ?_
    rw [mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    have hi : Integrable fun s => deriv φ s ^ 2 * (∫ t in (0 : ℝ)..1, ‖f s t‖ ^ 2) +
        ∫ t in (0 : ℝ)..1, ‖g s t‖ ^ 2 :=
      hcs ((((hφ.continuous_deriv (by simp)).pow 2).mul (hc (hf.continuous.norm.pow 2))).add
        (hc (hg.continuous.norm.pow 2))) fun s hs => ?_
    · rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun s => intervalIntegral.integral_nonneg
        zero_le_one fun t _ => sq_nonneg _) (hi.const_mul 2) (.of_forall fun s => ?_)
      simp only []
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((hif s).const_mul _) (hig s), ← intervalIntegral.integral_const_mul]
      have h3 : Continuous fun t => ‖(deriv φ s : ℝ) * f s t + g s t‖ ^ 2 :=
        ((continuous_const.mul (hf.continuous_right s)).add (hg.continuous_right s)).norm.pow 2
      refine intervalIntegral.integral_mono_on zero_le_one (h3.intervalIntegrable 0 1)
        ((((hif s).const_mul _).add (hig s)).const_mul 2) fun t _ => ?_
      have h4 := norm_add_le ((deriv φ s : ℝ) * f s t) (g s t)
      have h5 : deriv φ s ^ 2 * ‖f s t‖ ^ 2 = ‖(deriv φ s : ℝ) * f s t‖ ^ 2 := by
        rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
      rw [h5]
      nlinarith [norm_nonneg ((deriv φ s : ℝ) * f s t + g s t),
        sq_nonneg (‖(deriv φ s : ℝ) * f s t‖ - ‖g s t‖)]
    · simp only [hd0 s hs, hg0 s _ hs]
      simp

/-- **Solutions that are cut off**: functions with compact support are values of a nondegenerate
operator on functions with compact support, up to a small error in square means. -/
theorem exists_cut_solution {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) : ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 0 < L ∧
      ∀ {g : ℝ → ℝ → ℂ} {a b : ℝ}, IsPeriodicField g → (∀ s t, s < a ∨ b < s → g s t = 0) →
        ∃ f, IsPeriodicField f ∧ (∀ s t, s < a - L ∨ b + L < s → f s t = 0) ∧
          ∫ s, ∫ t in (0 : ℝ)..1, ‖f s t‖ ^ 2 ≤ K * ∫ s, ∫ t in (0 : ℝ)..1, ‖g s t‖ ^ 2 ∧
          ∫ s, ∫ t in (0 : ℝ)..1, ‖cylinderOperator (fun _ => A) f s t - g s t‖ ^ 2 ≤
            δ * ∫ s, ∫ t in (0 : ℝ)..1, ‖g s t‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_integral_sq_mul_le hA hn
  obtain ⟨D, hD, hcut⟩ := exists_slow_cut
  obtain ⟨-, -, hsol⟩ := exists_bounded_solution_potential hA.contDiff hA.periodic hA.inner_apply hn
  refine ⟨C, fun δ hδ => ⟨max 1 (D ^ 2 * C / δ), by positivity, fun {g a b} hg hgab => ?_⟩⟩
  set L := max 1 (D ^ 2 * C / δ)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : (D / L) ^ 2 * C ≤ δ := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h : D ^ 2 * C ≤ δ * L := (div_le_iff₀' hδ).1 (le_max_right 1 (D ^ 2 * C / δ))
    refine h.trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hL1) hδ.le
  -- the height of the support
  set m := max |a| |b|
  have hgm (s t : ℝ) (hs : m < |s|) : g s t = 0 := hgab s t <| by
    by_contra h
    push Not at h
    exact hs.not_ge (abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩)
  obtain ⟨B₀, hB₀⟩ := hg.exists_bound m
  obtain ⟨f, hf, ⟨B, hB⟩, hfg⟩ := hsol g hg ⟨max B₀ 0, fun s t => by
    rcases le_or_gt |s| m with h | h
    · exact (hB₀ s t h).trans (le_max_left _ _)
    · rw [hgm s t h, norm_zero]
      exact le_max_right _ _⟩
  set N : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, ‖f s t‖ ^ 2 with hN
  have hu : Continuous fun q : ℝ × ℝ => ‖f q.1 q.2‖ ^ 2 := hf.continuous.norm.pow 2
  have hNc : Continuous N := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t => ‖f s t‖ ^ 2) hu 0 1
  have hN0 (s : ℝ) : 0 ≤ N s := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hNB (s : ℝ) : N s ≤ B ^ 2 := by
    have h := intervalIntegral.integral_mono_on (f := fun t => ‖f s t‖ ^ 2) (g := fun _ => B ^ 2)
      (μ := volume) zero_le_one (((hf.continuous_right s).norm.pow 2).intervalIntegrable 0 1)
      intervalIntegrable_const fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hB s t) 2
    simpa using h
  have hψ {ψ : ℝ → ℝ} {c M : ℝ} (hψ : Continuous ψ) (hc : ∀ s, |ψ s| ≤ c)
      (h0 : ∀ s, M < |s| → ψ s = 0) :
      ∫ s, ψ s ^ 2 * N s ≤ c ^ 2 * ∫ s in Icc (-M) M, N s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-M) M) fun s hs => by
      rw [h0 s (not_le.1 fun h => hs (abs_le.1 h)), zero_pow two_ne_zero, zero_mul],
      ← integral_const_mul]
    exact setIntegral_mono_on ((hψ.pow 2).mul hNc).continuousOn.integrableOn_Icc
      (continuous_const.mul hNc).continuousOn.integrableOn_Icc measurableSet_Icc fun s _ =>
        mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hc s)).1 (abs_le.1 (hc s)).2) (hN0 s)
  set G := ∫ s, ∫ t in (0 : ℝ)..1, ‖g s t‖ ^ 2 with hG
  have hv : Continuous fun q : ℝ × ℝ => ‖g q.1 q.2‖ ^ 2 := hg.continuous.norm.pow 2
  have hcs {u : ℝ → ℝ} {R : ℝ} (hu : Continuous u) (h0 : ∀ s, R < |s| → u s = 0) : Integrable u :=
    hu.integrable_of_hasCompactSupport (.of_support_subset_isCompact (isCompact_Icc (a := -R)
      (b := R)) fun s hs => abs_le.1 (le_of_not_gt fun h => hs (h0 s h)))
  have hGi : Integrable fun s => ∫ t in (0 : ℝ)..1, ‖g s t‖ ^ 2 :=
    hcs (R := m) (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => ‖g s t‖ ^ 2) hv 0 1) fun s hs => by simp [hgm s _ hs]
  have hcut' {a b T s : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m) (hs : m + T < |s|) :
      s < a - T ∨ b + T < s := by
    by_contra h
    push Not at h
    exact hs.not_ge (abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self b]⟩)
  have hd0 {φ : ℝ → ℝ} {R s : ℝ} (h0 : ∀ s, R < |s| → φ s = 0) (hs : R < |s|) : deriv φ s = 0 := by
    have h : φ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx
      exact h0 x hx
    exact h.deriv_eq.trans (deriv_const s 0)
  have hm0 : 0 ≤ m := (abs_nonneg a).trans (le_max_left _ _)
  -- the solution is square integrable
  have hI (M : ℝ) : ∫ s in Icc (-M) M, N s ≤ C * G := by
    have hlim : Tendsto (fun T : ℝ => C * (4 * D ^ 2 * B ^ 2 / T + G)) atTop (𝓝 (C * (0 + G))) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).add_const G).const_mul C
    rw [zero_add] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop m, eventually_ge_atTop (3 * M)]
      with T hT hTm hTM
    obtain ⟨φ, hφ, hφ1, hφ', hφ2, hφ0⟩ := hcut (-m) m T (by linarith)
    have hφR (s : ℝ) (hs : m + T < |s|) : φ s = 0 :=
      hφ0 s (hcut' (by rw [abs_neg, abs_of_nonneg hm0]) (abs_of_nonneg hm0).le hs)
    have h2 : ∫ s in Icc (-M) M, N s ≤ ∫ s, φ s ^ 2 * N s := by
      rw [← setIntegral_congr_fun (f := fun s => φ s ^ 2 * N s) measurableSet_Icc fun s hs => by
        simp only []
        rw [hφ2 s (by linarith [hs.1]) (by linarith [hs.2]), one_pow, one_mul]]
      exact setIntegral_le_integral (hcs ((hφ.continuous.pow 2).mul hNc) fun s hs => by
        rw [hφR s hs, zero_pow two_ne_zero, zero_mul])
        (.of_forall fun s => mul_nonneg (sq_nonneg _) (hN0 s))
    have hd := hφ.continuous_deriv (by simp)
    have h3 : ∫ s, deriv φ s ^ 2 * N s ≤ 4 * D ^ 2 * B ^ 2 / T := by
      refine (hψ hd hφ' fun s hs => hd0 hφR hs).trans ((mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (g := fun _ => B ^ 2) hNc.continuousOn.integrableOn_Icc
          continuousOn_const.integrableOn_Icc measurableSet_Icc fun s _ => hNB s)
            (sq_nonneg _)).trans ?_)
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, div_pow,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : m + T - -(m + T) ≤ 4 * T := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ D ^ 2 * B ^ 2 * T)]
    refine h2.trans ((h1 hf hg hfg hφ (R := m + T + 1) (fun s hs => hφR s (by linarith))
      fun s t => ?_).trans (mul_le_mul_of_nonneg_left ?_ hC))
    · rcases le_or_gt |s| m with h | h
      · rw [hφ2 s (by linarith [(abs_le.1 h).1]) (by linarith [(abs_le.1 h).2]), ofReal_one,
          one_mul]
      · rw [hgm s t h, mul_zero]
    · have h4 : Integrable fun s => deriv φ s ^ 2 * N s :=
        hcs ((hd.pow 2).mul hNc) fun s hs => by
          rw [hd0 hφR hs, zero_pow two_ne_zero, zero_mul]
      rw [integral_add h4 hGi]
      exact add_le_add_left h3 G
  obtain ⟨φ, hφ, hφ1, hφ', hφ2, hφ0⟩ := hcut a b L (by positivity)
  have hφR (s : ℝ) (hs : m + L < |s|) : φ s = 0 :=
    hφ0 s (hcut' (le_max_left _ _) (le_max_right _ _) hs)
  have h2 (s t : ℝ) : φ s * g s t = g s t := by
    by_cases h : s < a ∨ b < s
    · rw [hgab s t h, mul_zero]
    · push Not at h
      rw [hφ2 s (by linarith) (by linarith), ofReal_one, one_mul]
  refine ⟨fun s t => φ s * f s t, GaugeAnalysis.isPeriodicField_axis_mul hφ hf, fun s t hs => by
    simp only [hφ0 s hs, ofReal_zero, zero_mul], ?_, ?_⟩
  · have h3 := hψ hφ.continuous (c := 1)
      (fun s => abs_le.2 ⟨by linarith [(hφ1 s).1], (hφ1 s).2⟩) hφR
    rw [one_pow, one_mul] at h3
    refine Eq.trans_le ?_ (h3.trans (hI _))
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [hN]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  · have h3 := hψ (hφ.continuous_deriv (by simp)) hφ' fun s hs => hd0 hφR hs
    have h4 : (D / L) ^ 2 * (C * G) ≤ δ * G := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL (integral_nonneg fun s =>
        intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _)
    refine Eq.trans_le ?_ (h3.trans ((mul_le_mul_of_nonneg_left (hI _) (sq_nonneg _)).trans h4))
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [hN]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h5 : A t (φ s * f s t) = φ s * A t (f s t) := (A t).map_smul (φ s) (f s t)
    have h6 : cylinderOperator (fun _ => A) (fun s t => (φ s : ℂ) * f s t) s t - g s t =
        (deriv φ s : ℝ) * f s t := by
      change dbarField (fun s t => (φ s : ℂ) * f s t) s t + A t (φ s * f s t) - g s t = _
      rw [GaugeAnalysis.dbarField_axis_mul hφ hf, ← h2, ← hfg, h5, add_assoc, ← mul_add]
      exact add_sub_cancel_right _ _
    simp only [h6, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]

end FarFloer.Taubes

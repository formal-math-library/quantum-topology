import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Bounded holomorphic functions on half strips with turned edges

Let `f` be a bounded holomorphic function on the part of the strip `0 ≤ re ζ ≤ 1` where
`im ζ < T`. Suppose that `f` is real on the edge `re ζ = 1` and that its values on the other edge
lie on a line of another angle `θ`. The exponential map takes the strip to the upper half-plane,
and a power of the coordinate makes `f` real on both edges; by reflection `f` becomes a function
on a punctured disc with a removable singularity. So `f` is zero, or it has a leading exponent
`θ + k π` at the end of the half strip. On the whole strip such a function is zero.

## Main results

* `FloerAnalysis.GenericCurves.eq_zero_or_exists_leading_exponent`
* `FloerAnalysis.GenericCurves.eq_zero_of_turned_edges`
-/

open Set Filter Topology Complex Metric
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- An angle that is no multiple of `π` differs from an angle between `0` and `π` by a
multiple of `π`. -/
private lemma exists_angle {θ : ℝ} (hθ : ∀ k : ℤ, θ ≠ k * π) :
    ∃ k : ℤ, 0 < θ + k * π ∧ θ + k * π < π := by
  refine ⟨-⌊θ / π⌋, ?_, ?_⟩
  · have h1 := Int.floor_le (θ / π)
    have h2 : (⌊θ / π⌋ : ℝ) ≠ θ / π := fun h => hθ ⌊θ / π⌋ (by rw [h]; field_simp)
    have h3 := (lt_div_iff₀ Real.pi_pos).1 (lt_of_le_of_ne h1 h2)
    push_cast
    linarith
  · have h1 := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one (θ / π))
    push_cast
    linarith

/-- The point of the strip over a point of the closed upper half-plane. -/
private def stripPoint (q : ℂ) : ℂ := 1 + I * log q / π

private lemma stripPoint_re (q : ℂ) : (stripPoint q).re = 1 - q.arg / π := by
  have : stripPoint q = 1 + I * log q * ((π⁻¹ : ℝ) : ℂ) := by
    simp [stripPoint, div_eq_mul_inv]
  rw [this]
  simp [log_im, div_eq_mul_inv]
  ring

private lemma exp_stripPoint {q : ℂ} (hq : q ≠ 0) : exp (π * I * (1 - stripPoint q)) = q := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (π : ℂ) * I * (1 - stripPoint q) = log q := by
    rw [stripPoint]
    field_simp
    linear_combination (-log q) * I_sq
  rw [this, exp_log hq]

/-- On the closed upper half-plane without `0` the point of the strip depends continuously on the
point of the half-plane. -/
private lemma continuousWithinAt_log {q : ℂ} (hq : q ≠ 0) :
    ContinuousWithinAt log {z : ℂ | 0 ≤ z.im} q := by
  by_cases h : q ∈ slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at h
    refine continuousWithinAt_log_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 fun h' => hq ?_) h.2
    exact Complex.ext h' h.2

/-- In the coordinate of the half-plane a function with turned edges is a holomorphic function
times a power. -/
private lemma exists_plane_function {μ : ℝ} (hμ : μ < π) {V : Set ℂ} (hV : IsOpen V)
    (hsym : ∀ z ∈ V, conj z ∈ V) (hV0 : (0 : ℂ) ∈ V) {f : ℂ → ℂ}
    (hf : ContinuousOn f (verticalClosedStrip 0 1 ∩ {ζ | exp (π * I * (1 - ζ)) ∈ V}))
    (hd : DifferentiableOn ℂ f (verticalStrip 0 1 ∩ {ζ | exp (π * I * (1 - ζ)) ∈ V})) {C : ℝ}
    (hb : ∀ ζ ∈ verticalClosedStrip 0 1, exp (π * I * (1 - ζ)) ∈ V → ‖f ζ‖ ≤ C)
    (h1 : ∀ t : ℝ, exp (π * I * (1 - (1 + t * I))) ∈ V → (f (1 + t * I)).im = 0)
    (h0 : ∀ t : ℝ, exp (π * I * (1 - t * I)) ∈ V → (f (t * I) * exp (-(μ * I))).im = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧
      (∀ q ∈ V, q ≠ 0 → ‖h q‖ ≤ C * ‖q‖ ^ (-(μ / π))) ∧
      ∀ ζ ∈ verticalClosedStrip 0 1, exp (π * I * (1 - ζ)) ∈ V →
        f ζ = h (exp (π * I * (1 - ζ))) * exp (μ * I * (1 - ζ)) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set F : ℂ → ℂ := fun q => f (stripPoint q) * exp (-(μ / π * log q)) with hF
  have hU : IsOpen (V \ {0}) := hV.sdiff isClosed_singleton
  -- the point of the closed strip over a point of the closed half-plane
  have hmem : ∀ q ∈ V \ {0}, 0 ≤ q.im → stripPoint q ∈ verticalClosedStrip 0 1 ∩
      {ζ | exp (π * I * (1 - ζ)) ∈ V} := fun q hq him => by
    refine ⟨?_, by simpa only [mem_ofPred_eq, exp_stripPoint hq.2] using hq.1⟩
    have h1 : 0 ≤ q.arg / π := div_nonneg (arg_nonneg_iff.2 him) Real.pi_pos.le
    have h2 : q.arg / π ≤ 1 := (div_le_one Real.pi_pos).2 (arg_le_pi q)
    change (stripPoint q).re ∈ Icc (0 : ℝ) 1
    rw [stripPoint_re]
    exact ⟨by linarith, by linarith⟩
  have hnorm : ∀ q ≠ 0, ‖exp (-(μ / π * log q))‖ = ‖q‖ ^ (-(μ / π)) := fun q hq => by
    rw [norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hq)]
    have : (μ : ℂ) / π = ((μ / π : ℝ) : ℂ) := by push_cast; rfl
    rw [this, neg_re, re_ofReal_mul, log_re]
    ring_nf
  have hFc : ContinuousOn F ((V \ {0}) ∩ {z | 0 ≤ z.im}) := fun q hq => by
    have hlog : ContinuousWithinAt log ((V \ {0}) ∩ {z | 0 ≤ z.im}) q :=
      (continuousWithinAt_log hq.1.2).mono inter_subset_right
    have hs : ContinuousWithinAt stripPoint ((V \ {0}) ∩ {z | 0 ≤ z.im}) q :=
      continuousWithinAt_const.add ((continuousWithinAt_const.mul hlog).div_const _)
    exact ((hf _ (hmem q hq.1 hq.2)).comp hs fun z hz => hmem z hz.1 hz.2).mul
      (continuousWithinAt_const.mul hlog).neg.cexp
  have hFd : ∀ q ∈ V \ {0}, 0 < q.im → DifferentiableAt ℂ F q := fun q hq him => by
    have hlog : DifferentiableAt ℂ log q := differentiableAt_log (Or.inr him.ne')
    have hs : DifferentiableAt ℂ stripPoint q :=
      (differentiableAt_const _).add (((differentiableAt_const _).mul hlog).div_const _)
    have hopen : IsOpen (verticalStrip 0 1 ∩ {ζ : ℂ | exp (π * I * (1 - ζ)) ∈ V}) :=
      (isOpen_Ioo.preimage continuous_re).inter (hV.preimage (by fun_prop))
    refine DifferentiableAt.mul ?_ ((differentiableAt_const _).mul hlog).neg.cexp
    refine (hd.differentiableAt (hopen.mem_nhds ⟨?_, (hmem q hq him.le).2⟩)).comp q hs
    have h1 : 0 < q.arg / π := div_pos (lt_of_le_of_ne (arg_nonneg_iff.2 him.le)
      fun h => him.ne' (arg_eq_zero_iff.1 h.symm).2) Real.pi_pos
    have h2 : q.arg / π < 1 := (div_lt_one Real.pi_pos).2 (arg_lt_pi_iff.2 (Or.inr him.ne'))
    change (stripPoint q).re ∈ Ioo (0 : ℝ) 1
    rw [stripPoint_re]
    exact ⟨by linarith, by linarith⟩
  have hFr : ∀ q ∈ V \ {0}, q.im = 0 → (F q).im = 0 := fun q hq him => by
    set t : ℝ := Real.log ‖q‖ / π with ht
    have hlog : log q = π * t + q.arg * I := by
      rw [log, ht]
      push_cast
      field_simp
    have hV' := (hmem q hq him.ge).2
    have hre : q.re ≠ 0 := fun h => hq.2 (Complex.ext h him)
    rcases lt_or_gt_of_ne hre with h | h
    · have hs : stripPoint q = t * I := by
        rw [stripPoint, hlog, arg_eq_pi_iff.2 ⟨h, him⟩]
        field_simp
        linear_combination I_sq
      have he : exp (-(μ / π * log q)) = exp (-(μ * I)) * (Real.exp (-(μ * t)) : ℝ) := by
        rw [hlog, arg_eq_pi_iff.2 ⟨h, him⟩, ofReal_exp, ← exp_add]
        congr 1
        push_cast
        field_simp
        ring
      rw [hs] at hV'
      rw [hF]
      simp only [hs, he]
      rw [← mul_assoc, im_mul_ofReal, h0 t hV', zero_mul]
    · have hs : stripPoint q = 1 + t * I := by
        rw [stripPoint, hlog, arg_eq_zero_iff.2 ⟨h.le, him⟩]
        field_simp
        push_cast
        ring
      have he : exp (-(μ / π * log q)) = (Real.exp (-(μ * t)) : ℝ) := by
        rw [hlog, arg_eq_zero_iff.2 ⟨h.le, him⟩, ofReal_exp]
        congr 1
        push_cast
        field_simp
        ring
      rw [hs] at hV'
      rw [hF]
      simp only [hs, he]
      rw [im_mul_ofReal, h1 t hV', zero_mul]
  obtain ⟨H, hHd, hHF, hHc⟩ := RealLineReflection.exists_symmetric_extension (f := F) hU
    (fun z hz => ⟨hsym z hz.1, by simpa using hz.2⟩) hFc hFd hFr
  have hHb : ∀ q ∈ V, q ≠ 0 → ‖H q‖ ≤ C * ‖q‖ ^ (-(μ / π)) := fun q hq hq0 => by
    have key : ∀ z ∈ V \ {0}, 0 ≤ z.im → ‖H z‖ ≤ C * ‖z‖ ^ (-(μ / π)) := fun z hz him => by
      rw [hHF ⟨hz, him⟩, hF]
      simp only [norm_mul, hnorm z hz.2]
      exact mul_le_mul_of_nonneg_right (hb _ (hmem z hz him).1 (hmem z hz him).2)
        (Real.rpow_nonneg (norm_nonneg _) _)
    rcases le_total 0 q.im with h | h
    · exact key q ⟨hq, hq0⟩ h
    · have := key (conj q) ⟨hsym q hq, by simpa using hq0⟩ (by simpa using h)
      rwa [hHc q ⟨hq, hq0⟩, norm_conj, norm_conj] at this
  -- the singularity at `0` is removable
  have hVn : V ∈ 𝓝 (0 : ℂ) := hV.mem_nhds hV0
  have hlim : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  have ho : (fun z => H z - H 0) =o[𝓝[≠] 0] fun z => (z - 0)⁻¹ := by
    have h2 : Tendsto (fun r : ℝ => C * r ^ (1 - μ / π) + ‖H 0‖ * r) (𝓝[>] 0) (𝓝 0) := by
      have h3 : 0 < 1 - μ / π := sub_pos.2 ((div_lt_one Real.pi_pos).2 hμ)
      have h4 : ContinuousAt (fun r : ℝ => C * r ^ (1 - μ / π) + ‖H 0‖ * r) 0 :=
        ((Real.continuousAt_rpow_const _ _ (Or.inr h3.le)).const_mul C).add
          (continuousAt_id.const_mul _)
      have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow h3.ne'] using h5
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 (squeeze_zero_norm' ?_ (h2.comp hlim))
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      exact absurd (by simpa using h) hz
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hVn] with z hz hzV
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
      have h6 := hHb z hzV hz
      have h7 : ‖z‖ ^ (1 - μ / π) = ‖z‖ ^ (-(μ / π)) * ‖z‖ := by
        rw [sub_eq_neg_add, Real.rpow_add_one hz0.ne']
      rw [sub_zero, div_inv_eq_mul, norm_mul, Function.comp_apply, h7, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) hz0.le
  refine ⟨Function.update H 0 (limUnder (𝓝[≠] 0) H),
    differentiableOn_update_limUnder_of_isLittleO hVn hHd ho, fun q hq hq0 => ?_,
    fun ζ hζ hζV => ?_⟩
  · rw [Function.update_of_ne hq0]
    exact hHb q hq hq0
  · rw [Function.update_of_ne (exp_ne_zero _)]
    have him : (π * I * (1 - ζ)).im = π * (1 - ζ.re) := by
      simp [mul_assoc]
    have hlog : log (exp (π * I * (1 - ζ))) = π * I * (1 - ζ) :=
      log_exp (by rw [him]; nlinarith [Real.pi_pos, hζ.2])
        (by rw [him]; nlinarith [Real.pi_pos, hζ.1])
    have him' : 0 ≤ (exp (π * I * (1 - ζ))).im := by
      rw [← arg_nonneg_iff, ← log_im, hlog, him]
      exact mul_nonneg Real.pi_pos.le (sub_nonneg.2 hζ.2)
    have hs : stripPoint (exp (π * I * (1 - ζ))) = ζ := by
      rw [stripPoint, hlog]
      field_simp
      linear_combination (1 - ζ) * I_sq
    have he : -(μ / π * (π * I * (1 - ζ))) + μ * I * (1 - ζ) = 0 := by
      field_simp
      ring
    rw [hHF ⟨⟨hζV, exp_ne_zero _⟩, him'⟩, hF]
    simp only [hs]
    rw [hlog, mul_assoc, ← exp_add, he, exp_zero, mul_one]

/-- If the angle is turned by a multiple of `π` the values on the edge stay on their line. -/
private lemma im_turned_eq_zero {z : ℂ} {θ : ℝ} (k : ℤ) (h : (z * exp (-(θ * I))).im = 0) :
    (z * exp (-((θ + k * π : ℝ) * I))).im = 0 := by
  have h1 : exp (-((θ + k * π : ℝ) * I)) = exp (-(θ * I)) * (Real.cos (k * π) : ℝ) := by
    have h2 : -((θ + k * π : ℝ) * I) = -(θ * I) + (-(k * π) : ℝ) * I := by
      push_cast
      ring
    rw [h2, exp_add, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.sin_int_mul_pi]
    simp
  rw [h1, ← mul_assoc, im_mul_ofReal, h, zero_mul]

/-- A bounded holomorphic function on a half strip that is real on one edge and has its values on
a line of another angle `θ` on the other edge is zero, or it has a leading exponent `θ + k π` at
the end of the half strip. -/
theorem eq_zero_or_exists_leading_exponent {θ T : ℝ} (hθ : ∀ k : ℤ, θ ≠ k * π) {f : ℂ → ℂ}
    (hf : ContinuousOn f (verticalClosedStrip 0 1 ∩ {ζ | ζ.im < T}))
    (hd : DifferentiableOn ℂ f (verticalStrip 0 1 ∩ {ζ | ζ.im < T}))
    (hb : ∃ C, ∀ ζ ∈ verticalClosedStrip 0 1, ζ.im < T → ‖f ζ‖ ≤ C)
    (h1 : ∀ t : ℝ, t < T → (f (1 + t * I)).im = 0)
    (h0 : ∀ t : ℝ, t < T → (f (t * I) * exp (-(θ * I))).im = 0) :
    (∀ ζ ∈ verticalClosedStrip 0 1, ζ.im < T → f ζ = 0) ∨
      ∃ k : ℤ, 0 < θ + k * π ∧ ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun t : ℝ => (f (1 + t * I)).re * Real.exp (-((θ + k * π) * t))) atBot (𝓝 c) := by
  obtain ⟨k, hk0, hkπ⟩ := exists_angle hθ
  obtain ⟨C, hC⟩ := hb
  set μ : ℝ := θ + k * π with hμ
  set R : ℝ := Real.exp (π * T)
  have hV : ∀ ζ : ℂ, exp (π * I * (1 - ζ)) ∈ ball (0 : ℂ) R ↔ ζ.im < T := fun ζ => by
    rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_exp]
    simp [mul_assoc, Real.pi_pos]
  have hVs : {ζ : ℂ | exp (π * I * (1 - ζ)) ∈ ball (0 : ℂ) R} = {ζ | ζ.im < T} := Set.ext hV
  obtain ⟨h, hhd, -, hh⟩ := exists_plane_function (μ := μ) hkπ (V := ball 0 R) isOpen_ball
    (fun z hz => by simpa using hz) (mem_ball_self (Real.exp_pos _)) (f := f) (C := C)
    (hVs ▸ hf) (hVs ▸ hd) (fun ζ hζ hζV => hC ζ hζ ((hV ζ).1 hζV))
    (fun t ht => h1 t (by simpa using (hV _).1 ht))
    (fun t ht => im_turned_eq_zero k (h0 t (by simpa using (hV _).1 ht)))
  have h0R : ball (0 : ℂ) R ∈ 𝓝 0 := ball_mem_nhds _ (Real.exp_pos _)
  by_cases htop : analyticOrderAt h 0 = ⊤
  · refine .inl fun ζ hζ hζT => ?_
    have h2 := (hhd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self (Real.exp_pos _))
      (analyticOrderAt_eq_top.1 htop)
    rw [hh ζ hζ ((hV ζ).2 hζT), h2 ((hV ζ).2 hζT), Pi.zero_apply, zero_mul]
  · obtain ⟨g, hg, hg0, hhg⟩ := (hhd.analyticAt h0R).analyticOrderAt_ne_top.1 htop
    set n := analyticOrderNatAt h 0
    -- the point of the half-plane over the edge
    have hq : Tendsto (fun t : ℝ => ((Real.exp (π * t) : ℝ) : ℂ)) atBot (𝓝 0) := by
      have h2 := (continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos))
      rwa [ofReal_zero] at h2
    have hfg : ∀ᶠ t : ℝ in atBot, f (1 + t * I) * (Real.exp (-((θ + (k + n : ℤ) * π) * t)) : ℝ) =
        g (Real.exp (π * t) : ℝ) := by
      filter_upwards [hq.eventually hhg, eventually_lt_atBot T] with t ht htT
      have h2 : ∀ a : ℂ, a * I * (1 - (1 + t * I)) = a * t := fun a => by
        linear_combination (-(a * t)) * I_sq
      have h3 : (1 + t * I : ℂ) ∈ verticalClosedStrip 0 1 := by
        simp [verticalClosedStrip]
      rw [hh _ h3 ((hV _).2 (by simpa using htT)), h2, h2, ← ofReal_mul, ← ofReal_exp, ht,
        sub_zero, smul_eq_mul, ← ofReal_mul, ← ofReal_exp, ← ofReal_pow, ← Real.exp_nat_mul]
      have h4 : Real.exp (n * (π * t)) * Real.exp (μ * t) *
          Real.exp (-((θ + (k + n : ℤ) * π) * t)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff, hμ]
        push_cast
        ring
      have h5 := congrArg (fun r : ℝ => (r : ℂ)) h4
      simp only [ofReal_mul, ofReal_one] at h5
      linear_combination g (Real.exp (π * t) : ℝ) * h5
    have hlim := ((hg.continuousAt.tendsto.comp hq).congr' (hfg.mono fun t ht => ht.symm))
    have him : (g 0).im = 0 := by
      refine tendsto_nhds_unique ((continuous_im.tendsto _).comp hlim)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_lt_atBot T] with t ht
      rw [Function.comp_apply, im_mul_ofReal, h1 t ht, zero_mul]
    refine .inr ⟨k + n, ?_, (g 0).re, fun h => hg0 (Complex.ext h him), ?_⟩
    · push_cast
      have h2 : 0 ≤ (n : ℝ) * π := by positivity
      linarith
    · refine ((continuous_re.tendsto _).comp hlim).congr fun t => ?_
      rw [Function.comp_apply, re_mul_ofReal]

/-- A bounded holomorphic function on the strip that is real on one edge and has its values on a
line of another angle on the other edge is zero. -/
theorem eq_zero_of_turned_edges {θ : ℝ} (hθ : ∀ k : ℤ, θ ≠ k * π) {f : ℂ → ℂ}
    (hf : ContinuousOn f (verticalClosedStrip 0 1)) (hd : DifferentiableOn ℂ f (verticalStrip 0 1))
    (hb : ∃ C, ∀ ζ ∈ verticalClosedStrip 0 1, ‖f ζ‖ ≤ C)
    (h1 : ∀ t : ℝ, (f (1 + t * I)).im = 0)
    (h0 : ∀ t : ℝ, (f (t * I) * exp (-(θ * I))).im = 0) :
    ∀ ζ ∈ verticalClosedStrip 0 1, f ζ = 0 := by
  obtain ⟨k, hk0, hkπ⟩ := exists_angle hθ
  obtain ⟨C, hC⟩ := hb
  set μ : ℝ := θ + k * π
  obtain ⟨h, hhd, hhb, hh⟩ := exists_plane_function (μ := μ) hkπ (V := univ) isOpen_univ
    (fun z hz => mem_univ _) (mem_univ _) (f := f) (C := C) (by simpa using hf) (by simpa using hd)
    (fun ζ hζ _ => hC ζ hζ) (fun t _ => h1 t) (fun t _ => im_turned_eq_zero k (h0 t))
  have hlim : Tendsto h (cocompact ℂ) (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => C * r ^ (-(μ / π))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (div_pos hk0 Real.pi_pos)).const_mul C
    refine squeeze_zero_norm' ?_ (h2.comp (tendsto_norm_cocompact_atTop (E := ℂ)))
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with q hq
    exact hhb q (mem_univ _) hq
  intro ζ hζ
  rw [hh ζ hζ (mem_univ _), (differentiableOn_univ.1 hhd).apply_eq_of_tendsto_cocompact _ hlim,
    zero_mul]

end FloerAnalysis.GenericCurves

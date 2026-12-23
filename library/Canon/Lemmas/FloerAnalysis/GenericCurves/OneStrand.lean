/-
A functional that annihilates the equation of one strand and all motions of its edge near a
crossing vanishes near the end of the strand.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.GenericCurves.BumpIntegrals
import Canon.Lemmas.FloerAnalysis.GenericCurves.EdgeDensity
import Canon.Lemmas.FloerAnalysis.GenericCurves.EdgeGreen
import Canon.Lemmas.FloerAnalysis.GenericCurves.HalfStrip
import Mathlib.NumberTheory.Real.Irrational

/-!
# One strand of a holomorphic disc

A strand is a holomorphic function `a` on a part of the strip `0 ≤ re ζ ≤ 1` that contains a half
strip; it is real on the edge `re ζ = 1` and lies on a line of an irrational angle on the other
edge.  Suppose that a functional on functions on the strip kills `∂_s + i ∂_t` and the motions of
the edge near all small values `± 2 ^ (-n)` of `a`.  Its density is holomorphic, with a leading
exponent at the end of the half strip, and the quotient of this exponent by that of `a` is
irrational.  So the density vanishes on the half strip.

## Main results

* `FloerAnalysis.GenericCurves.eq_zero_or_exists_leading_exponent_atTop`
* `FloerAnalysis.GenericCurves.eq_zero_of_bumps`
-/

open Set Filter Function MeasureTheory Topology Complex Metric
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ComplexConjugate ContDiff ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {θ r T : ℝ} {O : Set ℂ} {a f : ℂ → ℂ}

/-- Points of the edges of the strip are in the closed strip. -/
private lemma edge_mem (t : ℝ) : (1 + t * I : ℂ) ∈ verticalClosedStrip 0 1 := by
  simp [verticalClosedStrip]

/-- A holomorphic function on a part of the strip that is real on the edge `re ζ = 1` is analytic
along this edge. -/
private lemma analyticAt_edge (hO : IsOpen O) (hf : ContinuousOn f (O ∩ verticalClosedStrip 0 1))
    (hd : DifferentiableOn ℂ f (O ∩ verticalStrip 0 1))
    (h1 : ∀ t : ℝ, 1 + t * I ∈ O → (f (1 + t * I)).im = 0) {t : ℝ} (ht : 1 + t * I ∈ O) :
    AnalyticAt ℝ (fun s : ℝ => (f (1 + s * I)).re) t := by
  have hm : Continuous fun z : ℂ => 1 + z * I := by fun_prop
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (hO.preimage hm) t ht
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  have hU : ∀ z ∈ ball (t : ℂ) (min δ 1), 1 + z * I ∈ O := fun z hz =>
    hδO (ball_subset_ball (min_le_left _ _) hz)
  have hre : ∀ z : ℂ, (1 + z * I).re = 1 - z.im := fun z => by simp [sub_eq_add_neg]
  have him : ∀ z ∈ ball (t : ℂ) (min δ 1), z.im < 1 := fun z hz => by
    have h2 := (abs_im_le_norm (z - t)).trans_lt
      ((mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _))
    rw [sub_im, ofReal_im, sub_zero] at h2
    exact (abs_lt.1 h2).2
  have hS : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  obtain ⟨F, hF, hFf, -⟩ := RealLineReflection.exists_symmetric_extension
    (f := fun z => f (1 + z * I)) (U := ball (t : ℂ) (min δ 1)) isOpen_ball (fun z hz => by
      rw [mem_ball_iff_norm] at hz ⊢
      rwa [← conj_ofReal, ← map_sub, norm_conj])
    (hf.comp hm.continuousOn fun z hz => ⟨hU z hz.1, by
      rw [verticalClosedStrip, mem_preimage, hre]
      exact ⟨by linarith [him z hz.1], by linarith [hz.2.out]⟩⟩)
    (fun z hz hz0 => by
      have h2 : 1 + z * I ∈ O ∩ verticalStrip 0 1 := ⟨hU z hz, by
        rw [verticalStrip, mem_preimage, hre]
        exact ⟨by linarith [him z hz], by linarith⟩⟩
      exact (hd.differentiableAt ((hO.inter hS).mem_nhds h2)).comp z (by fun_prop))
    (fun z hz hz0 => by
      have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
      have h3 := h1 z.re (h2 ▸ hU z hz)
      rwa [← h2] at h3)
  refine (hF.analyticAt (ball_mem_nhds _ hδ')).re_ofReal.congr ?_
  filter_upwards [(continuous_ofReal.tendsto t).eventually (ball_mem_nhds _ hδ')] with s hs
  rw [hFf ⟨hs, by simp⟩]

/-- A bounded holomorphic function on an upper half strip that is real on one edge and has its
values on a line of another angle `θ` on the other edge is zero, or it decays with a leading
exponent `k π - θ` at the end of the half strip. -/
theorem eq_zero_or_exists_leading_exponent_atTop (hθ : ∀ k : ℤ, θ ≠ k * π)
    (hf : ContinuousOn f (verticalClosedStrip 0 1 ∩ {ζ | T < ζ.im}))
    (hd : DifferentiableOn ℂ f (verticalStrip 0 1 ∩ {ζ | T < ζ.im}))
    (hb : ∃ C, ∀ ζ ∈ verticalClosedStrip 0 1, T < ζ.im → ‖f ζ‖ ≤ C)
    (h1 : ∀ t : ℝ, T < t → (f (1 + t * I)).im = 0)
    (h0 : ∀ t : ℝ, T < t → (f (t * I) * exp (-(θ * I))).im = 0) :
    (∀ ζ ∈ verticalClosedStrip 0 1, T < ζ.im → f ζ = 0) ∨
      ∃ k : ℤ, 0 < k * π - θ ∧ ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun t : ℝ => (f (1 + t * I)).re * Real.exp ((k * π - θ) * t)) atTop (𝓝 c) := by
  have hcS : ∀ ζ : ℂ, ζ ∈ verticalClosedStrip 0 1 ↔ conj ζ ∈ verticalClosedStrip 0 1 := fun ζ => by
    simp [verticalClosedStrip]
  have hlt : ∀ ζ : ℂ, ζ.im < -T ↔ T < (conj ζ).im := fun ζ => by
    rw [conj_im]
    exact lt_neg
  have hS : IsOpen (verticalStrip 0 1 ∩ {ζ : ℂ | T < ζ.im}) :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hpt1 : ∀ t : ℝ, conj (1 + t * I : ℂ) = 1 + (-t : ℝ) * I := fun t => by simp
  have hpt0 : ∀ t : ℝ, conj (t * I : ℂ) = (-t : ℝ) * I := fun t => by simp
  rcases eq_zero_or_exists_leading_exponent (θ := -θ) (T := -T) (f := fun ζ => conj (f (conj ζ)))
    (fun k hk => hθ (-k) (by push_cast; linarith))
    (continuous_conj.comp_continuousOn (hf.comp continuous_conj.continuousOn fun ζ hζ =>
      ⟨(hcS ζ).1 hζ.1, (hlt ζ).1 hζ.2⟩))
    (fun ζ hζ => by
      have h2 := (hd.differentiableAt (hS.mem_nhds (x := conj ζ) ⟨by
        simpa [verticalStrip] using hζ.1, (hlt ζ).1 hζ.2⟩)).conj_conj
      rw [conj_conj] at h2
      exact h2.differentiableWithinAt)
    (hb.imp fun C hC ζ hζ hζT => by
      rw [norm_conj]
      exact hC _ ((hcS ζ).1 hζ) ((hlt ζ).1 hζT))
    (fun t ht => by rw [hpt1, conj_im, h1 _ (lt_neg.1 ht), neg_zero])
    (fun t ht => by
      have h2 := h0 (-t) (lt_neg.1 ht)
      rw [hpt0, show exp (-((-θ : ℝ) * I)) = conj (exp (-(θ * I))) by
        rw [← exp_conj]; simp, ← map_mul, conj_im, h2, neg_zero]) with h | ⟨k, hk, c, hc, hlim⟩
  · refine .inl fun ζ hζ hζT => ?_
    have h2 := h (conj ζ) ((hcS ζ).1 hζ) (by rwa [hlt, conj_conj])
    rwa [conj_conj, map_eq_zero] at h2
  · refine .inr ⟨k, by linarith, c, hc, (hlim.comp tendsto_neg_atTop_atBot).congr fun t => ?_⟩
    rw [Function.comp_apply, hpt1, neg_neg, conj_re]
    congr 2
    ring

/-- The quotient of two exponents is irrational. -/
private lemma irrational_exponents (hθ : Irrational (θ / π)) {j k : ℤ} (hj : 0 < θ + j * π)
    (hk : 0 < k * π - θ) : Irrational ((k * π - θ) / (θ + j * π)) := by
  rintro ⟨q, hq⟩
  have hq0 : 0 < (q : ℝ) := hq ▸ div_pos hk hj
  have h2 : (q : ℝ) * (θ + j * π) = k * π - θ := by rw [hq, div_mul_cancel₀ _ hj.ne']
  refine hθ ⟨(k - q * j) / (1 + q), ?_⟩
  push_cast
  rw [div_eq_div_iff (by positivity) Real.pi_ne_zero]
  linear_combination -h2

/-- The quotients of the exponents at the two ends of the strip are different. -/
private lemma exponents_ne (hθ : Irrational (θ / π)) {j k j' k' : ℤ} (hj : 0 < θ + j * π)
    (hk : 0 < k * π - θ) (hj' : 0 < j' * π - θ) (hk' : 0 < θ + k' * π) :
    (θ + k' * π) / (j' * π - θ) ≠ (k * π - θ) / (θ + j * π) := fun h => by
  rw [div_eq_div_iff hj'.ne' hj.ne'] at h
  have h2 : 0 < (j + k + j' + k' : ℝ) := by
    refine pos_of_mul_pos_left ?_ Real.pi_pos.le
    linarith
  refine hθ ⟨(k * j' - j * k' : ℤ) / (j + k + j' + k' : ℤ), ?_⟩
  push_cast
  rw [div_eq_div_iff h2.ne' Real.pi_ne_zero]
  refine mul_right_cancel₀ Real.pi_ne_zero ?_
  linear_combination -h

/-- The value of `∂_s + i ∂_t` on a smooth function with compact support in an open set. -/
private lemma dbar_mem {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ O) :
    (fun ζ => fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) ∈ continuousTests ℂ O := by
  have h1 : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have h2 : support (fun ζ => fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) ⊆ tsupport χ := fun ζ hζ =>
    support_fderiv_subset ℝ fun h => hζ (by simp [h])
  exact ⟨by fun_prop, hc.mono' h2, (closure_minimal h2 (isClosed_tsupport χ)).trans hs⟩

open Classical in
/-- The real part of a function along the edge `re ζ = 1`, with a fixed value outside a set. -/
private def onEdge (O : Set ℂ) (f : ℂ → ℂ) (c t : ℝ) : ℝ :=
  if 1 + t * I ∈ O then (f (1 + t * I)).re else c

private lemma onEdge_of_mem {c t : ℝ} (h : 1 + t * I ∈ O) :
    onEdge O f c t = (f (1 + t * I)).re := if_pos h

private lemma onEdge_of_notMem {c t : ℝ} (h : 1 + t * I ∉ O) : onEdge O f c t = c := if_neg h

private lemma onEdge_eventuallyEq (hO : IsOpen O) {c t : ℝ} (h : 1 + t * I ∈ O) :
    (fun s : ℝ => (f (1 + s * I)).re) =ᶠ[𝓝 t] onEdge O f c := by
  have hm : Continuous fun s : ℝ => (1 + s * I : ℂ) := by fun_prop
  filter_upwards [(hO.preimage hm).mem_nhds h] with s hs
  exact (onEdge_of_mem hs).symm

/-- Along the edge the absolute value of a strand that leaves a disc where it leaves its domain is
continuous. -/
private lemma continuous_abs_onEdge (hr : 0 < r) (hO : IsOpen O)
    (ha : ContinuousOn a (O ∩ verticalClosedStrip 0 1))
    (har : ∀ ζ ∈ O ∩ verticalClosedStrip 0 1, ‖a ζ‖ < r)
    (ha1 : ∀ t : ℝ, 1 + t * I ∈ O → (a (1 + t * I)).im = 0)
    (hclosed : ∀ r' < r, IsClosed {t : ℝ | 1 + t * I ∈ O ∧ ‖a (1 + t * I)‖ ≤ r'}) :
    Continuous fun t => |onEdge O a r t| := by
  have habs : ∀ t : ℝ, 1 + t * I ∈ O → |onEdge O a r t| = ‖a (1 + t * I)‖ := fun t ht => by
    rw [onEdge_of_mem ht, abs_re_eq_norm.2 (ha1 t ht)]
  have hout : ∀ t : ℝ, 1 + t * I ∉ O → |onEdge O a r t| = r := fun t ht => by
    rw [onEdge_of_notMem ht, abs_of_pos hr]
  have hle : ∀ t : ℝ, |onEdge O a r t| ≤ r := fun t => by
    by_cases ht : 1 + t * I ∈ O
    · exact (habs t ht).trans_le (har _ ⟨ht, edge_mem t⟩).le
    · exact (hout t ht).le
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : 1 + t * I ∈ O
  · have hm : Continuous fun s : ℝ => (1 + s * I : ℂ) := by fun_prop
    have h2 : ContinuousAt (fun s : ℝ => a (1 + s * I)) t := by
      refine (ha.comp (s := (fun s : ℝ => (1 + s * I : ℂ)) ⁻¹' O) hm.continuousOn fun s hs =>
        ⟨hs, edge_mem s⟩).continuousAt ((hO.preimage hm).mem_nhds ht)
    exact ((continuous_re.continuousAt.comp h2).congr (onEdge_eventuallyEq hO ht)).abs
  · refine tendsto_order.2 ⟨fun r' hr' => ?_, fun r' hr' => ?_⟩
    · replace hr' : r' < r := hr'.trans_eq (hout t ht)
      filter_upwards [(hclosed r' hr').isOpen_compl.mem_nhds fun h => ht h.1] with s hs
      by_cases hs' : 1 + s * I ∈ O
      · rw [habs s hs']
        exact not_le.1 fun h => hs ⟨hs', h⟩
      · rwa [hout s hs']
    · exact .of_forall fun s => (hle s).trans_lt ((hout t ht).symm.trans_lt hr')

/-- Let a functional kill `∂_s + i ∂_t` on functions on the strip with edges in two lines at an
irrational angle, and the motions of the edge of a strand near the late points `± 2 ^ (-n)`. Then
it vanishes on the half strip where the strand begins. -/
theorem eq_zero_of_bumps {θ r T : ℝ} (hθ : Irrational (θ / π)) (hr : 0 < r) {O : Set ℂ}
    (hO : IsOpen O) (hT : {ζ : ℂ | ζ.im < T} ⊆ O) {a : ℂ → ℂ}
    (ha : ContinuousOn a (O ∩ verticalClosedStrip 0 1))
    (had : DifferentiableOn ℂ a (O ∩ verticalStrip 0 1))
    (har : ∀ ζ ∈ O ∩ verticalClosedStrip 0 1, ‖a ζ‖ < r)
    (ha1 : ∀ t : ℝ, 1 + t * I ∈ O → (a (1 + t * I)).im = 0)
    (ha0 : ∀ t : ℝ, t * I ∈ O → (a (t * I) * exp (-(θ * I))).im = 0)
    (hclosed : ∀ r' < r, IsClosed {t : ℝ | 1 + t * I ∈ O ∧ ‖a (1 + t * I)‖ ≤ r'})
    (hbot : ∃ ζ ∈ verticalClosedStrip 0 1, ζ.im < T ∧ a ζ ≠ 0)
    (htop : (∀ᶠ t : ℝ in atTop, 1 + t * I ∉ O) ∨ ∃ T' : ℝ, {ζ : ℂ | T' < ζ.im} ⊆ O ∧
      ∃ ζ ∈ verticalClosedStrip 0 1, T' < ζ.im ∧ a ζ ≠ 0)
    {p : ℝ≥0} (hp : 2 ≤ p) {C : ℝ} {L : continuousTests ℂ O →ₗ[ℝ] ℝ}
    (hL : ∀ f, |L f| ≤
      C * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal)
    (hker : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      (∀ t : ℝ, (χ (1 + t * I)).im = 0) → (∀ t : ℝ, (χ (t * I) * exp (-(θ * I))).im = 0) →
      ∀ f : continuousTests ℂ O,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → L f = 0)
    (hbump : ∀ ε : ℤˣ, ∀ᶠ n : ℕ in atTop, ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧ (∀ t : ℝ, χ (t * I) = 0) ∧
      (∀ t : ℝ, 1 + t * I ∈ O → χ (1 + t * I) = motion 0 ε n (a (1 + t * I))) ∧
      ∀ f : continuousTests ℂ O,
        (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → L f = 0) :
    ∀ f : continuousTests ℂ O, tsupport (f : ℂ → ℂ) ⊆ {ζ | ζ.im < T} → L f = 0 := by
  obtain ⟨w, hwc, hwd, hw1, hw0, ⟨K, hK⟩, hw⟩ := exists_edge_density hO hp hL hker
  have hθ1 : ∀ k : ℤ, θ ≠ k * π := fun k hk => hθ ⟨k, by
    rw [hk, mul_div_cancel_right₀ _ Real.pi_ne_zero, Rat.cast_intCast]⟩
  have hθ2 : ∀ k : ℤ, -θ ≠ k * π := fun k hk => hθ1 (-k) (by push_cast; linarith)
  -- the density, turned by a right angle, is real on the edge
  set v : ℂ → ℂ := fun ζ => -I * w ζ with hv
  have hvw : ∀ ζ, ‖v ζ‖ = ‖w ζ‖ := fun ζ => by simp [hv]
  have hvc : ContinuousOn v (O ∩ verticalClosedStrip 0 1) := continuousOn_const.mul hwc
  have hvd : DifferentiableOn ℂ v (O ∩ verticalStrip 0 1) := hwd.const_mul _
  have hv1 : ∀ t : ℝ, 1 + t * I ∈ O → (v (1 + t * I)).im = 0 := fun t ht => by
    simp [hv, hw1 t ht]
  have hv0 : ∀ t : ℝ, t * I ∈ O → (v (t * I) * exp (-((-θ : ℝ) * I))).im = 0 := fun t ht => by
    have h2 : v (t * I) * exp (-((-θ : ℝ) * I)) = -I * (w (t * I) * exp (θ * I)) := by
      rw [ofReal_neg, neg_mul, neg_neg, hv, mul_assoc]
    rw [h2, neg_mul, neg_im, I_mul_im, hw0 t ht, neg_zero]
  have hbot' : ∀ {S : Set ℂ} {T' : ℝ}, T' ≤ T → S ∩ {ζ | ζ.im < T'} ⊆ O ∩ S := fun h ζ hζ =>
    ⟨hT (hζ.2.out.trans_le h), hζ.1⟩
  have hpt1 : ∀ {t T' : ℝ}, T' ≤ T → t < T' → (1 + t * I : ℂ) ∈ O := fun h ht =>
    hT (by simpa using ht.trans_le h)
  have hpt0 : ∀ {t T' : ℝ}, T' ≤ T → t < T' → (t * I : ℂ) ∈ O := fun h ht =>
    hT (by simpa using ht.trans_le h)
  -- the leading exponent of the strand
  obtain ⟨j, hj, A, hA, haA⟩ := (eq_zero_or_exists_leading_exponent hθ1 (ha.mono (hbot' le_rfl))
    (had.mono (hbot' le_rfl)) ⟨r, fun ζ hζ hζT => (har ζ ⟨hT hζT, hζ⟩).le⟩
    (fun t ht => ha1 t (hpt1 le_rfl ht)) fun t ht => ha0 t (hpt0 le_rfl ht)).resolve_left fun h =>
      hbot.elim fun ζ hζ => hζ.2.2 (h ζ hζ.1 hζ.2.1)
  suffices h : ∀ T' < T, ∀ ζ ∈ verticalClosedStrip 0 1, ζ.im < T' → v ζ = 0 by
    intro f hf
    rw [hw]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ => ?_
    by_cases hfζ : (f : ℂ → ℂ) ζ = 0
    · rw [hfζ, mul_zero, zero_re]
    · obtain ⟨T', h1, h2⟩ := exists_between (hf (subset_tsupport _ hfζ)).out
      rw [norm_eq_zero.1 ((hvw ζ).symm.trans (norm_eq_zero.2 (h T' h2 ζ hζ h1))), zero_mul, zero_re]
  intro T' hT'
  have hbound : ∃ K', ∀ ζ ∈ verticalClosedStrip 0 1, ζ.im < T' → ‖v ζ‖ ≤ K' := by
    obtain ⟨K', hK'⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := T - 1) (b := T')))
      |>.exists_bound_of_continuousOn (hvc.mono fun ζ hζ => ⟨hT (hζ.2.2.trans_lt hT'), hζ.1⟩)
    refine ⟨max K K', fun ζ hζ hζT => ?_⟩
    rcases lt_or_ge ζ.im (T - 1) with h | h
    · rw [hvw]
      refine (hK ζ hζ fun z hz => hT ?_).trans (le_max_left _ _)
      have h2 := (abs_lt.1 ((abs_im_le_norm (z - ζ)).trans_lt (mem_ball_iff_norm.1 hz))).2
      rw [sub_im] at h2
      show z.im < T
      linarith
    · exact (hK' ζ ⟨hζ, h, hζT.le⟩).trans (le_max_right _ _)
  refine (eq_zero_or_exists_leading_exponent hθ2 (hvc.mono (hbot' hT'.le))
    (hvd.mono (hbot' hT'.le)) hbound (fun t ht => hv1 t (hpt1 hT'.le ht))
    fun t ht => hv0 t (hpt0 hT'.le ht)).resolve_right ?_
  rintro ⟨k, hk, E, hE, hvE⟩
  rw [neg_add_eq_sub] at hk hvE
  have hb : Continuous fun x : ℝ => bump (x : ℂ) := bump.continuous.comp continuous_ofReal
  have hbs : support (fun x : ℝ => bump (x : ℂ)) ⊆ Icc (3 / 4) (5 / 4) := fun x hx => by
    have h2 : ‖(x - 1 : ℂ)‖ < 1 / 4 := by
      refine mem_ball_iff_norm.1 (?_ : (x : ℂ) ∈ ball 1 bump.rOut)
      rw [← bump.support_eq]
      exact hx
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt] at h2
    exact ⟨by linarith, by linarith⟩
  -- the integrals over the edge
  have hint : ∀ ε : ℤˣ, ∀ᶠ n : ℕ in atTop,
      ∫ t, onEdge O v 0 t * bump ((ε : ℤ) * 2 ^ n * onEdge O a r t : ℝ) = 0 := fun ε => by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hbump ε] with n ⟨χ, hχ, hχc, hχs, hχ0, hχ1, hLχ⟩
    have h3 := hLχ ⟨_, dbar_mem hχ hχc hχs⟩ fun ζ => rfl
    rw [hw, integral_re_mul_dbar hO hwc hwd (hχ.of_le (by simp)) hχc hχs] at h3
    simp only [hχ0, mul_zero, zero_re, integral_zero, sub_zero] at h3
    rw [← neg_eq_zero, ← integral_neg]
    refine (integral_congr_ae (.of_forall fun t => ?_)).trans h3
    by_cases ht : 1 + t * I ∈ O
    · have h4 : a (1 + t * I) = ((a (1 + t * I)).re : ℂ) :=
        Complex.ext rfl (by simp [ha1 t ht])
      simp only [onEdge_of_mem ht, hχ1 t ht, motion, sub_zero]
      rw [h4]
      push_cast
      simp [hv]
    · have h4 : χ (1 + t * I) = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hχs h)
      simp [onEdge_of_notMem ht, h4]
  refine hE (leading_coefficient_eq_zero (a := onEdge O a r) (e := onEdge O v 0) (r := r)
    (b := fun x : ℝ => bump (x : ℂ)) hb (fun x => bump.nonneg)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hbs)
    ((closure_minimal hbs isClosed_Icc).trans fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
    ⟨1, by simpa using (bump.pos_of_mem_ball (mem_ball_self bump.rOut_pos)).ne'⟩ hr
    (continuous_abs_onEdge hr hO ha har ha1 hclosed) (fun t ht => ?_) hj hk hA
    (haA.congr' ?_) (hvE.congr' ?_) (irrational_exponents hθ hj hk) ?_ fun ε hε => ?_)
  · by_cases ht' : 1 + t * I ∈ O
    · exact ⟨(analyticAt_edge hO ha had ha1 ht').congr (onEdge_eventuallyEq hO ht'),
        (analyticAt_edge hO hvc hvd hv1 ht').congr (onEdge_eventuallyEq hO ht')⟩
    · rw [onEdge_of_notMem ht', abs_of_pos hr] at ht
      exact absurd ht (lt_irrefl _)
  · filter_upwards [eventually_lt_atBot T] with t ht
    rw [onEdge_of_mem (hpt1 le_rfl ht)]
  · filter_upwards [eventually_lt_atBot T] with t ht
    rw [onEdge_of_mem (hpt1 le_rfl ht)]
  · rcases htop with h | ⟨T₁, hT₁, ζ₁, hζ₁⟩
    · exact .inl (h.mono fun t ht => .inr (onEdge_of_notMem ht))
    have htop' : ∀ {S : Set ℂ} {T₂ : ℝ}, T₁ ≤ T₂ → S ∩ {ζ | T₂ < ζ.im} ⊆ O ∩ S := fun h ζ hζ =>
      ⟨hT₁ (h.trans_lt hζ.2.out), hζ.1⟩
    have hpt1' : ∀ {t T₂ : ℝ}, T₁ ≤ T₂ → T₂ < t → (1 + t * I : ℂ) ∈ O := fun h ht =>
      hT₁ (by simpa using h.trans_lt ht)
    have hpt0' : ∀ {t T₂ : ℝ}, T₁ ≤ T₂ → T₂ < t → (t * I : ℂ) ∈ O := fun h ht =>
      hT₁ (by simpa using h.trans_lt ht)
    have hT₁' : T₁ ≤ T₁ + 1 := by linarith
    obtain ⟨j', hj', A', hA', haA'⟩ := (eq_zero_or_exists_leading_exponent_atTop hθ1
      (ha.mono (htop' le_rfl)) (had.mono (htop' le_rfl))
      ⟨r, fun ζ hζ hζT => (har ζ ⟨hT₁ hζT, hζ⟩).le⟩ (fun t ht => ha1 t (hpt1' le_rfl ht))
      fun t ht => ha0 t (hpt0' le_rfl ht)).resolve_left fun h => hζ₁.2.2 (h ζ₁ hζ₁.1 hζ₁.2.1)
    rcases eq_zero_or_exists_leading_exponent_atTop hθ2 (hvc.mono (htop' hT₁'))
      (hvd.mono (htop' hT₁')) ⟨K, fun ζ hζ hζT => by
        rw [hvw]
        refine hK ζ hζ fun z hz => hT₁ ?_
        have h2 := (abs_lt.1 ((abs_im_le_norm (z - ζ)).trans_lt (mem_ball_iff_norm.1 hz))).1
        rw [sub_im] at h2
        show T₁ < z.im
        linarith⟩ (fun t ht => hv1 t (hpt1' hT₁' ht))
      fun t ht => hv0 t (hpt0' hT₁' ht) with h | ⟨k', hk', E', hE', hvE'⟩
    · left
      filter_upwards [eventually_gt_atTop (T₁ + 1)] with t ht
      right
      rw [onEdge_of_mem (hpt1' hT₁' ht), h _ (edge_mem t) (by simpa using ht), zero_re]
    · rw [sub_neg_eq_add, add_comm] at hk' hvE'
      refine .inr ⟨_, _, A', E', hj', hk', hA', hE', haA'.congr' ?_, hvE'.congr' ?_, ?_,
        exponents_ne hθ hj hk hj' hk'⟩
      · filter_upwards [eventually_gt_atTop T₁] with t ht
        rw [onEdge_of_mem (hpt1' le_rfl ht)]
      · filter_upwards [eventually_gt_atTop T₁] with t ht
        rw [onEdge_of_mem (hpt1' le_rfl ht)]
      · simpa using (irrational_exponents hθ hk' hj').inv
  · rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
    · simpa using hint 1
    · simpa using hint (-1)

end FloerAnalysis.GenericCurves

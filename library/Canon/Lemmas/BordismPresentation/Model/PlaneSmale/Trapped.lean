/-
Orbits of a plane field with a logarithm leave every compact set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting

/-!
# Orbits of a plane field with a logarithm

A field `exp θ` of the plane, `θ` continuous, has no orbit which stays in a compact set.  Such an
orbit would lead to a minimal compact invariant set; its lowest point `q` has a horizontal
velocity and its orbit comes back near `q`.  Up to the first return the orbit is almost a closed
curve lying above its tangent at `q`, so, as in Hopf's proof of the turning tangent theorem, the
secant turns by a full angle along the two sides of the triangle of pairs of times, whereas on
the diagonal the tangent, which has a logarithm, turns by almost none.

## Main results

* `BordismPresentation.PlaneSmale.exists_orbit_notMem`: every orbit leaves every compact set.
-/

open Set Filter Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace BordismPresentation.PlaneSmale

section Turning

/-- A continuous function on an interval which misses a value stays on its side of it. -/
theorem side_of_avoid {f : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, f x ≠ v) : (f a < v → f b < v) ∧ (v < f a → v < f b) := by
  constructor <;> intro ha <;> by_contra hn
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab hf ⟨ha.le, not_lt.1 hn⟩
    exact h x hx e
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc' hab hf ⟨not_lt.1 hn, ha.le⟩
    exact h x hx e

/-- A continuous function without zeros on the plane has a continuous logarithm with a given
value at a point. -/
theorem exists_plane_log {G : ℝ × ℝ → ℂ} (hG : Continuous G) (h0 : ∀ p, G p ≠ 0) (p₀ : ℝ × ℝ)
    {a : ℂ} (ha : Complex.exp a = G p₀) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ L p₀ = a ∧ ∀ p, Complex.exp (L p) = G p := by
  obtain ⟨L, ⟨hL, hc⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun p => ⟨G p, h0 p⟩, hG.subtype_mk _⟩ : C(ℝ × ℝ, {z : ℂ // z ≠ 0})) p₀ a (Subtype.ext ha)
  exact ⟨L, L.continuous, hL, fun p => congrArg Subtype.val (congrFun hc p)⟩

/-- A curve of velocity within a tenth of `1` moves by nearly the time elapsed. -/
theorem displacement_bounds {c c' : ℝ → ℂ} (hd : ∀ t, HasDerivAt c (c' t) t) {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ‖c' t - 1‖ ≤ 1 / 10) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    |(c t - c s).re - (t - s)| ≤ (t - s) / 10 ∧ |(c t - c s).im| ≤ (t - s) / 10 := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => c r - (r : ℂ))
    (f' := fun r => c' r - 1) (C := 1 / 10)
    (fun r _ => ((hd r).sub (Complex.ofRealCLM.hasDerivAt)).hasDerivWithinAt)
    (fun r hr => h r ⟨hs.trans hr.1, hr.2.le.trans ht⟩) t (right_mem_Icc.2 hst)
  have e : ((c t - (t : ℂ)) - (c s - (s : ℂ))) = (c t - c s) - ((t - s : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e] at key
  have k : ‖(c t - c s) - ((t - s : ℝ) : ℂ)‖ ≤ (t - s) / 10 := key.trans_eq (by ring)
  exact ⟨by simpa using (Complex.abs_re_le_norm _).trans k,
    by simpa using (Complex.abs_im_le_norm _).trans k⟩

/-- A continuous angle with cosine `1` which starts at `0` stays `0`. -/
theorem eq_zero_of_cos_eq_one {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : f a = 0) (h : ∀ x ∈ Icc a b, Real.cos (f x) = 1) : f b = 0 := by
  have hav : ∀ v : ℝ, Real.cos v = -1 → ∀ x ∈ Icc a b, f x ≠ v := fun v hv x hx e => by
    have := h x hx
    rw [e, hv] at this
    norm_num at this
  have hpi := Real.pi_pos
  have h₁ := (side_of_avoid hab hf (hav π Real.cos_pi)).1 (by rw [h0]; exact hpi)
  have h₂ := (side_of_avoid hab hf (hav (-π) (by simp))).2 (by rw [h0]; linarith)
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1
    (h b (right_mem_Icc.2 hab))

/-- A continuous angle with non-negative sine which starts at `0` stays in `[0, π]`. -/
theorem mem_Icc_pi_of_sin_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : f a = 0) (h : ∀ x ∈ Icc a b, 0 ≤ Real.sin (f x)) :
    f b ∈ Icc 0 π := by
  have hav : ∀ v : ℝ, Real.sin v = -1 → ∀ x ∈ Icc a b, f x ≠ v := fun v hv x hx e => by
    have := h x hx
    rw [e, hv] at this
    norm_num at this
  have hpi := Real.pi_pos
  have h₁ : -(π / 2) < f b :=
    (side_of_avoid hab hf (hav _ (by simp))).2 (by simp [h0, hpi])
  have h₂ : f b < 3 * π / 2 := (side_of_avoid hab hf (hav _ (by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]))).1
      (by rw [h0]; positivity)
  constructor <;> by_contra hn <;> have hb := h b (right_mem_Icc.2 hab)
  · linarith [Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hn) (by linarith)]
  · have := Real.sin_pos_of_pos_of_lt_pi (x := f b - π) (by linarith [not_le.1 hn]) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith

/-- The secant of an arc with non-zero velocity `c'` has a logarithm on the triangle of pairs of
times, which is a logarithm of the velocity on the diagonal. -/
theorem exists_secant_log {c c' : ℝ → ℂ} {T : ℝ} (hT0 : 0 < T)
    (hd : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c') (hne : ∀ t, c' t ≠ 0)
    (h1 : c' 0 = 1) (hinj : InjOn c (Icc 0 T)) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ L (0, 0) = 0 ∧
      (∀ t ∈ Icc 0 T, Complex.exp (L (t, t)) = c' t) ∧
        ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
          ((t - s : ℝ) : ℂ) * Complex.exp (L (s, t)) = c t - c s := by
  -- the secant, on pairs of times in `0 ≤ s ≤ t ≤ T`
  let g : ℝ × ℝ → ℂ := fun p => ∫ r in (0 : ℝ)..1, c' (p.1 + r * (p.2 - p.1))
  have hg : Continuous g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) 0 1
  have hdiag : ∀ t, g (t, t) = c' t := fun t => by simp [g]
  have hsec : ∀ s t, ((t - s : ℝ) : ℂ) * g (s, t) = c t - c s := fun s t => by
    have hF : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => c (s + r * (t - s)))
        ((t - s : ℝ) • c' (s + r * (t - s))) r := fun r _ => by
      simpa [Function.comp_def] using (hd _).scomp r
        (((hasDerivAt_id r).mul_const (t - s)).const_add s)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_smul] at h
    simpa [g, Complex.real_smul] using h
  let ρ : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min p.1 (max 0 (min p.2 T))), max 0 (min p.2 T))
  have hρ : Continuous ρ := by fun_prop
  have hρid : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ρ (s, t) = (s, t) := fun hs hst ht => by
    simp [ρ, min_eq_left ht, max_eq_right (hs.trans hst), min_eq_left hst, max_eq_right hs]
  have hgne : ∀ p, g (ρ p) ≠ 0 := fun p => by
    obtain ⟨hst, hs, ht⟩ : (ρ p).1 ≤ (ρ p).2 ∧ 0 ≤ (ρ p).1 ∧ (ρ p).2 ≤ T :=
      ⟨max_le (le_max_left _ _) (min_le_right _ _), le_max_left _ _,
        max_le hT0.le (min_le_right _ _)⟩
    rcases hst.eq_or_lt with e | e
    · rw [show g (ρ p) = g ((ρ p).1, (ρ p).2) from rfl, ← e, hdiag]
      exact hne _
    · intro h
      have h' := hsec (ρ p).1 (ρ p).2
      rw [show g ((ρ p).1, (ρ p).2) = 0 from h, mul_zero, eq_comm, sub_eq_zero] at h'
      exact e.ne' (hinj ⟨hs.trans hst, ht⟩ ⟨hs, hst.trans ht⟩ h')
  obtain ⟨L, hL, hL0, hLe⟩ := exists_plane_log (hg.comp hρ) hgne (0, 0) (a := 0)
    (by simp [hρid le_rfl le_rfl hT0.le, hdiag, h1])
  refine ⟨L, hL, hL0, fun t ht => ?_, fun hs hst ht => ?_⟩
  · rw [hLe, Function.comp_apply, hρid ht.1 le_rfl ht.2, hdiag]
  · rw [hLe, Function.comp_apply, hρid hs hst ht, hsec]

/-- **No almost closed curve of almost no turning lies above its tangent at its start.** -/
theorem false_of_almostClosed {c c' ℓ : ℝ → ℂ} {T δ : ℝ} (hδ : 0 < δ) (hT : 2 * δ ≤ T)
    (hd : ∀ t, HasDerivAt c (c' t) t) (hℓ : Continuous ℓ) (hexp : ∀ t, Complex.exp (ℓ t) = c' t)
    (h0 : c 0 = 0) (h1 : c' 0 = 1) (him : ∀ t ∈ Icc 0 T, 0 ≤ (c t).im)
    (hinj : InjOn c (Icc 0 T)) (hstart : ∀ t ∈ Icc 0 δ, ‖c' t - 1‖ ≤ 1 / 10)
    (hend : ∀ t ∈ Icc (T - δ) T, ‖c' t - 1‖ ≤ 1 / 10) (hlog : |(ℓ T).im - (ℓ 0).im| < 1)
    (hfar : ∀ s ∈ Icc δ (T - δ), ‖c T‖ < ‖c s‖) (hsmall : ‖c T‖ ≤ δ / 2)
    (hback : (c T * conj (c' T)).re ≤ 0) : False := by
  have hT0 : 0 < T := by linarith
  have hc' : Continuous c' :=
    (Complex.continuous_exp.comp hℓ).congr hexp
  have hne : ∀ t, c' t ≠ 0 := fun t => hexp t ▸ Complex.exp_ne_zero _
  obtain ⟨L, hL, hL0, hLd, hsec⟩ := exists_secant_log hT0 hd hc' hne h1 hinj
  let Λ : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im
  have hΛc : ∀ {f₁ f₂ : ℝ → ℝ}, Continuous f₁ → Continuous f₂ → ∀ A : Set ℝ,
      ContinuousOn (fun r => Λ (f₁ r) (f₂ r)) A := fun h h' _ =>
    (Complex.continuous_im.comp (hL.comp (h.prodMk h'))).continuousOn
  have hpolar : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      (c t - c s).re = (t - s) * (Real.exp (L (s, t)).re * Real.cos (Λ s t)) ∧
        (c t - c s).im = (t - s) * (Real.exp (L (s, t)).re * Real.sin (Λ s t)) :=
    fun hs hst ht => by
      simp [← hsec hs hst ht, Complex.exp_re, Complex.exp_im, Λ]
  -- along the diagonal the angle follows the logarithm of the velocity
  have hTT : |Λ T T| < 1 := by
    let f : ℝ → ℝ := fun t => Λ t t - (ℓ t).im + (ℓ 0).im
    have hcos : ∀ t ∈ Icc 0 T, Real.cos (f t) = 1 := fun t ht => by
      have e : Complex.exp (L (t, t) - ℓ t + ℓ 0) = 1 := by
        rw [Complex.exp_add, Complex.exp_sub, hLd t ht, hexp, hexp, h1, mul_one, div_self (hne t)]
      have hre := Complex.norm_exp (L (t, t) - ℓ t + ℓ 0)
      rw [e, norm_one] at hre
      have hre' : Real.exp ((L (t, t)).re - (ℓ t).re + (ℓ 0).re) = 1 := by simpa using hre.symm
      simpa [Complex.exp_re, hre', f, Λ] using congrArg Complex.re e
    have hfT := eq_zero_of_cos_eq_one (f := f) hT0.le
      (((hΛc continuous_id continuous_id _).sub (by fun_prop)).add continuousOn_const)
      (by simp [f, Λ, hL0]) hcos
    rw [show Λ T T = (ℓ T).im - (ℓ 0).im from by simp only [f] at hfT; linarith]
    exact hlog
  -- from the start the secant points upwards
  have hA : ∀ t ∈ Icc 0 T, Λ 0 t ∈ Icc 0 π := fun t ht => by
    have hsin : ∀ r ∈ Icc 0 T, 0 ≤ Real.sin (Λ 0 r) := fun r hr => by
      rcases hr.1.eq_or_lt with rfl | hr'
      · simp [Λ, hL0]
      · have h := him r hr
        obtain ⟨-, e⟩ := hpolar le_rfl hr.1 hr.2
        rw [h0, sub_zero, sub_zero] at e
        rw [e] at h
        exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hr') (Real.exp_pos _)
    exact mem_Icc_pi_of_sin_nonneg ht.1 (hΛc continuous_const continuous_id _) (by simp [Λ, hL0])
      fun r hr => hsin r ⟨hr.1, hr.2.trans ht.2⟩
  -- the velocity near both ends is nearly `1`
  have hre : ∀ r ∈ Icc (T - δ) T, 9 / 10 ≤ (c' r).re ∧ |(c' r).im| ≤ 1 / 10 := fun r hr => by
    have h₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans (hend r hr))
    have h₂ := (Complex.abs_im_le_norm _).trans (hend r hr)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h₁ h₂
    exact ⟨by linarith, h₂⟩
  have hcT : (c T).re ≤ (c T).im / 9 := by
    obtain ⟨hr, hi⟩ := hre T (right_mem_Icc.2 (by linarith))
    have h := hback
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
    have hy := him T (right_mem_Icc.2 hT0.le)
    rcases le_or_gt (c T).re 0 with hx | hx
    · linarith
    · nlinarith [(abs_le.1 hi).1]
  -- to the end, from the first times
  have hB1 : ∀ s ∈ Icc 0 δ, Real.cos (Λ s T) ≠ 1 := fun s hs e => by
    obtain ⟨er, ei⟩ := hpolar hs.1 (by linarith [hs.2] : s ≤ T) le_rfl
    have hsin : Real.sin (Λ s T) = 0 := by simpa [e] using Real.sin_sq_add_cos_sq (Λ s T)
    rw [hsin, mul_zero, mul_zero] at ei
    obtain ⟨b₁, b₂⟩ := displacement_bounds hd hstart le_rfl hs.1 hs.2
    rw [h0, sub_zero, sub_zero] at b₁ b₂
    have hpos : 0 < (c T - c s).re := by
      rw [er, e, mul_one]
      exact mul_pos (by linarith [hs.2]) (Real.exp_pos _)
    simp only [Complex.sub_re, Complex.sub_im] at hpos ei
    linarith [abs_le.1 b₁, abs_le.1 b₂, hcT, him T (right_mem_Icc.2 hT0.le), hs.1]
  have hB1δ : Λ δ T ∈ Ioo (π / 2) (3 * π / 2) := by
    have hc := hΛc continuous_id continuous_const (Icc 0 δ) (f₂ := fun _ => T)
    have hav : ∀ v : ℝ, Real.cos v = 1 → ∀ s ∈ Icc 0 δ, Λ s T ≠ v := fun v hv s hs e =>
      hB1 s hs (e ▸ hv)
    obtain ⟨a0, a1⟩ := hA T (right_mem_Icc.2 hT0.le)
    have a0' : 0 < Λ 0 T := lt_of_le_of_ne a0
      fun e => hB1 0 (left_mem_Icc.2 hδ.le) (by rw [← e, Real.cos_zero])
    have h₁ := (side_of_avoid hδ.le hc (hav 0 Real.cos_zero)).2 a0'
    have h₂ := (side_of_avoid hδ.le hc (hav (2 * π) Real.cos_two_pi)).1
      (by simp only [id_eq]; linarith [Real.pi_pos])
    obtain ⟨b₁, -⟩ := displacement_bounds hd hstart le_rfl hδ.le le_rfl
    rw [h0, sub_zero, sub_zero] at b₁
    have hneg : (c T - c δ).re < 0 := by
      have := (Complex.re_le_norm (c T)).trans hsmall
      simp only [Complex.sub_re]
      linarith [abs_le.1 b₁]
    obtain ⟨er, -⟩ := hpolar hδ.le (by linarith : δ ≤ T) le_rfl
    have hcos : Real.cos (Λ δ T) < 0 := by
      by_contra hn
      rw [er] at hneg
      exact hneg.not_ge (mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le (not_lt.1 hn)))
    constructor <;> by_contra hn
    · linarith [Real.cos_nonneg_of_mem_Icc (x := Λ δ T)
        ⟨by simp only [id_eq] at h₁; linarith [Real.pi_pos], not_lt.1 hn⟩]
    · have := Real.cos_nonneg_of_mem_Icc (x := Λ δ T - 2 * π)
        ⟨by linarith [not_lt.1 hn], by simp only [id_eq] at h₂; linarith [Real.pi_pos]⟩
      rw [Real.cos_sub_two_pi] at this
      linarith
  have hA₁ : Λ 0 δ < π / 2 := by
    obtain ⟨er, -⟩ := hpolar le_rfl hδ.le (by linarith : δ ≤ T)
    obtain ⟨b₁, -⟩ := displacement_bounds hd hstart le_rfl hδ.le le_rfl
    by_contra hn
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn)
      (by linarith [(hA δ ⟨hδ.le, by linarith⟩).2, Real.pi_pos])
    have hle := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 hδ.le)
      (Real.exp_pos (L (0, δ)).re).le) this
    rw [mul_assoc, ← er] at hle
    linarith [abs_le.1 b₁]
  have hA₂ : π / 2 < Λ 0 (T - δ) := by
    have hm : T - δ ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    obtain ⟨er, -⟩ := hpolar le_rfl hm.1 hm.2
    obtain ⟨b₁, -⟩ := displacement_bounds hd hend le_rfl (by linarith : T - δ ≤ T) le_rfl
    have hneg : (c (T - δ) - c 0).re < 0 := by
      have := (Complex.re_le_norm (c T)).trans hsmall
      simp only [Complex.sub_re] at b₁
      rw [h0, sub_zero]
      linarith [abs_le.1 b₁]
    by_contra hn
    rw [er] at hneg
    exact hneg.not_ge (mul_nonneg (by linarith [hm.1]) (mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hA _ hm).1, Real.pi_pos], not_lt.1 hn⟩)))
  -- in between the end is closer to the start than the orbit
  have hB2 : π < Λ (T - δ) T := by
    have hcos : ∀ s ∈ Icc δ (T - δ), Real.cos (Λ s T - Λ 0 s) < 0 := fun s hs => by
      have hs0 : 0 < s := hδ.trans_le hs.1
      have e₁ := hsec hs0.le (by linarith [hs.2] : s ≤ T) le_rfl
      have e₂ := hsec le_rfl hs0.le (by linarith [hs.2] : s ≤ T)
      rw [h0, sub_zero, sub_zero] at e₂
      have hneg : ((c T - c s) * conj (c s)).re < 0 := by
        have h := hfar s hs
        have hle : (c T * conj (c s)).re ≤ ‖c T‖ * ‖c s‖ :=
          (Complex.re_le_norm _).trans (by simp)
        rw [sub_mul, Complex.sub_re, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (c T)]
      rw [← e₁, ← e₂, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, mul_mul_mul_comm,
        ← Complex.exp_add, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_re] at hneg
      simp only [Complex.add_im, Complex.conj_im, Complex.add_re, Complex.conj_re] at hneg
      by_contra hn
      exact hneg.not_ge (mul_nonneg (mul_nonneg (by linarith [hs.2]) hs0.le)
        (mul_nonneg (Real.exp_pos _).le (by simpa [Λ, sub_eq_add_neg] using not_lt.1 hn)))
    have hc : ContinuousOn (fun s => Λ s T - Λ 0 s) (Icc δ (T - δ)) :=
      (hΛc continuous_id continuous_const _).sub (hΛc continuous_const continuous_id _)
    have hav : ∀ v : ℝ, Real.cos v = 0 → ∀ s ∈ Icc δ (T - δ), Λ s T - Λ 0 s ≠ v :=
      fun v hv s hs e => (hcos s hs).ne (e ▸ hv)
    have hD : π / 2 < Λ δ T - Λ 0 δ := by
      by_contra hn
      exact (hcos δ (left_mem_Icc.2 (by linarith))).not_ge (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hB1δ.1, hA₁, Real.pi_pos], not_lt.1 hn⟩)
    linarith [(side_of_avoid (by linarith : δ ≤ T - δ) hc (hav _ Real.cos_pi_div_two)).2 hD, hA₂]
  -- and at the last times the secant points forwards
  have hB3 : ∀ s ∈ Icc (T - δ) T, Λ s T ≠ π / 2 := fun s hs e => by
    rcases hs.2.eq_or_lt with rfl | hlt
    · linarith [abs_lt.1 hTT, Real.two_le_pi]
    obtain ⟨er, -⟩ := hpolar (by linarith [hs.1] : 0 ≤ s) hs.2 le_rfl
    obtain ⟨b₁, -⟩ := displacement_bounds hd hend hs.1 hs.2 le_rfl
    rw [er, e, Real.cos_pi_div_two, mul_zero, mul_zero] at b₁
    linarith [abs_le.1 b₁]
  have := (side_of_avoid (by linarith : T - δ ≤ T) (hΛc continuous_id continuous_const _) hB3).2
    (by simp only [id_eq]; linarith [Real.pi_pos] : π / 2 < Λ (id (T - δ)) T)
  linarith [abs_lt.1 hTT, Real.two_le_pi, show π / 2 < Λ T T from this]

end Turning

section Orbits

variable {θ : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- An orbit which stays in a compact set from time `0` on accumulates on a closed invariant
set in it, all whose points it approaches at arbitrarily late times. -/
theorem exists_invariant (hc : Continuous fun p : ℝ × ℂ => Φ p.1 p.2)
    (hadd : ∀ s t z, Φ (s + t) z = Φ s (Φ t z)) {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hz : ∀ t, 0 ≤ t → Φ t z ∈ K) :
    ∃ A ⊆ K, IsClosed A ∧ A.Nonempty ∧ (∀ r, MapsTo (Φ r) A A) ∧
      ∀ N, A ⊆ closure ((Φ · z) '' Ici N) := by
  let Z : ℕ → Set ℂ := fun n => closure ((Φ · z) '' Ici (n : ℝ))
  have hZK : ∀ n, Z n ⊆ K := fun n => closure_minimal
    (image_subset_iff.2 fun t ht => hz t ((Nat.cast_nonneg n).trans ht)) hK.isClosed
  have hne : (⋂ n, Z n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Z
      (fun n => closure_mono (image_mono (Ici_subset_Ici.2 (Nat.cast_le.2 n.le_succ))))
      (fun _ => nonempty_Ici.image _ |>.closure) (hK.of_isClosed_subset isClosed_closure (hZK 0))
      fun _ => isClosed_closure
  refine ⟨⋂ n, Z n, (iInter_subset _ 0).trans (hZK 0), isClosed_iInter fun _ => isClosed_closure,
    hne, fun r w hw => mem_iInter.2 fun n => ?_, fun N w hw => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) - r)
    have hΦ : Continuous (Φ r) := hc.comp (continuous_const.prodMk continuous_id)
    refine closure_mono ?_ (image_closure_subset_closure_image hΦ
      (mem_image_of_mem _ (mem_iInter.1 hw m)))
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨r + t, by simp only [mem_Ici] at ht ⊢; linarith, hadd r t z⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge N
    exact closure_mono (image_mono (Ici_subset_Ici.2 hn)) (mem_iInter.1 hw n)

/-- An orbit which stays in a compact set leads to a minimal closed invariant set in it. -/
theorem exists_minimal_invariant (hc : Continuous fun p : ℝ × ℂ => Φ p.1 p.2)
    (hadd : ∀ s t z, Φ (s + t) z = Φ s (Φ t z)) {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (h : ∀ t, 0 ≤ t → Φ t z ∈ K) :
    ∃ M ⊆ K, IsClosed M ∧ M.Nonempty ∧ (∀ r, MapsTo (Φ r) M M) ∧
      ∀ A ⊆ M, IsClosed A → A.Nonempty → (∀ r, MapsTo (Φ r) A A) → M ⊆ A := by
  obtain ⟨A₀, hA₀K, hA₀, hA₀ne, hA₀i, -⟩ := exists_invariant hc hadd hK h
  -- a minimal closed invariant set
  let S : Set (Set ℂ) := {A | A ⊆ K ∧ IsClosed A ∧ A.Nonempty ∧ ∀ r, MapsTo (Φ r) A A}
  obtain ⟨M, -, ⟨hMK, hMc, hMne, hMi⟩, hmin⟩ := zorn_superset_nonempty S (fun C hCS hC hCne => by
    refine ⟨⋂₀ C, ⟨?_, isClosed_sInter fun A hA => (hCS hA).2.1, ?_, fun r w hw A hA =>
      (hCS hA).2.2.2 r (hw A hA)⟩, fun A hA => sInter_subset_of_mem hA⟩
    · obtain ⟨A, hA⟩ := hCne
      exact (sInter_subset_of_mem hA).trans (hCS hA).1
    · have : Nonempty C := hCne.coe_sort
      rw [sInter_eq_iInter]
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        (directedOn_iff_directed.1 fun a ha b hb => (hC.total ha hb).elim
          (fun h => ⟨a, ha, subset_rfl, h⟩) fun h => ⟨b, hb, h, subset_rfl⟩)
        (fun A => (hCS A.2).2.2.1)
        (fun A => hK.of_isClosed_subset (hCS A.2).2.1 (hCS A.2).1) fun A => (hCS A.2).2.1)
    A₀ ⟨hA₀K, hA₀, hA₀ne, hA₀i⟩
  exact ⟨M, hMK, hMc, hMne, hMi, fun A hAM hA hAne hAi =>
    hmin ⟨hAM.trans hMK, hA, hAne, hAi⟩ hAM⟩

/-- The identity or the conjugation, whichever makes the upper half plane lie above a tangent
of velocity `u`. -/
theorem exists_orientation {u : ℝ} (hune : u ≠ 0) :
    ∃ τ : ℂ →L[ℝ] ℂ, (∀ w, ‖τ w‖ = ‖w‖) ∧
      (∀ w, Complex.exp (τ w) = τ (Complex.exp w)) ∧ (τ (u : ℂ) = u) ∧
      ∀ w : ℂ, 0 ≤ w.im → 0 ≤ u⁻¹ * (τ w).im := by
  rcases hune.lt_or_gt with hlt | hgt
  · refine ⟨Complex.conjCLE, fun w => by simp, fun w => by simp [Complex.exp_conj],
      by simp, fun w hw => ?_⟩
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hlt.le) (by simpa using hw)
  · exact ⟨ContinuousLinearMap.id ℝ ℂ, fun w => rfl, fun w => rfl, rfl,
      fun w hw => mul_nonneg (inv_nonneg.2 hgt.le) hw⟩

/-- **No orbit of a field with a continuous logarithm stays in a compact set.** -/
theorem exists_orbit_notMem (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hd : ∀ x t, HasDerivAt (fun u => Φ u x) (Complex.exp (θ (Φ t x))) t) (hθ : Continuous θ)
    {K : Set ℂ} (hK : IsCompact K) (x : ℂ) : ∃ t : ℝ, 0 ≤ t ∧ Φ t x ∉ K := by
  have hc := hΦ.continuous
  by_contra h
  push Not at h
  obtain ⟨M, hMK, hMc, hMne, hMi, hmin⟩ := exists_minimal_invariant hc hadd hK h
  -- its lowest point, whose velocity is horizontal
  have hMk : IsCompact M := hK.of_isClosed_subset hMc hMK
  obtain ⟨q, hq, hlow⟩ := hMk.exists_isMinOn hMne Complex.continuous_im.continuousOn
  have hup : ∀ t, 0 ≤ (Φ t q - q).im := fun t => by
    simpa using hlow (hMi t hq)
  have hu0 : (Complex.exp (θ q)).im = 0 := by
    have hmin' : IsLocalMin (fun t => (Φ t q).im) 0 :=
      Eventually.of_forall fun t => by simpa [h0] using hlow (hMi t hq)
    simpa [h0] using IsLocalMin.hasDerivAt_eq_zero hmin'
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hd q 0))
  set u := (Complex.exp (θ q)).re with hu'
  have hu : Complex.exp (θ q) = (u : ℂ) := Complex.ext rfl (by simp [hu0])
  have hune : u ≠ 0 := fun e => Complex.exp_ne_zero (θ q) (by rw [hu, e, Complex.ofReal_zero])
  obtain ⟨τ, hτn, hτe, hτu, hτi⟩ := exists_orientation hune
  -- the orbit read with velocity `1` at the start
  let α : ℂ := Complex.log ((u⁻¹ : ℝ) : ℂ)
  have hα : Complex.exp α = ((u⁻¹ : ℝ) : ℂ) :=
    Complex.exp_log (Complex.ofReal_ne_zero.2 (inv_ne_zero hune))
  let v : ℂ → ℂ := fun w => ((u⁻¹ : ℝ) : ℂ) * τ (Complex.exp (θ w))
  let c : ℝ → ℂ := fun t => ((u⁻¹ : ℝ) : ℂ) * τ (Φ t q - q)
  have hcd : ∀ t, HasDerivAt c (v (Φ t q)) t := fun t =>
    (τ.hasFDerivAt.comp_hasDerivAt t ((hd q t).sub_const q)).const_mul _
  have hcn : ∀ t, ‖c t‖ = ‖Φ t q - q‖ / |u| := fun t => by
    simp only [c, norm_mul, hτn, Complex.norm_real, norm_inv, Real.norm_eq_abs,
      div_eq_inv_mul]
  have hv1 : v q = 1 := by
    simp only [v, hu, hτu, ← Complex.ofReal_mul, inv_mul_cancel₀ hune, Complex.ofReal_one]
  obtain ⟨ε, hε, hεq⟩ : ∃ ε > 0, ∀ w, dist w q < ε →
      ‖v w - 1‖ ≤ 1 / 10 ∧ ‖θ w - θ q‖ < 1 := by
    have hv : Continuous v :=
      continuous_const.mul (τ.continuous.comp (Complex.continuous_exp.comp hθ))
    obtain ⟨e₁, he₁, h₁⟩ := Metric.continuousAt_iff.1 (hv.continuousAt (x := q)) (1 / 10)
      (by norm_num)
    obtain ⟨e₂, he₂, h₂⟩ := Metric.continuousAt_iff.1 (hθ.continuousAt (x := q)) 1 one_pos
    exact ⟨min e₁ e₂, lt_min he₁ he₂, fun w hw =>
      ⟨by simpa [hv1, dist_eq_norm] using (h₁ (hw.trans_le (min_le_left _ _))).le,
        by simpa [dist_eq_norm] using h₂ (hw.trans_le (min_le_right _ _))⟩⟩
  obtain ⟨ρ, hρ, hρq⟩ : ∃ ρ > 0, ∀ r w, |r| < ρ → dist w q < ρ → dist (Φ r w) q < ε := by
    obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (0, q))) ε hε
    exact ⟨ρ, hρ, fun r w hr hw => by
      simpa [h0] using h (show dist (r, w) (0, q) < ρ by simp [Prod.dist_eq, hr, hw])⟩
  set δ := min (ρ / 3) (ρ / |u|)
  have hupos : 0 < |u| := abs_pos.2 hune
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hρ hupos)
  have hδ₁ : δ ≤ ρ / 3 := min_le_left _ _
  have hδ₂ : δ * |u| ≤ ρ := (le_div_iff₀ hupos).1 (min_le_right _ _)
  have hstart : ∀ t ∈ Icc 0 (2 * δ), ‖v (Φ t q) - 1‖ ≤ 1 / 10 := fun t ht =>
    (hεq _ (hρq t q (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by simp [hρ]))).1
  have hc0 : c 0 = 0 := by simp [c, h0]
  have hcre : ∀ t ∈ Icc 0 (2 * δ), 9 / 10 * t ≤ (c t).re := fun t ht => by
    have := abs_le.1 (displacement_bounds hcd hstart le_rfl ht.1 ht.2).1
    simp only [hc0, sub_zero] at this
    linarith
  -- the first return
  have hcont : Continuous fun t => ‖c t‖ :=
    continuous_iff_continuousAt.2 fun t => (hcd t).continuousAt.norm
  let R : Set ℝ := {t | δ ≤ t ∧ ‖c t‖ ≤ δ / 2}
  have hRne : R.Nonempty := by
    obtain ⟨A, hAM, hAc, hAne, hAi, hA⟩ := exists_invariant hc hadd hMk fun t _ => hMi t hq
    have hqA : q ∈ A := hmin A hAM hAc hAne hAi hq
    obtain ⟨_, ⟨t, ht, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.1 (hA δ hqA) (δ / 2 * |u|) (by positivity)
    refine ⟨t, ht, ?_⟩
    rw [hcn, div_le_iff₀ hupos, ← dist_eq_norm, dist_comm]
    exact hdist.le
  have hRc : IsClosed R :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hcont continuous_const)
  have hRb : BddBelow R := ⟨δ, fun t ht => ht.1⟩
  set T := sInf R
  obtain ⟨hTδ, hTle⟩ : T ∈ R := hRc.csInf_mem hRne hRb
  have hout : ∀ t, δ ≤ t → t < T → δ / 2 < ‖c t‖ := fun t h₁ h₂ => by
    by_contra hn
    exact (csInf_le hRb ⟨h₁, not_lt.1 hn⟩).not_gt h₂
  have hT : 2 * δ < T := by
    by_contra hn
    linarith [hcre T ⟨hδ.le.trans hTδ, not_lt.1 hn⟩, (Complex.re_le_norm (c T)).trans hTle]
  have hev : ∀ᶠ t in 𝓝[<] T, δ / 2 < ‖c t‖ := by
    filter_upwards [Ioo_mem_nhdsLT (show δ < T by linarith)] with t ht
    exact hout t ht.1.le ht.2
  have hTeq : ‖c T‖ = δ / 2 :=
    le_antisymm hTle (ge_of_tendsto (hcont.continuousWithinAt.tendsto (s := Iio T))
      (hev.mono fun _ => le_of_lt))
  have hback : (c T * conj (v (Φ T q))).re ≤ 0 := by
    have hdq := (hcd T).norm_sq
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Iio)).1
      (hdq.hasDerivWithinAt (s := Iio T))
    have hnp := le_of_tendsto hslope (b := 0) (by
      filter_upwards [hev, self_mem_nhdsWithin] with t ht htT
      rw [slope_def_field]
      refine div_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.2 (le_of_lt htT))
      nlinarith [hTeq])
    rw [Complex.inner] at hnp
    have e : (c T * conj (v (Φ T q))).re = (v (Φ T q) * conj (c T)).re := by
      simp [Complex.mul_re]
      ring
    linarith
  -- it contradicts the turning
  have hnear : dist (Φ T q) q < ρ := by
    rw [dist_eq_norm]
    have := hcn T
    rw [hTeq, eq_div_iff hupos.ne'] at this
    nlinarith
  refine false_of_almostClosed (c := c) (c' := fun t => v (Φ t q))
    (ℓ := fun t => α + τ (θ (Φ t q))) hδ hT.le hcd ?_ ?_ hc0 (by simp [h0, hv1]) ?_ ?_
    (fun t ht => hstart t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => ?_) ?_
    (fun s hs => by rw [hTeq]; exact hout s hs.1 (by linarith [hs.2])) hTle hback
  · exact continuous_const.add (τ.continuous.comp (hθ.comp
      (hc.comp (continuous_id.prodMk continuous_const))))
  · exact fun t => by simp only [Complex.exp_add, hα, hτe, v]
  · exact fun t _ => by
      simpa [c] using hτi _ (hup t)
  · intro s hs t ht hst
    by_contra hne
    wlog hlt : s < t generalizing s t
    · exact this ht hs hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hp : Φ (t - s) q = q := by
      have e : Φ s q = Φ t q := by
        have := congrArg (fun w => ‖w‖) (sub_eq_zero.2 hst)
        simp only [c, ← mul_sub, ← map_sub, norm_mul, hτn, norm_zero] at this
        simpa [hune, sub_eq_zero] using this
      rw [show t - s = -s + t by ring, hadd, ← e, ← hadd, neg_add_cancel, h0]
    have hzero : c (t - s) = 0 := by simp [c, hp]
    rcases le_or_gt δ (t - s) with hge | hlt'
    · rcases (show t - s ≤ T by linarith [hs.1, ht.2]).eq_or_lt with e | e
      · rw [e] at hzero
        rw [hzero, norm_zero] at hTeq
        linarith
      · have := hout _ hge e
        rw [hzero, norm_zero] at this
        linarith
    · have := hcre (t - s) ⟨by linarith, by linarith⟩
      rw [hzero, Complex.zero_re] at this
      linarith
  · refine (hεq _ ?_).1
    rw [show t = (t - T) + T by ring, hadd]
    exact hρq _ _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hnear
  · have hT' : ‖θ (Φ T q) - θ q‖ < 1 :=
      (hεq _ (by simpa [h0] using hρq 0 _ (by simpa using hρ) hnear)).2
    refine lt_of_le_of_lt ?_ hT'
    calc |(α + τ (θ (Φ T q))).im - (α + τ (θ (Φ 0 q))).im|
        = |(τ (θ (Φ T q) - θ q)).im| := by simp [h0]
      _ ≤ ‖θ (Φ T q) - θ q‖ := (Complex.abs_im_le_norm _).trans_eq (hτn _)

end Orbits

end BordismPresentation.PlaneSmale

end

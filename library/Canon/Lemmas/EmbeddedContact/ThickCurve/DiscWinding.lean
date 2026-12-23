/-
Winding numbers of sections of line bundles on discs across a complex line.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PolynomialWinding
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.EmbeddedContact.ThickCurve.Winding

/-!
# Winding numbers on discs across a complex line

Let the zeros of a section of a line bundle on a ball in `ℂ × ℂ` be near `ℂ × {0}`. Its winding
number on circles round this line is the number of zeros on discs across the line. It is the same
for small discs that are nearly complex lines.

## Main results

* `EmbeddedContact.exists_hasWinding_eq_integral`: the number of zeros on a disc.
* `EmbeddedContact.hasWinding_of_disc`: small discs.
-/

open Complex EmbeddedContact.Ends Metric Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- **The number of zeros** on a disc is a winding number. -/
theorem exists_hasWinding_eq_integral {U : Set (ℂ × ℂ)} (hU : IsOpen U) {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U)
    (hUb : ∀ x : ℂ, ‖x‖ ≤ 1 → (0, x) ∈ U) (h : ∀ x : ℂ, ‖x‖ = 1 → 3 / 4 ≤ ‖w (0, x)‖ ^ 2) :
    ∃ k : ℤ, HasWinding (fun t => w (0, exp (2 * Real.pi * t * I))) 1 k ∧
      ∫ x in ball 0 1, windingForm w A (0, x) ![(0, 1), (0, I)] = k := by
  have hD : ContDiff ℝ ∞ fun x : ℂ => ((0 : ℂ), x) := contDiff_const.prodMk contDiff_id
  have hD' (x : ℂ) : fderiv ℝ (fun x : ℂ => ((0 : ℂ), x)) x = .inr ℝ ℂ ℂ :=
    (ContinuousLinearMap.inr ℝ ℂ ℂ).fderiv
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_exp_eq_integral_windingForm hU hw hA hD
    (fun x hx => hUb x (mem_closedBall_zero_iff.1 hx)) h
  obtain ⟨k, hk⟩ := exists_int_eq_integral_windingForm hU hw hA hD
    (fun x hx => hUb x (mem_closedBall_zero_iff.1 hx)) h
  simp only [hD'] at h2 hk
  refine ⟨k, ⟨fun t h3 => ?_, fun t => (ψ (2 * Real.pi * t)).im / (2 * Real.pi), by fun_prop,
    fun t => ?_, ?_⟩, hk⟩
  · have h4 := h1 (2 * Real.pi * t)
    push_cast at h4
    exact exp_ne_zero _ (h4.symm.trans h3)
  · have h4 := h1 (2 * Real.pi * t)
    push_cast at h4
    beta_reduce
    rw [h4, norm_exp, ofReal_exp, ← exp_add]
    congr 1
    conv_lhs => rw [← re_add_im (ψ _)]
    have := Real.pi_ne_zero
    push_cast
    field_simp
  · have h3 := congrArg im h2
    rw [hk] at h3
    have := Real.pi_pos
    simp only [sub_im, mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im] at h3
    simp only [mul_one, mul_zero]
    field_simp
    linarith

/-- Winding numbers in a homotopy. -/
private theorem hasWinding_of_homotopy {X : Type} [TopologicalSpace X] {f : X → ℂ} {B : Set X}
    (hf : ContinuousOn f B) (h0 : ∀ x ∈ B, f x ≠ 0) {H : ℝ × ℝ → X}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ)) (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H (s, t) ∈ B)
    (hp : ∀ s t, H (s, t + 1) = H (s, t)) {k : ℤ} (h : HasWinding (fun t => f (H (0, t))) 1 k) :
    HasWinding (fun t => f (H (1, t))) 1 k :=
  HasWinding.of_isPreconnected isPreconnected_Icc (F := f ∘ H) (hf.comp hH fun _ hp => hB _ hp.1 _)
    (fun s hs t => h0 _ (hB s hs t)) one_pos (fun s _ t => congrArg f (hp s t))
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h

/-- **Small discs** that are nearly complex lines have the same number of zeros. -/
theorem hasWinding_of_disc {w w' : ℂ × ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 1))
    (hw' : ContinuousOn w' (closedBall 0 1)) {δ : ℝ}
    (h0 : ∀ p ∈ closedBall (0 : ℂ × ℂ) 1, δ ≤ ‖p.2‖ → w p ≠ 0 ∧ w' p ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδε : δ ≤ ε) {c : ℂ} (hc : c ≠ 0) (hcε : ‖c‖ * ε ≤ 1) (hcδ : 2 * δ ≤ ‖c‖ * ε)
    {g : ℂ → ℂ × ℂ} {m : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 ε))
    (hm : ContinuousOn m (closedBall 0 ε)) (h : ∀ x ∈ closedBall (0 : ℂ) ε, g x ∈ closedBall 0 1 ∧
      2 * ‖(g x).2 - c * x‖ ≤ ‖c‖ * ‖x‖ ∧ m x ≠ 0 ∧ w' (0, x) = m x * w (g x)) {k : ℤ}
    (hk : HasWinding (fun t => w (0, exp (2 * Real.pi * t * I))) 1 k) :
    HasWinding (fun t => w' (0, exp (2 * Real.pi * t * I))) 1 k := by
  set E : ℝ → ℂ := fun t => exp (2 * Real.pi * t * I) with hE
  have hEc : Continuous E := by fun_prop
  have hE1 (t : ℝ) : ‖E t‖ = 1 := by
    have h1 := norm_exp_ofReal_mul_I (2 * Real.pi * t)
    push_cast at h1
    exact h1
  have hEp (t : ℝ) : E (t + 1) = E t := by
    simp only [hE]
    push_cast
    rw [mul_add, add_mul, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hcε0 : 0 < ‖c‖ * ε := by positivity
  have hε' (t : ℝ) : ε * E t ∈ closedBall (0 : ℂ) ε := by
    simp [hE1, abs_of_pos hε]
  have hb {x : ℂ} (hx : ‖x‖ ≤ 1) : ((0 : ℂ), x) ∈ closedBall (0 : ℂ × ℂ) 1 := by simpa using hx
  let B := {p ∈ closedBall (0 : ℂ × ℂ) 1 | δ ≤ ‖p.2‖}
  have hB : B ⊆ closedBall 0 1 := fun p hp => hp.1
  -- smaller circles
  have h1 : HasWinding (fun t => w (0, c * (ε * E t))) 1 k := by
    have h2 := hasWinding_of_homotopy (hw.mono hB) (fun p hp => (h0 p hp.1 hp.2).1)
      (H := fun p => (0, exp (p.1 * log (c * ε)) * E p.2)) (by fun_prop) (fun s hs t => ?_)
      (fun s t => by simp only [hEp]) (k := k) (by simpa using hk)
    · have h3 : exp (log (c * ε)) = c * ε :=
        exp_log (mul_ne_zero hc (ofReal_ne_zero.2 hε.ne'))
      simpa [h3, mul_assoc] using h2
    · have h3 : ‖exp (s * log (c * ε)) * E t‖ = Real.exp (s * Real.log (‖c‖ * ε)) := by
        rw [norm_mul, hE1, mul_one, norm_exp, re_ofReal_mul, log_re, norm_mul, norm_real,
          Real.norm_of_nonneg hε.le]
      have h4 := Real.log_nonpos hcε0.le hcε
      have h5 := Real.exp_le_exp.2 (le_mul_of_le_one_left h4 hs.2)
      rw [Real.exp_log hcε0] at h5
      refine ⟨hb (h3.trans_le (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs.1 h4))), ?_⟩
      change δ ≤ ‖exp (s * log (c * ε)) * E t‖
      linarith
  -- discs
  have h2 : HasWinding (fun t => w (g (ε * E t))) 1 k := by
    have h3 := hasWinding_of_homotopy (hw.mono hB) (fun p hp => (h0 p hp.1 hp.2).1)
      (H := fun p => (1 - p.1) • (0, c * (ε * E p.2)) + p.1 • g (ε * E p.2)) ?_ (fun s hs t => ?_)
      (fun s t => by simp only [hEp]) (k := k) (by simpa using h1)
    · simpa using h3
    · refine ContinuousOn.add (by fun_prop) (continuousOn_fst.smul (hg.comp (by fun_prop) ?_))
      exact fun p _ => hε' p.2
    · obtain ⟨h3, h4, -⟩ := h _ (hε' t)
      have h5 : ‖ε * E t‖ = ε := by
        rw [norm_mul, hE1, mul_one, norm_real, Real.norm_of_nonneg hε.le]
      rw [h5] at h4
      refine ⟨convex_closedBall _ _ (hb (by rwa [norm_mul, h5])) h3 (sub_nonneg.2 hs.2) hs.1
        (by ring), ?_⟩
      have h6 : ((1 - s) • ((0 : ℂ), c * (ε * E t)) + s • g (ε * E t)).2 =
          c * (ε * E t) + s • ((g (ε * E t)).2 - c * (ε * E t)) := by
        simp only [Prod.snd_add, Prod.smul_snd]
        module
      have h7 := norm_sub_le_norm_add (c * (ε * E t)) (s • ((g (ε * E t)).2 - c * (ε * E t)))
      rw [norm_smul, Real.norm_of_nonneg hs.1, norm_mul, h5] at h7
      change δ ≤ ‖((1 - s) • ((0 : ℂ), c * (ε * E t)) + s • g (ε * E t)).2‖
      rw [h6]
      nlinarith [norm_nonneg ((g (ε * E t)).2 - c * (ε * E t)), hs.2]
  have h3 : HasWinding (fun t => m (ε * E t)) 1 0 := by
    have h4 := hasWinding_of_homotopy hm (fun x hx => (h x hx).2.2.1)
      (H := fun p => p.1 * (ε * E p.2)) (by fun_prop) (fun s hs t => ?_)
      (fun s t => by simp only [hEp]) (k := 0) ?_
    · simpa using h4
    · rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_zero_iff.1 (hε' t))
    · have h4 := hasWinding_exp (T := 1) (φ := fun _ => log (m 0)) continuous_const rfl
      simpa [exp_log (h 0 (mem_closedBall_self hε.le)).2.2.1] using h4
  have h4 : HasWinding (fun t => w' (0, ε * E t)) 1 k := by
    have h5 := h3.mul h2
    rw [zero_add] at h5
    simpa only [← (h _ (hε' _)).2.2.2] using h5
  have h5 := hasWinding_of_homotopy (hw'.mono hB) (fun p hp => (h0 p hp.1 hp.2).2)
    (H := fun p => (0, ((1 - p.1) * ε + p.1) * E p.2)) (by fun_prop) (fun s hs t => ?_)
    (fun s t => by simp only [hEp]) (k := k) (by simpa using h4)
  · simpa using h5
  · have h6 : ‖((1 - s) * ε + s) * E t‖ = (1 - s) * ε + s := by
      rw [norm_mul, hE1, mul_one]
      have h7 : 0 ≤ (1 - s) * ε + s := by nlinarith [hs.1, hs.2]
      exact_mod_cast Real.norm_of_nonneg h7
    refine ⟨hb (by rw [h6]; nlinarith [hs.1, hs.2]), ?_⟩
    change δ ≤ ‖((1 - s) * ε + s) * E t‖
    rw [h6]
    nlinarith [hs.1, hs.2]

end EmbeddedContact

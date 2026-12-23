import Canon.Lemmas.Braid.Homological.Conf.Branch
import Canon.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The figure eight around two punctures against the rays below them

The curve `θ ↦ m + w sin 2πθ - i h sin 4πθ` of period one is a figure eight with node `m`: from
the node it runs to the right below the axis, round the right lobe counterclockwise, and round
the left lobe clockwise.  Below the axis it meets each vertical line between `m - w` and `m + w`
other than that through `m` exactly once, moving right in the right lobe and left in the left
one.  Along it a continuous logarithm of the difference with a point of the axis in the right
lobe exceeds the branch cut upwards by a full turn once the right lobe has been run round.

## Main definitions and results

* `Braid.Lemniscate.curve`: the curve; `Braid.Lemniscate.crossing`: the time of a crossing below
  the axis; `Braid.Lemniscate.re_eq_and_im_neg_iff`: there is no other.
* `Braid.Lemniscate.sign_re_curve_sub`: the direction at a crossing.
* `Braid.Lemniscate.log_eq_lowerLog_of_right`, `Braid.Lemniscate.log_eq_lowerLog_of_left`: the
  logarithms at the crossings.
-/

open Real Filter Topology Set

namespace Braid.Lemniscate

/-- The figure eight with node `m`, half width `w` and height `h`, of period one. -/
noncomputable def curve (m w h θ : ℝ) : ℂ :=
  ⟨m + w * Real.sin (2 * π * θ), -(h * Real.sin (4 * π * θ))⟩

/-- The time at which the curve is below the axis at the fraction `c` of the half width. -/
noncomputable def crossing (c : ℝ) : ℝ :=
  (if c < 0 then 1 / 2 else 0) + Real.arcsin |c| / (2 * π)

variable {m w h : ℝ}

/-- The real part of the curve. -/
theorem re_curve (θ : ℝ) : (curve m w h θ).re = m + w * Real.sin (2 * π * θ) :=
  rfl

/-- The imaginary part of the curve, with the factors of the double angle. -/
theorem im_curve (θ : ℝ) :
    (curve m w h θ).im = -(2 * h * (Real.sin (2 * π * θ) * Real.cos (2 * π * θ))) := by
  show -(h * Real.sin (4 * π * θ)) = _
  rw [show 4 * π * θ = 2 * (2 * π * θ) by ring, Real.sin_two_mul]
  ring

/-- The curve is continuous. -/
theorem continuous_curve : Continuous (curve m w h) := by
  have e : curve m w h = fun θ => ((m + w * Real.sin (2 * π * θ) : ℝ) : ℂ) +
      ((-(h * Real.sin (4 * π * θ)) : ℝ) : ℂ) * Complex.I := by
    funext θ
    exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  fun_prop

/-- The curve has period one. -/
theorem curve_periodic : Function.Periodic (curve m w h) 1 := fun θ => by
  apply Complex.ext
  · show m + w * Real.sin (2 * π * (θ + 1)) = m + w * Real.sin (2 * π * θ)
    rw [show 2 * π * (θ + 1) = 2 * π * θ + 2 * π by ring, Real.sin_add_two_pi]
  · show -(h * Real.sin (4 * π * (θ + 1))) = -(h * Real.sin (4 * π * θ))
    rw [show 4 * π * (θ + 1) = 4 * π * θ + 2 * π + 2 * π by ring, Real.sin_add_two_pi,
      Real.sin_add_two_pi]

/-- The curve stays within the half width of the node. -/
theorem abs_re_curve_sub_le (hw : 0 ≤ w) (θ : ℝ) : |(curve m w h θ).re - m| ≤ w := by
  rw [re_curve, add_sub_cancel_left, abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (Real.abs_sin_le_one _)

/-- On the axis the curve is only at the node and at the two ends. -/
theorem eq_zero_or_abs_eq_of_im_eq_zero (hw : 0 ≤ w) (hh : h ≠ 0) {θ : ℝ}
    (h0 : (curve m w h θ).im = 0) :
    (curve m w h θ).re = m ∨ |(curve m w h θ).re - m| = w := by
  rw [im_curve, neg_eq_zero] at h0
  rw [re_curve]
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact absurd h0 (mul_ne_zero two_ne_zero hh)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · simp [h0]
  · refine Or.inr ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hw,
      (sq_eq_sq_iff_abs_eq_abs _ 1).1 (by rw [Real.sin_sq, h0]; ring), abs_one, mul_one]

/-- The sine and the cosine at a crossing. -/
theorem sin_crossing {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    Real.sin (2 * π * crossing c) = c ∧
      Real.cos (2 * π * crossing c) = (if c < 0 then -1 else 1) * √(1 - c ^ 2) := by
  have habs : |c| ≤ 1 := abs_le.2 ⟨hc.1.le, hc.2.le⟩
  have e : 2 * π * crossing c = (if c < 0 then π else 0) + Real.arcsin |c| := by
    rw [crossing, mul_add, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
    split_ifs <;> ring
  rw [e]
  split_ifs with h0
  · rw [add_comm, Real.sin_add_pi, Real.cos_add_pi, Real.sin_arcsin (by linarith [abs_nonneg c])
      habs, Real.cos_arcsin, abs_of_neg h0]
    simp
  · rw [zero_add, Real.sin_arcsin (by linarith [abs_nonneg c]) habs, Real.cos_arcsin,
      abs_of_nonneg (not_lt.1 h0)]
    simp

/-- The crossings lie in the first halves of the two lobes. -/
theorem crossing_mem {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) (h0 : c ≠ 0) :
    crossing c ∈ if c < 0 then Ioo (1 / 2 : ℝ) (3 / 4) else Ioo (0 : ℝ) (1 / 4) := by
  have h1 : 0 < Real.arcsin |c| := Real.arcsin_pos.2 (abs_pos.2 h0)
  have h2 : Real.arcsin |c| < π / 2 := Real.arcsin_lt_pi_div_two.2 (abs_lt.2 ⟨hc.1, hc.2⟩)
  have h3 : Real.arcsin |c| / (2 * π) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h4 : 0 < Real.arcsin |c| / (2 * π) := by positivity
  unfold crossing
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- **The crossings below the axis.**  The curve is below the axis with real part `m + w c` only
at the time `crossing c`, up to the period. -/
theorem re_eq_and_im_neg_iff (hw : 0 < w) (hh : 0 < h) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (h0 : c ≠ 0) (θ : ℝ) :
    ((curve m w h θ).re = m + w * c ∧ (curve m w h θ).im < 0) ↔
      ∃ k : ℤ, θ = crossing c + k := by
  obtain ⟨hs, hcos⟩ := sin_crossing hc
  have hr : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith [hc.1, hc.2])
  constructor
  · rintro ⟨hre, him⟩
    rw [re_curve, add_right_inj, mul_right_inj' hw.ne'] at hre
    rw [im_curve, neg_neg_iff_pos, hre] at him
    have hcp : 0 < c * Real.cos (2 * π * θ) := (mul_pos_iff_of_pos_left (by positivity)).1 him
    have hsq : Real.cos (2 * π * θ) = (if c < 0 then -1 else 1) * √(1 - c ^ 2) := by
      have habs : |Real.cos (2 * π * θ)| = √(1 - c ^ 2) := by
        rw [← hre, ← Real.cos_sq', Real.sqrt_sq_eq_abs]
      rw [← habs]
      split_ifs with hneg
      · rw [abs_of_neg (neg_of_mul_pos_right hcp hneg.le)]
        ring
      · rw [abs_of_pos (pos_of_mul_pos_right hcp (not_lt.1 hneg)), one_mul]
    have hA := Real.Angle.cos_sin_inj (θ := 2 * π * θ) (ψ := 2 * π * crossing c)
      (hsq.trans hcos.symm) (hre.trans hs.symm)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
    refine ⟨k, ?_⟩
    have hp := Real.pi_pos
    nlinarith
  · rintro ⟨k, rfl⟩
    have hper := curve_periodic (m := m) (w := w) (h := h) |>.int_mul k (crossing c)
    rw [mul_one] at hper
    rw [hper]
    refine ⟨by rw [re_curve, hs], ?_⟩
    rw [im_curve, hs, hcos, neg_neg_iff_pos]
    split_ifs with hneg
    · nlinarith [mul_pos (neg_pos.2 hneg) hr]
    · nlinarith [mul_pos (lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm h0)) hr]

/-- **The direction at a crossing**: to the right in the right lobe, to the left in the left. -/
theorem sign_re_curve_sub (hw : 0 < w) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) (h0 : c ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < (if c < 0 then -1 else 1) * t *
      ((curve m w h (crossing c + t)).re - (m + w * c)) := by
  obtain ⟨hs, -⟩ := sin_crossing hc
  have hmem := crossing_mem hc h0
  have hp := Real.pi_pos
  let I : Set ℝ := if c < 0 then Ioo (1 / 2 : ℝ) (3 / 4) else Ioo (0 : ℝ) (1 / 4)
  have hI : IsOpen I := by
    show IsOpen (if c < 0 then Ioo (1 / 2 : ℝ) (3 / 4) else Ioo (0 : ℝ) (1 / 4))
    split_ifs <;> exact isOpen_Ioo
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), crossing c + t ∈ I :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (hI.mem_nhds (by show crossing c + 0 ∈ I; rwa [add_zero]))
  filter_upwards [hev] with t ht htne
  rw [re_curve, show m + w * Real.sin (2 * π * (crossing c + t)) - (m + w * c) =
    w * (Real.sin (2 * π * (crossing c + t)) - c) by ring]
  have key : ∀ u v : ℝ, u < v → u ∈ I → v ∈ I →
      0 < (if c < 0 then -1 else 1) * (Real.sin (2 * π * v) - Real.sin (2 * π * u)) := by
    intro u v huv hu hv
    simp only [I] at hu hv
    split_ifs at hu hv ⊢ with hneg
    · have h1 : Real.sin (2 * π * u - π) < Real.sin (2 * π * v - π) :=
        Real.strictMonoOn_sin ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
          ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩ (by nlinarith)
      rw [Real.sin_sub_pi, Real.sin_sub_pi] at h1
      linarith
    · have h1 : Real.sin (2 * π * u) < Real.sin (2 * π * v) :=
        Real.strictMonoOn_sin ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
          ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩ (by nlinarith)
      linarith
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · have h1 := key _ _ (by linarith : crossing c + t < crossing c) ht hmem
    rw [hs] at h1
    nlinarith [mul_pos (mul_pos hw (neg_pos.2 hlt)) h1]
  · have h1 := key _ _ (by linarith : crossing c < crossing c + t) hmem ht
    rw [hs] at h1
    nlinarith [mul_pos (mul_pos hw hgt) h1]

/-- Two continuous logarithms of one function differ by a constant on a connected set. -/
theorem sub_eq_sub_of_exp_eq {L B : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hL : ContinuousOn L (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (he : ∀ θ ∈ Icc a b, Complex.exp (L θ) = Complex.exp (B θ)) :
    L b - B b = L a - B a := by
  let S := Icc a b
  have hS : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  exact Complex.eq_of_continuous_of_forall_exists_int_mul
    (g := fun x : S => L x - B x) ((hL.domRestrict).sub hB.domRestrict)
    (fun x => by
      rw [← Complex.exp_eq_one_iff, Complex.exp_sub, he x x.2, div_self (Complex.exp_ne_zero _)])
    ⟨b, right_mem_Icc.2 hab⟩ ⟨a, left_mem_Icc.2 hab⟩

variable {p : ℝ} {L : ℝ → ℂ} (hw : 0 < w) (hh : 0 < h) (hL : Continuous L)
  (hexp : ∀ θ, Complex.exp (L θ) = curve m w h θ - p)
  (hL0 : L 0 = LKCover.lowerLog ((m - p : ℝ) : ℂ))

/-- The curve avoids the points of the axis other than the node and the two ends. -/
theorem curve_sub_ne_zero (hw : 0 < w) (hh : 0 < h) (hp : p ≠ m) (hp' : |p - m| ≠ w) (θ : ℝ) :
    curve m w h θ - p ≠ 0 := by
  intro e
  rw [sub_eq_zero] at e
  rcases eq_zero_or_abs_eq_of_im_eq_zero hw.le hh.ne' (θ := θ) (by rw [e]; simp) with h1 | h1 <;>
    rw [e, Complex.ofReal_re] at h1
  exacts [hp h1, hp' h1]

/-- The node is where the curve starts. -/
theorem curve_zero : curve m w h 0 = m := by
  apply Complex.ext <;> simp [curve]

include hw hh hL hexp hL0

omit hL0 in
/-- On a stretch of the first three quarters on which the curve is not above the point, the
logarithm follows the branch cut upwards. -/
theorem log_sub_lowerLog_eq {a b : ℝ} (hab : a ≤ b) (hp : p ≠ m) (hp' : |p - m| ≠ w)
    (hcut : ∀ θ ∈ Icc a b, (curve m w h θ).re = p → (curve m w h θ).im < 0) :
    L b - LKCover.lowerLog (curve m w h b - p) = L a - LKCover.lowerLog (curve m w h a - p) := by
  refine sub_eq_sub_of_exp_eq (B := fun θ => LKCover.lowerLog (curve m w h θ - p)) hab
    hL.continuousOn (fun θ hθ => ?_) fun θ _ => ?_
  · refine ((LKCover.continuousAt_lowerLog ?_).comp
      ((continuous_curve.sub continuous_const).continuousAt)).continuousWithinAt
    rintro ⟨h1, h2⟩
    simp only [Pi.sub_apply, Complex.sub_re, Complex.ofReal_re, sub_eq_zero] at h1
    simp only [Pi.sub_apply, Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    exact (hcut θ hθ h1).not_ge h2
  · rw [hexp, LKCover.exp_lowerLog (curve_sub_ne_zero hw hh hp hp' θ)]

omit hw hh hL hexp hL0 in
/-- The signs of sine and cosine on the first three quarters. -/
theorem im_curve_neg_or (hh : 0 < h) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 4)) :
    (θ ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ 0 < Real.sin (2 * π * θ)) ∨
      (curve m w h θ).im < 0 ∨ θ = 0 ∨ θ = 1 / 4 ∨ θ = 1 / 2 ∨ θ = 3 / 4 := by
  have hp := Real.pi_pos
  rcases lt_trichotomy θ (1 / 4) with h1 | h1 | h1
  · rcases eq_or_lt_of_le hθ.1 with h2 | h2
    · exact Or.inr (Or.inr (Or.inl h2.symm))
    · refine Or.inr (Or.inl ?_)
      rw [im_curve, neg_neg_iff_pos]
      exact mul_pos (by positivity) (mul_pos
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
        (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  rcases lt_trichotomy θ (1 / 2) with h2 | h2 | h2
  · exact Or.inl ⟨⟨h1, h2⟩, Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  rcases eq_or_lt_of_le hθ.2 with h3 | h3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
  · refine Or.inr (Or.inl ?_)
    rw [im_curve, neg_neg_iff_pos]
    have hs : Real.sin (2 * π * θ) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * θ - π) (by nlinarith) (by nlinarith)
      rw [Real.sin_sub_pi] at this
      linarith
    have hc : Real.cos (2 * π * θ) < 0 := by
      have := Real.cos_pos_of_mem_Ioo (x := 2 * π * θ - π) ⟨by nlinarith, by nlinarith⟩
      rw [Real.cos_sub_pi] at this
      linarith
    exact mul_pos (by positivity) (mul_pos_of_neg_of_neg hs hc)

omit hw hh hL hexp hL0 in
/-- Where the curve is at a point of the axis strictly inside a lobe it is below the axis, except
on the upper arc of the right lobe. -/
theorem im_neg_of_re_eq (hh : 0 < h) (hp : p ≠ m) (hp' : |p - m| ≠ w) (hw : 0 < w) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 4)) (hre : (curve m w h θ).re = p) :
    (curve m w h θ).im < 0 ∨ (θ ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ m < p ∧ p < m + w) := by
  rcases im_curve_neg_or (m := m) (w := w) hh hθ with ⟨h1, h2⟩ | h1 | h1
  · refine Or.inr ⟨h1, ?_, ?_⟩
    · rw [← hre, re_curve]
      nlinarith
    · have h3 := abs_re_curve_sub_le (m := m) (h := h) hw.le θ
      rw [hre] at h3
      have := lt_of_le_of_ne h3 hp'
      linarith [(abs_lt.1 this).2]
  · exact Or.inl h1
  · exfalso
    rw [re_curve] at hre
    rcases h1 with rfl | rfl | rfl | rfl
    · simp at hre
      exact hp hre.symm
    · rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, mul_one] at hre
      exact hp' (by rw [← hre, add_sub_cancel_left, abs_of_pos hw])
    · rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi, mul_zero, add_zero] at hre
      exact hp hre.symm
    · rw [show 2 * π * (3 / 4 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two,
        mul_neg_one] at hre
      exact hp' (by rw [← hre, add_sub_cancel_left, abs_neg, abs_of_pos hw])

/-- **Logarithms in the first half of the right lobe**: the branch cut upwards. -/
theorem log_eq_lowerLog_of_right (hp : p ≠ m) (hp' : |p - m| ≠ w) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (1 / 4)) : L θ = LKCover.lowerLog (curve m w h θ - p) := by
  have h1 := log_sub_lowerLog_eq hw hh hL hexp hθ.1 hp hp' fun s hs hre => by
    rcases im_neg_of_re_eq hh hp hp' hw ⟨hs.1, by linarith [hs.2, hθ.2]⟩ hre with h | ⟨h, -⟩
    · exact h
    · linarith [hs.2, hθ.2, h.1]
  rw [hL0, curve_zero, ← Complex.ofReal_sub, sub_self] at h1
  exact sub_eq_zero.1 h1

/-- **Logarithms in the first half of the left lobe**: a full turn more for the points in the
right lobe, none for the others. -/
theorem log_eq_lowerLog_of_left (hp : p ≠ m) (hp' : |p - m| ≠ w) {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    L θ = LKCover.lowerLog (curve m w h θ - p) +
      (if m < p ∧ p < m + w then 1 else 0) * (2 * π * Complex.I) := by
  split_ifs with hin
  · -- up to the right end, round the upper arc, then in the left lobe
    have hq := log_eq_lowerLog_of_right hw hh hL hexp hL0 hp hp' (θ := 1 / 4)
      ⟨by norm_num, le_rfl⟩
    have hup : L (1 / 2) - LKCover.upperLog (curve m w h (1 / 2) - p) =
        L (1 / 4) - LKCover.upperLog (curve m w h (1 / 4) - p) := by
      refine sub_eq_sub_of_exp_eq (B := fun θ => LKCover.upperLog (curve m w h θ - p))
        (a := 1 / 4) (b := 1 / 2) (by norm_num) hL.continuousOn (fun s hs => ?_) fun s _ => ?_
      · refine ((LKCover.continuousAt_upperLog ?_).comp
          ((continuous_curve.sub continuous_const).continuousAt)).continuousWithinAt
        rintro ⟨h1, h2⟩
        simp only [Pi.sub_apply, Complex.sub_re, Complex.ofReal_re, sub_eq_zero] at h1
        simp only [Pi.sub_apply, Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
        have hp4 := Real.pi_pos
        have hsin : 0 ≤ Real.sin (2 * π * s) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1]) (by nlinarith [hs.2])
        have hcos : Real.cos (2 * π * s) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [hs.1]) (by nlinarith [hs.2])
        rw [im_curve] at h2
        have h3 : Real.sin (2 * π * s) * Real.cos (2 * π * s) = 0 := le_antisymm
          (mul_nonpos_of_nonneg_of_nonpos hsin hcos) (by nlinarith)
        have him : (curve m w h s).im = 0 := by rw [im_curve, h3]; ring
        rcases eq_zero_or_abs_eq_of_im_eq_zero hw.le hh.ne' him with h4 | h4 <;> rw [h1] at h4
        exacts [hp h4, hp' h4]
      · rw [hexp, LKCover.exp_upperLog (curve_sub_ne_zero hw hh hp hp' s)]
    have hlow := log_sub_lowerLog_eq hw hh hL hexp hθ.1 hp hp' fun s hs hre => by
      rcases im_neg_of_re_eq hh hp hp' hw ⟨by linarith [hs.1], by linarith [hs.2, hθ.2]⟩ hre
        with h | ⟨h, -⟩
      · exact h
      · linarith [hs.1, h.2]
    have e4 : (curve m w h (1 / 4) - p).re = m + w - p := by
      rw [Complex.sub_re, re_curve, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring,
        Real.sin_pi_div_two, mul_one, Complex.ofReal_re]
    have e2 : (curve m w h (1 / 2) - p).re = m - p := by
      rw [Complex.sub_re, re_curve, show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi, mul_zero,
        add_zero, Complex.ofReal_re]
    rw [LKCover.upperLog_eq_lowerLog (w := curve m w h (1 / 4) - p)
        (Or.inl (by rw [e4]; linarith [hin.2])), hq, sub_self,
      LKCover.upperLog_eq_lowerLog_add (Or.inl (by rw [e2]; linarith [hin.1]))] at hup
    linear_combination hlow + hup
  · have h1 := log_sub_lowerLog_eq hw hh hL hexp (by linarith [hθ.1] : (0 : ℝ) ≤ θ) hp hp'
      fun s hs hre => by
        rcases im_neg_of_re_eq hh hp hp' hw ⟨hs.1, by linarith [hs.2, hθ.2]⟩ hre
          with h | ⟨-, h⟩
        · exact h
        · exact absurd h hin
    rw [hL0, curve_zero, ← Complex.ofReal_sub, sub_self, sub_eq_zero] at h1
    rw [h1]
    ring

end Braid.Lemniscate

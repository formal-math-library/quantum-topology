/-
Bands at round pieces and orientation.
-/
import Canon.Lemmas.Clasper.RoundPiece.Cut

/-!
# Bands at round pieces and orientation

A band attached to the unit disc preserves orientation, or it does so after a reflection along its
middle line.

## Main results

* `Clasper.exists_isBandGerm`
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace Clasper

variable {f : ℂ → ℂ}

/-- A local diffeomorphism which carries one side of a line into the closed unit disc and the other
side to the points outside it carries the line to the unit circle. -/
theorem eventually_sign_norm_sub_one {z : ℂ} (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z)
    (hside : ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ 1 ↔ w.re ≤ 2) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ SignType.sign (‖f w‖ - 1) = SignType.sign (w.re - 2) := by
  obtain ⟨Φ, hΦ, he⟩ := hf
  filter_upwards [Φ.open_source.mem_nhds hΦ, eventually_eventually_nhds.2 hside] with w hw hs
  have hfw : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f w := ⟨Φ, hw, he⟩
  refine ⟨hfw.contMDiffAt.contDiffAt, ?_⟩
  rcases lt_trichotomy w.re 2 with h | h | h
  · rw [sign_neg (sub_neg.2 h), sign_neg]
    obtain ⟨O, hO, hOo, hwO⟩ := _root_.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds hw)
      (hs.and ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds h)))
    have h1 : f '' O ⊆ interior (closedBall 0 1) := interior_maximal (by
      rintro _ ⟨v, hv, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hO hv).2.1.2 (le_of_lt (hO hv).2.2)))
      (isOpen_image_of_isLocalDiffeomorphAt hOo fun v hv => ⟨Φ, (hO hv).1, he⟩)
    rw [interior_closedBall _ one_ne_zero] at h1
    exact sub_neg.2 (mem_ball_zero_iff.1 (h1 (mem_image_of_mem f hwO)))
  · rw [h, sub_self, sign_zero, sign_eq_zero_iff, sub_eq_zero]
    refine le_antisymm (hs.self_of_nhds.2 h.le) (not_lt.1 fun h1 => ?_)
    have hl : Tendsto (fun t : ℝ => w + t) (𝓝[>] 0) (𝓝 w) := by
      have hc : Continuous fun t : ℝ => w + t := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h2, h3⟩, ht⟩ := ((hl.eventually (hs.and
      (hfw.contMDiffAt.continuousAt.norm.eventually (gt_mem_nhds h1)))).and
        self_mem_nhdsWithin).exists
    have h4 := h2.1 (le_of_lt h3)
    rw [Complex.add_re, Complex.ofReal_re, h] at h4
    exact absurd (mem_Ioi.1 ht) (by linarith)
  · rw [sign_pos (sub_pos.2 h), sign_pos]
    exact sub_pos.2 (not_le.1 fun h' => h.not_ge (hs.self_of_nhds.1 h'))

/-- **Orientation of a band.** -/
theorem exists_isBandGerm (hf : ∀ z ∈ endChord, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z)
    (hside : ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ 1 ↔ w.re ≤ 2) :
    ∃ s : Bool, IsBandGerm fun z => f (cond s (starRingEnd ℂ z) z) := by
  have hev := fun z hz => eventually_sign_norm_sub_one (hf z hz) (hside z hz)
  have hne : ∀ z ∈ endChord, (fderiv ℝ f z).det ≠ 0 := fun z hz => by
    let e : ℂ ≃L[ℝ] ℂ := (hf z hz).mfderivToContinuousLinearEquiv (by simp)
    have h : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f z := mfderiv_eq_fderiv
    rw [← h]
    exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hc : ContinuousOn (fun z => (fderiv ℝ f z).det) endChord := fun z hz =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hev z hz).self_of_nhds.1.continuousAt_fderiv (by simp))).continuousWithinAt
  have h2 : (2 : ℂ) ∈ endChord := ⟨rfl, by norm_num⟩
  have hsign : ∀ z ∈ endChord, ∀ w ∈ endChord, (fderiv ℝ f z).det < 0 → (fderiv ℝ f w).det < 0 :=
    fun z hz w hw h => by
      by_contra h'
      obtain ⟨v, hv, hv0⟩ := convex_endChord.isPreconnected.intermediate_value hz hw hc
        ⟨h.le, not_lt.1 h'⟩
      exact hne v hv hv0
  rcases lt_or_gt_of_ne (hne 2 h2) with h | h
  · have hconj : ∀ z ∈ endChord, starRingEnd ℂ z ∈ endChord := fun z hz =>
      ⟨hz.1, by simpa using hz.2⟩
    refine ⟨true, fun z hz => ?_, fun z hz => ?_⟩
    · filter_upwards [Complex.conjCLE.continuous.continuousAt.eventually (hev _ (hconj z hz))]
        with w hw
      exact ⟨hw.1.comp w Complex.conjCLE.contDiff.contDiffAt, by simpa using hw.2⟩
    · have h1 : HasFDerivAt (fun z => f (starRingEnd ℂ z)) ((fderiv ℝ f (starRingEnd ℂ z)).comp
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
        ((hev _ (hconj z hz)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp z
          Complex.conjCLE.hasFDerivAt
      show 0 < (fderiv ℝ (fun z => f (starRingEnd ℂ z)) z).det
      rw [h1.fderiv]
      refine lt_of_lt_of_eq (mul_pos_of_neg_of_neg (hsign 2 h2 _ (hconj z hz) h)
        (show (-1 : ℝ) < 0 by norm_num)) ?_
      rw [← Complex.det_conjAe]
      exact (LinearMap.det_comp _ _).symm
  · refine ⟨false, hev, fun z hz => ?_⟩
    exact lt_of_le_of_ne (not_lt.1 fun h' => (hsign z hz 2 h2 h').not_gt h) (hne z hz).symm

end Clasper

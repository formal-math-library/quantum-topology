/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Stage
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Closing the gauges by degrees

Off the slits the opening moves points along one direction only, upwards above a slit and
downwards below it, so it can be mixed with the identity in any proportion.  Off the holes the
squeeze scales the offsets from the centres by a factor that keeps their distances in order, so it
can be mixed with the identity as well.  At every stage these are injective immersions that keep
the centres free.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.OffSlits`: off all closed slits.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.pushMix`: the opening in a proportion.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.squeezeAt`: the squeeze at given centres in a
  proportion.

## Main results

* `pushMix_injective`, `bijective_fderiv_pushMix`, `squeezeAt_injOn`, `bijective_fderiv_squeezeAt`.
* `squeeze_turnInv`: the squeeze at the slots carried along a braid.
-/

open Set Filter Function Topology
open Complex (I)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (IsCentres frame opened rise chord push slitDir centres)

variable {n : ℕ} {c : Fin n → ℂ} {z : ℂ} {k : Fin n}

/-- A map of the plane with non-zero Jacobian has bijective differential. -/
theorem bijective_of_det_ne_zero {D : ℂ →L[ℝ] ℂ} (h : D.det ≠ 0) : Bijective D :=
  (D.toContinuousLinearEquivOfDetNeZero h).bijective

/-- An injective map of the plane is bijective. -/
theorem bijective_of_kernel {D : ℂ →L[ℝ] ℂ} (h : ∀ v, D v = 0 → v = 0) : Bijective D :=
  have hinj : Injective (D : ℂ →ₗ[ℝ] ℂ) := (injective_iff_map_eq_zero _).2 h
  ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

theorem other_far (hc : IsCentres c) (hz : ‖z - c k‖ ≤ 1 / 10) {j : Fin n} (hj : j ≠ k) :
    1 / 10 < ‖z - c j‖ := by
  have := norm_sub_le_norm_sub_add_norm_sub (c j) z (c k)
  rw [norm_sub_rev (c j) z] at this
  linarith [hc.apart j k hj]

theorem isOpen_far (c : Fin n → ℂ) : IsOpen {z : ℂ | ∀ k, 1 / 10 < ‖z - c k‖} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)

/-! ### The opening in a proportion -/

/-- Off all closed slits. -/
def OffSlits (c : Fin n → ℂ) (z : ℂ) : Prop :=
  ∀ k, (frame (c k) z).im = 0 → 1 / 20 < |(frame (c k) z).re|

theorem isOpen_offSlits : IsOpen {x : (Fin n → ℂ) × ℂ | OffSlits x.1 x.2} := by
  simp only [OffSlits, ofPred_forall]
  refine isOpen_iInter_of_finite fun k => ?_
  have h : Continuous fun x : (Fin n → ℂ) × ℂ => frame (x.1 k) x.2 :=
    Model.continuous_frame ((continuous_apply k).comp continuous_fst) continuous_snd
  simp only [imp_iff_not_or]
  exact (isOpen_ne_fun (Complex.continuous_im.comp h) continuous_const).union
    (isOpen_lt continuous_const (Complex.continuous_re.comp h).abs)

theorem rise_lt {x v v' : ℝ} (hv : 0 ≤ v) (h : v < v') : rise x v < rise x v' := by
  by_contra hle
  have := Model.closed_le ((Model.chord_nonneg x).trans (Model.chord_le_rise x v'))
    (not_lt.1 hle) (x := x)
  rw [Model.closed_rise, Model.closed_rise, max_eq_right hv, max_eq_right (hv.trans h.le)] at this
  linarith

/-- The opening keeps the order along the upright lines. -/
theorem opened_lt (b : Bool) {x v v' : ℝ} (h : v < v') :
    opened b ⟨x, v⟩ < opened b ⟨x, v'⟩ := by
  have h₀ := Model.chord_nonneg x
  have hge := Model.chord_le_rise x
  unfold opened
  split_ifs with hv hv' hv'
  · exact rise_lt (hv.elim le_of_lt fun e => e.1.ge) h
  · have hnn : 0 ≤ v := hv.elim le_of_lt fun e => e.1.ge
    exact absurd (Or.inl (hnn.trans_lt h)) hv'
  · push Not at hv
    rcases hv'.elim le_of_lt (fun e => e.1.ge) |>.lt_or_eq with hpos | hzero
    · have := rise_lt (x := x) le_rfl hpos
      rw [Model.rise_zero] at this
      show -rise x (-v) < rise x v'
      linarith [hge (-v)]
    · have := rise_lt (x := x) le_rfl (show 0 < -v by simp only at hzero; linarith)
      rw [Model.rise_zero] at this
      show -rise x (-v) < rise x v'
      linarith [hge v']
  · push Not at hv hv'
    exact neg_lt_neg (rise_lt (by simp only at hv' ⊢; linarith [hv'.1]) (neg_lt_neg h))

theorem opened_pos (b : Bool) {o : ℂ} (h : 0 < o.im) : chord o.re < opened b o := by
  rw [opened, if_pos (Or.inl h), ← Model.rise_zero]
  exact rise_lt le_rfl h

theorem opened_neg (b : Bool) {o : ℂ} (h : o.im < 0) : opened b o < -chord o.re := by
  rw [opened, if_neg (by push Not; exact ⟨h.le, fun e => absurd e h.ne⟩), ← Model.rise_zero]
  exact neg_lt_neg (rise_lt le_rfl (neg_pos.2 h))

/-- Off the slit the sides do not matter. -/
theorem opened_eq_of_off (b : Bool) {o : ℂ} (ho : o.im = 0 → 1 / 20 < |o.re|) :
    opened b o = opened true o := by
  rcases eq_or_ne o.im 0 with h | h
  · have hch : chord o.re = 0 := by
      by_contra e
      exact (Model.chord_ne_zero.1 e).not_ge (ho h).le
    simp [opened, h, Model.rise_zero, hch]
  · simp [opened, h]

theorem push_eq_of_offSlits (b : Fin n → Bool) (hz : OffSlits c z) :
    push c b z = push c (fun _ => true) z := by
  simp only [push]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [opened_eq_of_off (b k) (hz k)])

/-- The opening in the proportion `s`. -/
def pushMix (c : Fin n → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  z + (s * 1) • ∑ k, (opened true (frame (c k) z) - (frame (c k) z).im) • (I * slitDir)

theorem pushMix_zero (c : Fin n → ℂ) (z : ℂ) : pushMix c 0 z = z := by
  simp [pushMix]

theorem pushMix_one (c : Fin n → ℂ) (z : ℂ) : pushMix c 1 z = push c (fun _ => true) z := by
  simp [pushMix, push]

theorem pushMix_of_far (s : ℝ) (hz : ∀ k, 1 / 10 ≤ ‖z - c k‖) : pushMix c s z = z := by
  rw [pushMix, Finset.sum_eq_zero fun k _ => by
    rw [Model.opened_of_far _ (by rw [Model.norm_frame]; exact hz k), sub_self, zero_smul],
    smul_zero, add_zero]

theorem frame_pushMix_self (hc : IsCentres c) (s : ℝ) (hz : ‖z - c k‖ ≤ 1 / 10) :
    frame (c k) (pushMix c s z) = ⟨(frame (c k) z).re,
      (1 - s) * (frame (c k) z).im + s * opened true (frame (c k) z)⟩ := by
  rw [pushMix, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), smul_smul, Model.frame_shift]
  · apply Complex.ext
    · simp
    · simp
      ring
  · rw [Model.opened_of_far, sub_self, zero_smul]
    rw [Model.norm_frame]
    exact (other_far hc hz hj).le

theorem norm_pushMix_sub_lt (hc : IsCentres c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : ‖z - c k‖ < 1 / 10) : ‖pushMix c s z - c k‖ < 1 / 10 := by
  rw [← Model.norm_frame, frame_pushMix_self hc s hz.le]
  set o := frame (c k) z
  have e : (⟨o.re, (1 - s) * o.im + s * opened true o⟩ : ℂ) =
      (1 - s) • o + s • (⟨o.re, opened true o⟩ : ℂ) :=
    Complex.ext (by simp; ring) (by simp)
  rw [e]
  have := (convex_ball (0 : ℂ) (1 / 10)) (show o ∈ Metric.ball (0 : ℂ) (1 / 10) by
      rwa [mem_ball_zero_iff, Model.norm_frame])
    (show (⟨o.re, opened true o⟩ : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 10) by
      rw [mem_ball_zero_iff]
      exact Model.opened_near _ (by rwa [Model.norm_frame]))
    (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs.1 (sub_add_cancel 1 s)
  rwa [mem_ball_zero_iff] at this

/-- Mixed openings leave no centre. -/
theorem pushMix_ne (hc : IsCentres c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : OffSlits c z)
    (k : Fin n) : pushMix c s z ≠ c k := by
  intro e
  by_cases hn : ∃ j, ‖z - c j‖ < 1 / 10
  · obtain ⟨j, hj⟩ := hn
    have hkj : k = j := by
      by_contra hne
      have := norm_pushMix_sub_lt hc hs hj
      rw [e] at this
      linarith [hc.apart k j hne]
    subst hkj
    have h := frame_pushMix_self hc s hj.le
    rw [e, show frame (c k) (c k) = 0 by simp [frame]] at h
    have hre : (frame (c k) z).re = 0 := (congrArg Complex.re h).symm
    have him := (congrArg Complex.im h).symm
    simp only [Complex.zero_im] at him
    have hch : 0 < chord (frame (c k) z).re := (Model.chord_nonneg _).lt_of_ne'
      (Model.chord_ne_zero.2 (by rw [hre]; norm_num))
    rcases lt_trichotomy (frame (c k) z).im 0 with hneg | hzero | hpos
    · have h₁ := (opened_neg true hneg).trans (neg_neg_of_pos hch)
      rcases hs.1.lt_or_eq with hs₀ | hs₀
      · linarith [mul_neg_of_pos_of_neg hs₀ h₁,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) hneg.le]
      · rw [← hs₀] at him
        linarith
    · have := hz k hzero
      rw [hre] at this
      norm_num at this
    · have h₁ := hch.trans (opened_pos true hpos)
      rcases hs.1.lt_or_eq with hs₀ | hs₀
      · linarith [mul_pos hs₀ h₁, mul_nonneg (sub_nonneg.2 hs.2) hpos.le]
      · rw [← hs₀] at him
        linarith
  · push Not at hn
    rw [pushMix_of_far s hn] at e
    have := hn k
    rw [e, sub_self, norm_zero] at this
    norm_num at this

/-- **Mixed openings are injective.** -/
theorem pushMix_injective (hc : IsCentres c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective (pushMix c s) := by
  have key : ∀ z z' : ℂ, ∀ k, ‖z - c k‖ < 1 / 10 → pushMix c s z = pushMix c s z' → z = z' := by
    intro z z' k hk e
    have hk' : ‖z' - c k‖ < 1 / 10 := by
      have h := norm_pushMix_sub_lt hc hs hk
      rw [e] at h
      by_cases hn : ∃ j, ‖z' - c j‖ < 1 / 10
      · obtain ⟨j, hj⟩ := hn
        have hjk : j = k := by
          by_contra hne
          have h' := norm_pushMix_sub_lt hc hs hj
          have := norm_sub_le_norm_sub_add_norm_sub (c j) (pushMix c s z') (c k)
          rw [norm_sub_rev (c j) (pushMix c s z')] at this
          linarith [hc.apart j k hne]
        exact hjk ▸ hj
      · push Not at hn
        rwa [pushMix_of_far s hn] at h
    have h := congrArg (frame (c k)) e
    rw [frame_pushMix_self hc s hk.le, frame_pushMix_self hc s hk'.le] at h
    have hre : (frame (c k) z).re = (frame (c k) z').re := (congrArg Complex.re h :)
    have him := congrArg Complex.im h
    simp only at him
    set x := (frame (c k) z).re
    have hop : ∀ v v' : ℝ, v < v' →
        (1 - s) * v + s * opened true ⟨x, v⟩ < (1 - s) * v' + s * opened true ⟨x, v'⟩ := by
      intro v v' hv
      have := opened_lt true (x := x) hv
      rcases hs.1.lt_or_eq with h0 | h0
      · have h1 := mul_lt_mul_of_pos_left this h0
        have h2 := mul_le_mul_of_nonneg_left hv.le (sub_nonneg.2 hs.2)
        linarith
      · rw [← h0]
        linarith
    have ez : frame (c k) z = ⟨x, (frame (c k) z).im⟩ := rfl
    have ez' : frame (c k) z' = ⟨x, (frame (c k) z').im⟩ := Complex.ext hre.symm rfl
    have eim : (frame (c k) z).im = (frame (c k) z').im := by
      rw [ez, ez'] at him
      rcases lt_trichotomy (frame (c k) z).im (frame (c k) z').im with l | l | l
      · exact absurd him (hop _ _ l).ne
      · exact l
      · exact absurd him (hop _ _ l).ne'
    rw [← Model.add_slitDir_mul_frame (c k) z, ← Model.add_slitDir_mul_frame (c k) z',
      Complex.ext hre eim]
  intro z z' e
  by_cases h : ∃ k, ‖z - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    exact key z z' k hk e
  by_cases h' : ∃ k, ‖z' - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h'
    exact (key z' z k hk e.symm).symm
  push Not at h h'
  rwa [pushMix_of_far s h, pushMix_of_far s h'] at e

theorem contDiffAt_pushMix {s : ℝ} (hz : OffSlits c z) :
    ContDiffAt ℝ ∞ (fun x : ℝ × (Fin n → ℂ) × ℂ => pushMix x.2.1 x.1 x.2.2) (s, c, z) := by
  refine (contDiffAt_snd.snd).add ((contDiffAt_fst.mul contDiffAt_const).smul
    (ContDiffAt.sum fun k _ => ?_))
  have hfr : ContDiff ℝ ∞ fun x : ℝ × (Fin n → ℂ) × ℂ => frame (x.2.1 k) x.2.2 :=
    ((contDiff_snd.comp contDiff_snd).sub
      ((contDiff_apply ℝ ℂ k).comp (contDiff_fst.comp contDiff_snd))).div_const _
  exact ((Complex.imCLM.contDiff.contDiffAt.comp _
    ((Model.contDiffAt_opened true (hz k)).1.comp
      (f := fun x : ℝ × (Fin n → ℂ) × ℂ => frame (x.2.1 k) x.2.2) (s, c, z) hfr.contDiffAt)).sub
    (Complex.imCLM.contDiff.contDiffAt.comp _ hfr.contDiffAt)).smul contDiffAt_const

/-- The differential of a mixed opening. -/
theorem bijective_fderiv_pushMix (hc : IsCentres c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : OffSlits c z) : Bijective (fderiv ℝ (pushMix c s) z) := by
  set δ : ℂ → ℝ := fun v => ∑ k, (opened true (frame (c k) v) - (frame (c k) v).im) with hδ
  have hmix : ∀ r, pushMix c r = fun v => v + (r * δ v) • (I * slitDir) := fun r => funext fun v => by
    simp only [pushMix, hδ, ← Finset.sum_smul, smul_smul, mul_one]
  have hd : DifferentiableAt ℝ δ z := by
    have hF := fun k : Fin n => (((Complex.imCLM.contDiff.contDiffAt.comp z
      ((Model.contDiffAt_opened true (hz k)).1.comp z (Model.contDiff_frame (c k)).contDiffAt)).sub
      (Complex.imCLM.contDiff.comp (Model.contDiff_frame (c k))).contDiffAt).differentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
    exact DifferentiableAt.fun_sum fun k _ => hF k
  set ℓ := fderiv ℝ δ z
  have hD : ∀ r : ℝ, fderiv ℝ (pushMix c r) z =
      ContinuousLinearMap.id ℝ ℂ + (r • ℓ).smulRight (I * slitDir) := fun r => by
    rw [hmix r]
    exact ((hasFDerivAt_id z).add ((hd.hasFDerivAt.const_mul r).smul_const (I * slitDir))).fderiv
  have hdet : ∀ r : ℝ, (fderiv ℝ (pushMix c r) z).det = 1 + r * ℓ (I * slitDir) := fun r => by
    rw [hD, Model.det_eq]
    have e : I * slitDir = (I * slitDir).re • (1 : ℂ) + (I * slitDir).im • I :=
      Complex.ext (by simp) (by simp)
    have h1 : ℓ (I * slitDir) = (I * slitDir).re * ℓ 1 + (I * slitDir).im * ℓ I := by
      conv_lhs => rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, h1, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  have hpos := (Model.contDiffAt_push hc (fun _ => true) hz).2
  rw [show push c (fun _ => true) = pushMix c 1 from funext fun v => (pushMix_one c v).symm, hdet,
    one_mul] at hpos
  refine bijective_of_det_ne_zero ?_
  rw [hdet]
  rcases hs.1.lt_or_eq with h | h
  · have := mul_lt_mul_of_pos_left hpos h
    linarith [hs.2]
  · simp [← h]

/-! ### The squeeze in a proportion -/

/-- The squeeze at the centres `c` in the proportion `σ`. -/
def squeezeAt (c : Fin n → ℂ) (σ : ℝ) (q : ℂ) : ℂ :=
  q + σ • ∑ k, ((holeScale ‖q - c k‖ - 1 : ℝ) : ℂ) * (q - c k)

/-- The factor of a squeeze in the proportion `σ`. -/
def mixScale (σ d : ℝ) : ℝ :=
  (1 - σ) + σ * holeScale d

theorem squeezeAt_zero (c : Fin n → ℂ) (q : ℂ) : squeezeAt c 0 q = q := by
  simp [squeezeAt]

theorem holeScale_eq_one {d : ℝ} (h : 1 / 10 ≤ d) : holeScale d = 1 := by
  rw [holeScale, holeProfile_of_ge h, div_self (by linarith)]

theorem squeezeAt_of_far (σ : ℝ) {q : ℂ} (h : ∀ k, 1 / 10 ≤ ‖q - c k‖) :
    squeezeAt c σ q = q := by
  rw [squeezeAt, Finset.sum_eq_zero fun k _ => show
    ((holeScale ‖q - c k‖ - 1 : ℝ) : ℂ) * (q - c k) = 0 by simp [holeScale_eq_one (h k)],
    smul_zero, add_zero]

theorem squeezeAt_of_near (hc : IsCentres c) (σ : ℝ) {q : ℂ} (h : ‖q - c k‖ ≤ 1 / 10) :
    squeezeAt c σ q = c k + mixScale σ ‖q - c k‖ • (q - c k) := by
  rw [squeezeAt, Finset.sum_eq_single k (fun j _ hj => by
    rw [holeScale_eq_one (other_far hc h hj).le, sub_self, Complex.ofReal_zero, zero_mul])
    (by simp), mixScale, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem mul_mixScale (σ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    d * mixScale σ d = (1 - σ) * d + σ * holeProfile d := by
  rw [mixScale, holeScale]
  field_simp

theorem mixScale_pos {σ d : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hd : 1 / 20 < d) :
    0 < mixScale σ d := by
  have h : 0 < holeScale d := div_pos (holeProfile_pos hd) (by linarith)
  rw [mixScale]
  rcases hσ.2.lt_or_eq with h' | h'
  · nlinarith [hσ.1]
  · rw [h']
    linarith

theorem mixScale_le_one {σ d : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hd : 1 / 20 < d) :
    mixScale σ d ≤ 1 := by
  have h : holeScale d ≤ 1 := (div_le_one (by linarith)).2 holeProfile_le
  rw [mixScale]
  nlinarith [hσ.1]

theorem norm_squeezeAt_sub (hc : IsCentres c) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {q : ℂ}
    (h : ‖q - c k‖ ≤ 1 / 10) (h' : 1 / 20 < ‖q - c k‖) :
    ‖squeezeAt c σ q - c k‖ = ‖q - c k‖ * mixScale σ ‖q - c k‖ := by
  rw [squeezeAt_of_near hc σ h, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (mixScale_pos hσ h').le, mul_comm]

theorem squeezeAt_ne (hc : IsCentres c) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {q : ℂ}
    (hq : ∀ j, 1 / 20 < ‖q - c j‖) (k : Fin n) : squeezeAt c σ q ≠ c k := by
  intro e
  by_cases hn : ∃ j, ‖q - c j‖ < 1 / 10
  · obtain ⟨j, hj⟩ := hn
    have h := norm_squeezeAt_sub hc hσ hj.le (hq j)
    have hle := mul_le_of_le_one_right (norm_nonneg (q - c j)) (mixScale_le_one hσ (hq j))
    rw [e] at h
    rcases eq_or_ne k j with rfl | hkj
    · rw [sub_self, norm_zero] at h
      exact (mul_pos (by linarith [hq k]) (mixScale_pos hσ (hq k))).ne h
    · linarith [hc.apart k j hkj]
  · push Not at hn
    rw [squeezeAt_of_far σ hn] at e
    have := hq k
    rw [e, sub_self, norm_zero] at this
    norm_num at this

/-- **Mixed squeezes are injective off the holes.** -/
theorem squeezeAt_injOn (hc : IsCentres c) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    InjOn (squeezeAt c σ) {q | ∀ j, 1 / 20 < ‖q - c j‖} := by
  have key : ∀ q q' : ℂ, (∀ j, 1 / 20 < ‖q - c j‖) → (∀ j, 1 / 20 < ‖q' - c j‖) → ∀ k,
      ‖q - c k‖ < 1 / 10 → squeezeAt c σ q = squeezeAt c σ q' → q = q' := by
    intro q q' hq hq' k hk e
    have h := norm_squeezeAt_sub hc hσ hk.le (hq k)
    have hle := mul_le_of_le_one_right (norm_nonneg (q - c k)) (mixScale_le_one hσ (hq k))
    rw [e] at h
    have hk' : ‖q' - c k‖ ≤ 1 / 10 := by
      by_contra hgt
      by_cases hn : ∃ j, ‖q' - c j‖ < 1 / 10
      · obtain ⟨j, hj⟩ := hn
        have h' := norm_squeezeAt_sub hc hσ hj.le (hq' j)
        have hle' := mul_le_of_le_one_right (norm_nonneg (q' - c j)) (mixScale_le_one hσ (hq' j))
        have := norm_sub_le_norm_sub_add_norm_sub (c j) (squeezeAt c σ q') (c k)
        rw [norm_sub_rev (c j) (squeezeAt c σ q')] at this
        linarith [hc.apart j k fun hjk => hgt (hjk ▸ hj.le)]
      · push Not at hn
        rw [squeezeAt_of_far σ hn] at h
        linarith [not_le.1 hgt]
    rw [norm_squeezeAt_sub hc hσ hk' (hq' k), mul_mixScale σ (by linarith [hq' k]),
      mul_mixScale σ (by linarith [hq k])] at h
    have hd : ‖q' - c k‖ = ‖q - c k‖ := by
      have hmono : StrictMono fun d => (1 - σ) * d + σ * holeProfile d := fun a b hab => by
        have := strictMono_holeProfile hab
        rcases hσ.1.lt_or_eq with h' | h'
        · nlinarith [hσ.2]
        · simp only [← h']
          linarith
      exact hmono.injective h
    rw [squeezeAt_of_near hc σ hk.le, squeezeAt_of_near hc σ hk', hd] at e
    exact sub_left_injective
      (smul_right_injective ℂ (mixScale_pos hσ (hq k)).ne' (add_left_cancel e))
  intro q hq q' hq' e
  by_cases h : ∃ k, ‖q - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    exact key q q' hq hq' k hk e
  by_cases h' : ∃ k, ‖q' - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h'
    exact (key q' q hq' hq k hk e.symm).symm
  push Not at h h'
  rwa [squeezeAt_of_far σ h, squeezeAt_of_far σ h'] at e

theorem contDiffAt_holeScale {d : ℝ} (hd : d ≠ 0) : ContDiffAt ℝ ∞ holeScale d :=
  contDiff_holeProfile.contDiffAt.div contDiffAt_id hd

theorem contDiffAt_squeezeAt {σ : ℝ} {q : ℂ} (hq : ∀ k, q ≠ c k) :
    ContDiffAt ℝ ∞ (fun x : ℝ × (Fin n → ℂ) × ℂ => squeezeAt x.2.1 x.1 x.2.2) (σ, c, q) := by
  refine (contDiffAt_snd.snd).add (contDiffAt_fst.smul (ContDiffAt.sum fun k _ => ?_))
  have hs : ContDiff ℝ ∞ fun x : ℝ × (Fin n → ℂ) × ℂ => x.2.2 - x.2.1 k :=
    (contDiff_snd.comp contDiff_snd).sub
      ((contDiff_apply ℝ ℂ k).comp (contDiff_fst.comp contDiff_snd))
  have hn : ContDiffAt ℝ ∞ (fun x : ℝ × (Fin n → ℂ) × ℂ => ‖x.2.2 - x.2.1 k‖) (σ, c, q) :=
    hs.contDiffAt.norm ℝ (sub_ne_zero.2 (hq k))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (((contDiffAt_holeScale (norm_ne_zero_iff.2 (sub_ne_zero.2 (hq k)))).comp
      (f := fun x : ℝ × (Fin n → ℂ) × ℂ => ‖x.2.2 - x.2.1 k‖) (σ, c, q) hn).sub
        contDiffAt_const)).mul hs.contDiffAt

theorem bijective_fderiv_squeezeAt (hc : IsCentres c) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {q : ℂ}
    (hq : ∀ j, 1 / 20 < ‖q - c j‖) : Bijective (fderiv ℝ (squeezeAt c σ) q) := by
  by_cases h : ∃ k, ‖q - c k‖ ≤ 1 / 10
  swap
  · push Not at h
    have e : squeezeAt c σ =ᶠ[𝓝 q] id := by
      filter_upwards [(isOpen_far c).mem_nhds h] with v hv using squeezeAt_of_far σ fun k => (hv k).le
    rw [e.fderiv_eq, fderiv_id]
    exact bijective_id
  obtain ⟨k, hk⟩ := h
  have hev : squeezeAt c σ =ᶠ[𝓝 q] fun v => c k + mixScale σ ‖v - c k‖ • (v - c k) := by
    have h₁ : ∀ᶠ v in 𝓝 q, ∀ j, j ≠ k → 1 / 10 < ‖v - c j‖ :=
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
        (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt
          (other_far hc hk hj)
    filter_upwards [h₁] with v hv
    rw [squeezeAt, Finset.sum_eq_single k (fun j _ hj => by
      rw [holeScale_eq_one (hv j hj).le, sub_self, Complex.ofReal_zero, zero_mul])
      (by simp), mixScale, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [hev.fderiv_eq]
  set o := q - c k
  set d := ‖o‖
  have hd : 1 / 20 < d := hq k
  have ho : o ≠ 0 := fun e => by simp [d, e] at hd; linarith
  have hN : DifferentiableAt ℝ (fun v : ℂ => ‖v‖) o :=
    (contDiffAt_norm ℝ (n := 1) ho).differentiableAt one_ne_zero
  have hm : HasDerivAt (mixScale σ) (deriv (mixScale σ) d) d :=
    ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_holeScale (by linarith)))
      ).differentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasDerivAt
  have hG : HasFDerivAt (fun v => c k + mixScale σ ‖v - c k‖ • (v - c k))
      (mixScale σ d • ContinuousLinearMap.id ℝ ℂ +
        (deriv (mixScale σ) d • fderiv ℝ (fun v : ℂ => ‖v‖) o).smulRight o) q := by
    have hs : HasFDerivAt (fun v : ℂ => v - c k) (ContinuousLinearMap.id ℝ ℂ) q :=
      (hasFDerivAt_id q).sub_const (c k)
    exact ((hm.comp_hasFDerivAt_of_eq q (hN.hasFDerivAt.comp q hs) rfl).smul hs).const_add (c k)
  rw [hG.fderiv]
  refine bijective_of_kernel fun v hv => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hv
  set N := fderiv ℝ (fun v : ℂ => ‖v‖) o
  set m := mixScale σ d
  have hmpos : 0 < m := mixScale_pos hσ hd
  have hself : N o = d := hN.fderiv_norm_self
  -- the distances are stretched by a positive factor
  have hprof : HasDerivAt (fun x => x * mixScale σ x) (m + d * deriv (mixScale σ) d) d := by
    simpa using (hasDerivAt_id d).fun_mul hm
  have hp' : HasDerivAt (fun x => (1 - σ) * x + σ * holeProfile x)
      (1 + σ * (deriv holeProfile d - 1)) d :=
    (((hasDerivAt_id d).const_mul (1 - σ)).add
      ((contDiff_holeProfile.differentiable (by simp) d).hasDerivAt.const_mul σ)).congr_deriv
        (by ring)
  have hmono : 1 ≤ deriv holeProfile d := by
    have h := monotone_holeProfile_sub.deriv_nonneg (x := d)
    rw [deriv_fun_sub (contDiff_holeProfile.differentiable (by simp) d) differentiableAt_fun_id,
      deriv_id'' ] at h
    linarith
  have hgain : 0 < m + d * deriv (mixScale σ) d := by
    have e := hprof.unique (hp'.congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_nhds (show d ≠ 0 by linarith)] with x hx
      exact mul_mixScale σ hx))
    rw [e]
    nlinarith [hσ.1]
  have hNv : N v = 0 := by
    have := congrArg N hv
    rw [map_add, map_smul, map_smul, hself, map_zero, smul_eq_mul, smul_eq_mul] at this
    refine (mul_eq_zero.1 (show (m + d * deriv (mixScale σ) d) * N v = 0 by linarith)).resolve_left
      hgain.ne'
  rw [hNv, mul_zero, zero_smul, add_zero] at hv
  exact (smul_eq_zero.1 hv).resolve_left hmpos.ne'

/-- **The squeeze at the slots carried along a braid.** -/
theorem squeeze_turnInv (w : List (Fin (n - 1) × Bool)) (s : ℝ) {q : ℂ}
    (hq : ∀ k, 1 / 20 ≤ ‖q - centres w s k‖) :
    squeeze n (turnInv w s q) = turnInv w s (squeezeAt (centres w s) 1 q) := by
  by_cases h : ∃ k, ‖q - centres w s k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    set o := q - centres w s k
    have ht : ∀ o : ℂ, ‖o‖ ≤ 1 / 10 → turnInv w s (centres w s k + o) = k.val + o := fun o ho =>
      (Model.turnInv_eq_iff w s).2 (turn_near w k s ho)
    have hscale : mixScale 1 ‖o‖ = holeScale ‖o‖ := by simp [mixScale]
    have hsmall : ‖(holeScale ‖o‖ : ℝ) • o‖ ≤ 1 / 10 := by
      have h0 : 0 < ‖o‖ := lt_of_lt_of_le (by norm_num) (hq k)
      rw [norm_smul, holeScale,
        Real.norm_of_nonneg (div_nonneg (holeProfile_nonneg (hq k)) h0.le),
        div_mul_cancel₀ _ h0.ne']
      linarith [holeProfile_le (d := ‖o‖)]
    conv_lhs => rw [show q = centres w s k + o by simp [o], ht o hk.le, squeeze_add (by linarith)]
    rw [squeezeAt_of_near (Model.isCentres_strand w s) 1 hk.le, hscale, ht _ hsmall,
      Complex.real_smul]
  · push Not at h
    rw [squeezeAt_of_far 1 h, squeeze_of_far fun k => ?_]
    by_contra hlt
    exact ((Model.norm_turnInv_sub w s q k le_rfl).1 (not_le.1 hlt)).not_ge (h k)

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end

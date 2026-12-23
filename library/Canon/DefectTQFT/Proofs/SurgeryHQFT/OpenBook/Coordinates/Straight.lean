/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Gauges

/-!
# From the half-plane to the straight page

The straight page reaches the half-plane by opening the slits, squeezing the holes, straightening
the hexagon and stretching the disc.  The last two fix a rectangle about the middle, so enlarging
the rectangle about the middle undoes them; the first two are undone by their proportions.  Carried
out in a picture that has been shrunk far enough, this is a path of injective immersions to a
small upright copy of the straight page that stays in the half-plane.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.zoom`: the straightening seen closer up.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.gauged`: the gauges at a stage of the path.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.placed`: the shrinking about the middle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.straightPos`: the upright copy.

## Main results

* `gauged_zero`, `gauged_one`, `gauged_injOn`, `gauged_ne`, `bijective_fderiv_gauged`.
* `re_placed_lt`: the path stays in the half-plane.
-/

open Set Filter Function Topology
open Complex (I)
open scoped ContDiff Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (IsCentres straighten push mid hexSize peak halfWide)

variable {n : ℕ} {c : Fin n → ℂ} {z : ℂ}

/-! ### The straightening seen closer up -/

/-- The open hexagon. -/
def openHexagon (n : ℕ) : Set ℂ :=
  {z | hexSize n (z - mid n) < 1}

theorem isOpen_openHexagon (n : ℕ) : IsOpen (openHexagon n) :=
  isOpen_lt ((Model.continuous_hexSize n).comp (by fun_prop)) continuous_const

theorem mem_openHexagon_of_near (hc : IsCentres c) {k : Fin n} (hz : ‖z - c k‖ ≤ 1 / 10) :
    z ∈ openHexagon n :=
  have h := Model.Triangulates.mem_hexagon_of_near hc hz
  lt_of_le_of_ne h.1 h.2

/-- The straightening followed by the stretch. -/
def outward (n : ℕ) (z : ℂ) : ℂ :=
  stretch n (straighten n z)

/-- A rectangle about the middle where nothing moves. -/
def inner (n : ℕ) : Set ℂ :=
  {z | |z.re - mid n| ≤ (n : ℝ) / 2 + 1 / 5 ∧ |z.im| ≤ 7 / 10}

theorem stretch_eq_self {p : ℂ}
    (h : Complex.normSq (p - n) ≤ ((n : ℝ) + 9) * ((n : ℝ) - p.re)) : stretch n p = p := by
  rcases eq_or_ne (p - n) 0 with h0 | h0
  · rw [stretch, h0, zero_div, add_zero, sub_eq_zero.1 h0]
  · have hpos := Complex.normSq_pos.2 h0
    rw [stretch, stretchDen, axisShift_of_le, Complex.ofReal_zero, mul_zero, add_zero, div_one,
      add_sub_cancel]
    rw [Complex.inv_re, Complex.sub_re, Complex.natCast_re, le_neg, ← neg_div, neg_sub,
      ← one_div, div_le_div_iff₀ (by positivity) hpos]
    linarith

theorem outward_of_inner (hz : z ∈ inner n) : outward n z = z := by
  obtain ⟨h₁, h₂⟩ := hz
  rw [abs_le] at h₁ h₂
  have hn := (n.cast_nonneg : (0 : ℝ) ≤ n)
  rw [outward, Model.straighten_of_rect n ?_]
  · refine stretch_eq_self ?_
    simp only [mid] at h₁
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, sub_zero]
    have hd₁ : 3 / 10 ≤ (n : ℝ) - z.re := by linarith [h₁.2]
    have hd₂ : (n : ℝ) - z.re ≤ n + 7 / 10 := by linarith [h₁.1]
    nlinarith
  · refine max_le ?_ ?_ <;> rw [div_le_one (by positivity), abs_le] <;>
      simp <;> constructor <;> linarith

theorem mem_inner_of_near (hc : IsCentres c) {k : Fin n} (hz : ‖z - c k‖ ≤ 1 / 10) :
    z ∈ inner n := by
  have h₁ := abs_le.1 ((Complex.abs_re_le_norm (z - c k)).trans hz)
  have h₂ := abs_le.1 ((Complex.abs_im_le_norm (z - c k)).trans hz)
  rw [Complex.sub_re] at h₁
  rw [Complex.sub_im] at h₂
  have h₃ := hc.re_mem k
  have h₄ := abs_le.1 (hc.abs_im_le k)
  simp only [inner, mid, mem_ofPred_eq, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem injOn_outward : InjOn (outward n) (openHexagon n) := fun _ hz _ hz' e =>
  Model.straighten_injective n (stretch_injOn (Model.norm_straighten_add_nine_lt n hz)
    (Model.norm_straighten_add_nine_lt n hz') e)

theorem contDiffAt_outward (hz : z ∈ openHexagon n) : ContDiffAt ℝ ∞ (outward n) z :=
  (contDiffAt_stretch (Model.norm_straighten_add_nine_lt n hz)).comp z
    (Model.contDiffAt_straighten n hz).1

theorem bijective_fderiv_outward (hz : z ∈ openHexagon n) :
    Bijective (fderiv ℝ (outward n) z) := by
  have h := Model.norm_straighten_add_nine_lt n hz
  obtain ⟨hs, hd⟩ := Model.contDiffAt_straighten n hz
  rw [show outward n = stretch n ∘ straighten n from rfl,
    fderiv_comp z ((contDiffAt_stretch h).differentiableAt (by simp))
      (hs.differentiableAt (by simp))]
  exact (bijective_of_det_ne_zero (det_fderiv_stretch_pos h).ne').comp
    (bijective_of_det_ne_zero hd.ne')

/-- The straightening seen `1 / ρ` times closer up about the middle. -/
def zoom (n : ℕ) (ρ : ℝ) (z : ℂ) : ℂ :=
  mid n + ρ⁻¹ • (outward n (mid n + ρ • (z - mid n)) - mid n)

/-- So far away the hexagon lies in the rectangle. -/
def zoomStart (n : ℕ) : ℝ :=
  1 / (8 * peak n)

theorem zoomStart_pos (n : ℕ) : 0 < zoomStart n := by
  have := Model.one_lt_peak n
  unfold zoomStart
  positivity

theorem zoomStart_le_one (n : ℕ) : zoomStart n ≤ 1 := by
  have := Model.one_lt_peak n
  rw [zoomStart, div_le_one (by positivity)]
  linarith

theorem homothety_mem_openHexagon {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hz : z ∈ openHexagon n) :
    (mid n : ℂ) + ρ • (z - mid n) ∈ openHexagon n := by
  have hn : 0 ≤ hexSize n (z - mid n) := (Model.isSize_hexSize n).nonneg _
  show hexSize n (_ - _) < 1
  rw [add_sub_cancel_left, Model.hexSize_smul n hρ.1.le]
  exact lt_of_le_of_lt (mul_le_of_le_one_left hn hρ.2) hz

theorem zoom_one (z : ℂ) : zoom n 1 z = outward n z := by
  simp [zoom]

theorem zoom_eq_self {ρ : ℝ} (hρ : ρ ≠ 0) (h : (mid n : ℂ) + ρ • (z - mid n) ∈ inner n) :
    zoom n ρ z = z := by
  rw [zoom, outward_of_inner h, add_sub_cancel_left, inv_smul_smul₀ hρ, add_sub_cancel]

theorem zoom_of_inner {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hz : z ∈ inner n) :
    zoom n ρ z = z := by
  refine zoom_eq_self hρ.1.ne' ?_
  obtain ⟨h₁, h₂⟩ := hz
  constructor
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.smul_re, Complex.sub_re, smul_eq_mul,
      add_sub_cancel_left, abs_mul, abs_of_pos hρ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ.2).trans h₁
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.smul_im, Complex.sub_im, smul_eq_mul,
      sub_zero, zero_add, abs_mul, abs_of_pos hρ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ.2).trans h₂

theorem zoom_start (hz : z ∈ openHexagon n) : zoom n (zoomStart n) z = z := by
  have hρ := zoomStart_pos n
  refine zoom_eq_self hρ.ne' ?_
  obtain ⟨hx, hy⟩ := max_le_iff.1 (show hexSize n (z - mid n) ≤ 1 from hz.le)
  have hp := Model.one_lt_peak n
  have hw := Model.halfWide_pos n
  rw [div_le_one hw] at hx
  have hy' : |(z - mid n).im| ≤ peak n := by
    have : 0 ≤ |(z - mid n).re| * ((1 - 1 / peak n) / halfWide n) :=
      mul_nonneg (abs_nonneg _) (div_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 hp.le))
        hw.le)
    exact (div_le_one (by linarith)).1 (by linarith)
  have hwp : halfWide n ≤ peak n := by
    unfold halfWide peak
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hsmall : ∀ x : ℝ, |x| ≤ peak n → zoomStart n * |x| ≤ 1 / 8 := fun x hx => by
    rw [zoomStart, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  constructor
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.smul_re, smul_eq_mul,
      add_sub_cancel_left, abs_mul, abs_of_pos hρ]
    linarith [hsmall _ (hx.trans hwp), (n.cast_nonneg : (0 : ℝ) ≤ n)]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.smul_im, smul_eq_mul, zero_add,
      abs_mul, abs_of_pos hρ]
    linarith [hsmall _ hy']

theorem zoom_injOn {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) : InjOn (zoom n ρ) (openHexagon n) :=
  fun _ hz _ hz' e => sub_left_injective <| smul_right_injective ℂ hρ.1.ne' <| add_left_cancel <|
    injOn_outward (homothety_mem_openHexagon hρ hz) (homothety_mem_openHexagon hρ hz')
      (sub_left_injective (smul_right_injective ℂ (inv_ne_zero hρ.1.ne') (add_left_cancel e)))

theorem contDiffAt_zoom {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hz : z ∈ openHexagon n) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => zoom n x.1 x.2) (ρ, z) := by
  refine contDiffAt_const.add ((contDiffAt_fst.inv hρ.1.ne').smul (ContDiffAt.sub ?_
    contDiffAt_const))
  exact (contDiffAt_outward (homothety_mem_openHexagon hρ hz)).comp
    (f := fun x : ℝ × ℂ => (mid n : ℂ) + x.1 • (x.2 - mid n)) (ρ, z)
    (contDiffAt_const.add (contDiffAt_fst.smul (contDiffAt_snd.sub contDiffAt_const)))

theorem bijective_fderiv_zoom {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hz : z ∈ openHexagon n) :
    Bijective (fderiv ℝ (zoom n ρ) z) := by
  have hz' := homothety_mem_openHexagon hρ hz
  have h := (((((contDiffAt_outward hz').differentiableAt (by simp)).hasFDerivAt).comp z
    ((((hasFDerivAt_id z).sub_const (mid n : ℂ)).const_smul ρ).const_add (mid n : ℂ))).sub_const
      (mid n : ℂ)).const_smul ρ⁻¹ |>.const_add (mid n : ℂ)
  rw [show fderiv ℝ (zoom n ρ) z = _ from h.fderiv]
  refine bijective_of_kernel fun v hv => ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_zero, inv_eq_zero, hρ.1.ne', false_or] at hv
  exact (smul_eq_zero.1 ((injective_iff_map_eq_zero _).1 (bijective_fderiv_outward hz').1 _ hv)
    ).resolve_left hρ.1.ne'

/-! ### The path of the gauges -/

/-- The stage `i` of the path: begun at `i / 4`, over at `(i + 1) / 4`. -/
def phase (i : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - i)

theorem phase_mem (i : ℕ) (r : ℝ) : phase i r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_phase (i : ℕ) : ContDiff ℝ ∞ (phase i) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem phase_zero (i : ℕ) : phase i 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

theorem phase_one {i : ℕ} (hi : i < 4) : phase i 1 = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast hi
  linarith

/-- A stage begins only when the earlier ones are over. -/
theorem phase_eq_one_of_ne {i j : ℕ} (hij : i < j) {r : ℝ} (h : phase j r ≠ 0) :
    phase i r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  by_contra hlt
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt]))

/-- The closeness of the straightening along the path. -/
def zoomAt (n : ℕ) (r : ℝ) : ℝ :=
  1 + phase 1 r * (zoomStart n - 1)

theorem zoomAt_mem (n : ℕ) (r : ℝ) : zoomAt n r ∈ Ioc (0 : ℝ) 1 := by
  have h := phase_mem 1 r
  have h₀ := zoomStart_pos n
  have h₁ := zoomStart_le_one n
  rw [zoomAt]
  exact ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩

/-- The gauges at the stage `r`. -/
def gauged (c : Fin n → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  zoom n (zoomAt n r) (squeezeAt c (1 - phase 1 r) (pushMix c (1 - phase 2 r) z))

theorem gauged_zero (c : Fin n → ℂ) (z : ℂ) :
    gauged c 0 z = outward n (squeezeAt c 1 (push c (fun _ => true) z)) := by
  simp [gauged, zoomAt, phase_zero, zoom_one, pushMix_one]

theorem gauged_one (c : Fin n → ℂ) (hz : z ∈ openHexagon n) : gauged c 1 z = z := by
  simp [gauged, zoomAt, phase_one, pushMix_zero, squeezeAt_zero, zoom_start hz]

theorem gauged_of_four (c : Fin n → ℂ) (hz : z ∈ openHexagon n) {r : ℝ} (hr : phase 3 r ≠ 0) :
    gauged c r z = z := by
  simp [gauged, zoomAt, phase_eq_one_of_ne (show 1 < 3 by norm_num) hr,
    phase_eq_one_of_ne (show 2 < 3 by norm_num) hr, pushMix_zero, squeezeAt_zero, zoom_start hz]

theorem mixed_mem (r : ℝ) (i : ℕ) : (1 : ℝ) - phase i r ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [(phase_mem i r).2], by linarith [(phase_mem i r).1]⟩

/-- Before the squeeze is undone the opening is whole. -/
theorem squeeze_or_push (r : ℝ) : (1 : ℝ) - phase 1 r = 0 ∨ (1 : ℝ) - phase 2 r = 1 := by
  rcases eq_or_ne (phase 2 r) 0 with h | h
  · exact Or.inr (by rw [h, sub_zero])
  · exact Or.inl (by rw [phase_eq_one_of_ne one_lt_two h, sub_self])

theorem far_of_push (hc : IsCentres c) (hz : OffSlits c z) :
    ∀ k, 1 / 20 < ‖pushMix c 1 z - c k‖ := fun k => by
  rw [pushMix_one]
  exact (Model.norm_push_sub hc _ z k).1.lt_of_ne' fun e => by
    obtain ⟨h₀, h₁⟩ := (Model.norm_push_sub hc _ z k).2.1 e
    exact h₁.not_gt (hz k h₀)

/-- The two gauges of the slits keep inside the hexagon. -/
theorem gauge_mem_openHexagon (hc : IsCentres c) {σ s : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hor : σ = 0 ∨ s = 1) (hz : OffSlits c z)
    (hzh : z ∈ openHexagon n) : squeezeAt c σ (pushMix c s z) ∈ openHexagon n := by
  by_cases h : ∃ k, ‖z - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    have hp := norm_pushMix_sub_lt hc hs hk
    refine mem_openHexagon_of_near hc (k := k) ?_
    rcases hor with rfl | rfl
    · rw [squeezeAt_zero]
      exact hp.le
    · rw [norm_squeezeAt_sub hc hσ hp.le (far_of_push hc hz k)]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (mixScale_le_one hσ (far_of_push hc hz k))).trans hp.le
  · push Not at h
    rwa [pushMix_of_far s h, squeezeAt_of_far σ h]

/-- **The gauges at a stage are injective.** -/
theorem gauged_injOn (hc : IsCentres c) (r : ℝ) :
    InjOn (gauged c r) {z | OffSlits c z ∧ z ∈ openHexagon n} := by
  rintro z ⟨hz, hzh⟩ z' ⟨hz', hzh'⟩ e
  have hσ := mixed_mem r 1
  have hs := mixed_mem r 2
  have hor := squeeze_or_push r
  have e₁ := zoom_injOn (zoomAt_mem n r) (gauge_mem_openHexagon hc hσ hs hor hz hzh)
    (gauge_mem_openHexagon hc hσ hs hor hz' hzh') e
  rcases hor with h | h
  · rw [h, squeezeAt_zero, squeezeAt_zero] at e₁
    exact pushMix_injective hc hs e₁
  · rw [h] at e₁
    exact pushMix_injective hc (right_mem_Icc.2 zero_le_one)
      (squeezeAt_injOn hc hσ (far_of_push hc hz) (far_of_push hc hz') e₁)

/-- **The gauges at a stage leave the centres free.** -/
theorem gauged_ne (hc : IsCentres c) (r : ℝ) (hz : OffSlits c z) (hzh : z ∈ openHexagon n)
    (k : Fin n) : gauged c r z ≠ c k := fun e => by
  have hσ := mixed_mem r 1
  have hs := mixed_mem r 2
  have hor := squeeze_or_push r
  have hk : ‖c k - c k‖ ≤ 1 / 10 := by simp
  have e₁ := zoom_injOn (zoomAt_mem n r) (gauge_mem_openHexagon hc hσ hs hor hz hzh)
    (mem_openHexagon_of_near hc hk)
    (e.trans (zoom_of_inner (zoomAt_mem n r) (mem_inner_of_near hc hk)).symm)
  rcases hor with h | h
  · rw [h, squeezeAt_zero] at e₁
    exact pushMix_ne hc hs hz k e₁
  · rw [h] at e₁
    exact squeezeAt_ne hc hσ (far_of_push hc hz) k e₁

/-- Where the squeeze is applied it is smooth. -/
theorem pushed_ne (hc : IsCentres c) {σ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hor : σ = 0 ∨ s = 1) (hz : OffSlits c z) :
    (∀ k, pushMix c s z ≠ c k) ∧ (σ = 0 ∨ ∀ k, 1 / 20 < ‖pushMix c s z - c k‖) := by
  refine ⟨pushMix_ne hc hs hz, hor.imp_right fun h => ?_⟩
  rw [h]
  exact far_of_push hc hz

theorem contDiffAt_gauged (hc : IsCentres c) {r : ℝ} (hz : OffSlits c z)
    (hzh : z ∈ openHexagon n) :
    ContDiffAt ℝ ∞ (fun x : ℝ × (Fin n → ℂ) × ℂ => gauged x.2.1 x.1 x.2.2) (r, c, z) := by
  have hs := mixed_mem r 2
  have hor := squeeze_or_push r
  have hq : ContDiffAt ℝ ∞
      (fun x : ℝ × (Fin n → ℂ) × ℂ => pushMix x.2.1 (1 - phase 2 x.1) x.2.2) (r, c, z) :=
    (contDiffAt_pushMix hz).comp
      (f := fun x : ℝ × (Fin n → ℂ) × ℂ => (1 - phase 2 x.1, x.2)) (r, c, z)
      ((contDiffAt_const.sub ((contDiff_phase 2).comp contDiff_fst).contDiffAt).prodMk
        contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (fun x : ℝ × (Fin n → ℂ) × ℂ =>
      squeezeAt x.2.1 (1 - phase 1 x.1) (pushMix x.2.1 (1 - phase 2 x.1) x.2.2)) (r, c, z) :=
    (contDiffAt_squeezeAt (pushed_ne hc hs hor hz).1).comp
      (g := fun x : ℝ × (Fin n → ℂ) × ℂ => squeezeAt x.2.1 x.1 x.2.2)
      (f := fun x : ℝ × (Fin n → ℂ) × ℂ =>
        (1 - phase 1 x.1, x.2.1, pushMix x.2.1 (1 - phase 2 x.1) x.2.2)) (r, c, z)
      ((contDiffAt_const.sub ((contDiff_phase 1).comp contDiff_fst).contDiffAt).prodMk
        (contDiffAt_snd.fst.prodMk hq))
  exact (contDiffAt_zoom (zoomAt_mem n r)
    (gauge_mem_openHexagon hc (mixed_mem r 1) hs hor hz hzh)).comp
      (f := fun x : ℝ × (Fin n → ℂ) × ℂ => (zoomAt n x.1,
        squeezeAt x.2.1 (1 - phase 1 x.1) (pushMix x.2.1 (1 - phase 2 x.1) x.2.2))) (r, c, z)
      ((contDiffAt_const.add
        (((contDiff_phase 1).comp contDiff_fst).contDiffAt.mul contDiffAt_const)).prodMk hg)

theorem bijective_fderiv_gauged (hc : IsCentres c) (r : ℝ) (hz : OffSlits c z)
    (hzh : z ∈ openHexagon n) : Bijective (fderiv ℝ (gauged c r) z) := by
  set σ := 1 - phase 1 r
  set s := 1 - phase 2 r
  have hσ : σ ∈ Icc (0 : ℝ) 1 := mixed_mem r 1
  have hs : s ∈ Icc (0 : ℝ) 1 := mixed_mem r 2
  have hor : σ = 0 ∨ s = 1 := squeeze_or_push r
  obtain ⟨hne, hfar⟩ := pushed_ne hc hs hor hz
  have hd₁ : DifferentiableAt ℝ (pushMix c s) z :=
    ((contDiffAt_pushMix hz).comp (f := fun v : ℂ => (s, c, v)) z
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hd₂ : DifferentiableAt ℝ (squeezeAt c σ) (pushMix c s z) :=
    ((contDiffAt_squeezeAt hne).comp (f := fun v : ℂ => (σ, c, v)) (pushMix c s z)
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hmem := gauge_mem_openHexagon hc hσ hs hor hz hzh
  have hd₃ : DifferentiableAt ℝ (zoom n (zoomAt n r)) (squeezeAt c σ (pushMix c s z)) :=
    ((contDiffAt_zoom (zoomAt_mem n r) hmem).comp
      (f := fun v : ℂ => (zoomAt n r, v)) _
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hb₂ : Bijective (fderiv ℝ (squeezeAt c σ) (pushMix c s z)) := by
    rcases hfar with h | h
    · rw [h, show squeezeAt c 0 = id from funext (squeezeAt_zero c), fderiv_id]
      exact bijective_id
    · exact bijective_fderiv_squeezeAt hc hσ h
  rw [show gauged c r = zoom n (zoomAt n r) ∘ (squeezeAt c σ ∘ pushMix c s) from rfl,
    fderiv_comp z hd₃ (hd₂.comp z hd₁), fderiv_comp z hd₂ hd₁]
  exact (bijective_fderiv_zoom (zoomAt_mem n r) hmem).comp
    (hb₂.comp (bijective_fderiv_pushMix hc hs hz))

theorem gauged_comp_perm (c : Fin n → ℂ) (e : Equiv.Perm (Fin n)) (r : ℝ) (z : ℂ) :
    gauged (c ∘ e) r z = gauged c r z := by
  have hp : ∀ s w, pushMix (c ∘ e) s w = pushMix c s w := fun s w => by
    simp only [pushMix, comp_apply]
    rw [Equiv.sum_comp e fun k =>
      (Model.opened true (Model.frame (c k) w) - (Model.frame (c k) w).im) •
        (I * Model.slitDir)]
  have hq : ∀ σ w, squeezeAt (c ∘ e) σ w = squeezeAt c σ w := fun σ w => by
    simp only [squeezeAt, comp_apply]
    rw [Equiv.sum_comp e fun k => ((holeScale ‖w - c k‖ - 1 : ℝ) : ℂ) * (w - c k)]
  rw [gauged, gauged, hp, hq]

/-! ### The shrinking -/

/-- The size of the upright copy. -/
def straightScale (n : ℕ) : ℝ :=
  1 / (8 * peak n)

/-- The middle of the upright copy, moved so that the middle of the slots stays. -/
def straightBase (n : ℕ) : ℝ :=
  mid n * (1 - straightScale n)

/-- **The upright copy of the straight page.** -/
def straightPos (n : ℕ) (z : ℂ) : ℂ :=
  straightBase n + straightScale n * z

theorem straightScale_pos (n : ℕ) : 0 < straightScale n :=
  zoomStart_pos n

theorem straightPos_eq (z : ℂ) :
    straightPos n z = mid n + straightScale n • (z - mid n) := by
  rw [straightPos, straightBase, Complex.real_smul]
  push_cast
  ring

theorem straightPos_sub (z u : ℂ) :
    straightPos n z - straightPos n u = straightScale n • (z - u) := by
  rw [straightPos, straightPos, Complex.real_smul]
  ring

/-- The size along the path, `m` being the smallest. -/
def shrinkAt (n : ℕ) (m r : ℝ) : ℝ :=
  1 + phase 0 r * (m - 1) + phase 3 r * (straightScale n - m)

/-- The shrinking at the stage `r`. -/
def placed (n : ℕ) (m r : ℝ) (u : ℂ) : ℂ :=
  mid n + shrinkAt n m r • (u - mid n)

variable {m : ℝ}

theorem placed_zero (u : ℂ) : placed n m 0 u = u := by
  simp [placed, shrinkAt, phase_zero]

theorem placed_one (u : ℂ) : placed n m 1 u = straightPos n u := by
  rw [placed, straightPos_eq, shrinkAt, phase_one (by norm_num), phase_one (by norm_num)]
  norm_num

theorem shrinkAt_pos (hm : 0 < m) (hm' : m ≤ straightScale n) (r : ℝ) :
    0 < shrinkAt n m r := by
  have h := phase_mem 0 r
  have h' := phase_mem 3 r
  rw [shrinkAt]
  rcases eq_or_ne (phase 3 r) 0 with e | e
  · rw [e]
    rcases h.2.lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg h.1 hm.le]
    · rw [h1]
      linarith
  · rw [phase_eq_one_of_ne (show 0 < 3 by norm_num) e]
    nlinarith [mul_nonneg h'.1 (sub_nonneg.2 hm')]

theorem shrinkAt_le_one (hm' : m ≤ straightScale n) (r : ℝ) :
    shrinkAt n m r ≤ 1 := by
  have h := phase_mem 0 r
  have h' := phase_mem 3 r
  have hs : straightScale n ≤ 1 := zoomStart_le_one n
  rw [shrinkAt]
  rcases eq_or_ne (phase 3 r) 0 with e | e
  · rw [e]
    nlinarith [h.1, h.2]
  · rw [phase_eq_one_of_ne (show 0 < 3 by norm_num) e]
    nlinarith [h'.1, h'.2]

theorem placed_injective (hm : 0 < m) (hm' : m ≤ straightScale n) (r : ℝ) :
    Injective (placed n m r) := fun _ _ e =>
  sub_left_injective (smul_right_injective ℂ (shrinkAt_pos hm hm' r).ne' (add_left_cancel e))

theorem contDiff_placed (n : ℕ) (m : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℂ => placed n m x.1 x.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℂ => phase i x.1 := fun i =>
    (contDiff_phase i).comp contDiff_fst
  exact contDiff_const.add ((((contDiff_const.add ((h 0).mul contDiff_const)).add
    ((h 3).mul contDiff_const))).smul (contDiff_snd.sub contDiff_const))

theorem bijective_fderiv_placed (hm : 0 < m) (hm' : m ≤ straightScale n) (r : ℝ) (u : ℂ) :
    Bijective (fderiv ℝ (placed n m r) u) := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) u).sub_const (mid n : ℂ)).const_smul
    (shrinkAt n m r)).const_add (mid n : ℂ)
  rw [show fderiv ℝ (placed n m r) u = _ from h.fderiv]
  refine bijective_of_kernel fun v hv => ?_
  simpa [(shrinkAt_pos hm hm' r).ne'] using hv

theorem norm_placed_sub (hm : 0 < m) (hm' : m ≤ straightScale n) (r : ℝ) (u : ℂ) :
    ‖placed n m r u - mid n‖ = shrinkAt n m r * ‖u - mid n‖ := by
  rw [placed, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (shrinkAt_pos hm hm' r).le]

theorem re_lt_of_norm_sub_mid {u : ℂ} (h : ‖u - mid n‖ < ((n : ℝ) + 1) / 2) : u.re < n := by
  have := (Complex.re_le_norm (u - mid n)).trans_lt h
  rw [Complex.sub_re, Complex.ofReal_re, mid] at this
  linarith

theorem norm_sub_mid_le (hz : z ∈ openHexagon n) : ‖z - mid n‖ ≤ 2 * peak n := by
  obtain ⟨hx, hy⟩ := max_le_iff.1 (show hexSize n (z - mid n) ≤ 1 from hz.le)
  have hp := Model.one_lt_peak n
  have hw := Model.halfWide_pos n
  rw [div_le_one hw] at hx
  have : 0 ≤ |(z - mid n).re| * ((1 - 1 / peak n) / halfWide n) :=
    mul_nonneg (abs_nonneg _) (div_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 hp.le))
      hw.le)
  have hy' : |(z - mid n).im| ≤ peak n := (div_le_one (by linarith)).1 (by linarith)
  have hwp : halfWide n ≤ peak n := by
    unfold halfWide peak
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  linarith [Complex.norm_le_abs_re_add_abs_im (z - mid n)]

/-- The upright copy is in the half-plane. -/
theorem re_straightPos_lt (hz : z ∈ openHexagon n) : (straightPos n z).re < n := by
  refine re_lt_of_norm_sub_mid ?_
  rw [straightPos_eq, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (straightScale_pos n).le]
  have hp := Model.one_lt_peak n
  calc straightScale n * ‖z - mid n‖ ≤ straightScale n * (2 * peak n) :=
        mul_le_mul_of_nonneg_left (norm_sub_mid_le hz) (straightScale_pos n).le
    _ = 1 / 4 := by unfold straightScale; field_simp; norm_num
    _ < ((n : ℝ) + 1) / 2 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- **The path stays in the half-plane**, when `m` times the reach of the gauges is small. -/
theorem re_placed_lt (hc : IsCentres c) (hm : 0 < m) (hm' : m ≤ straightScale n) (r : ℝ)
    (hz : OffSlits c z) (hzh : z ∈ openHexagon n)
    (hsmall : m * ‖gauged c r z - mid n‖ < ((n : ℝ) + 1) / 2) :
    (placed n m r (gauged c r z)).re < n := by
  rcases eq_or_ne (phase 3 r) 0 with h3 | h3
  swap
  · refine re_lt_of_norm_sub_mid ?_
    rw [norm_placed_sub hm hm', gauged_of_four c hzh h3, shrinkAt,
      phase_eq_one_of_ne (show 0 < 3 by norm_num) h3]
    have hp := Model.one_lt_peak n
    have h := phase_mem 3 r
    calc (1 + 1 * (m - 1) + phase 3 r * (straightScale n - m)) * ‖z - mid n‖
        ≤ straightScale n * (2 * peak n) :=
          mul_le_mul (by nlinarith [h.1, h.2]) (norm_sub_mid_le hzh) (norm_nonneg _)
            (straightScale_pos n).le
      _ = 1 / 4 := by unfold straightScale; field_simp; norm_num
      _ < ((n : ℝ) + 1) / 2 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rcases eq_or_ne (phase 0 r) 1 with h0 | h0
  · refine re_lt_of_norm_sub_mid ?_
    rw [norm_placed_sub hm hm', shrinkAt, h0, h3]
    simpa using hsmall
  -- at first the gauges are whole, and shrinking keeps the half-plane
  have h1 : phase 1 r = 0 := by
    by_contra h
    exact h0 (phase_eq_one_of_ne zero_lt_one h)
  have h2 : phase 2 r = 0 := by
    by_contra h
    exact h0 (phase_eq_one_of_ne two_pos h)
  have hG : (gauged c r z).re < n := by
    have hmem := gauge_mem_openHexagon hc (right_mem_Icc.2 (zero_le_one (α := ℝ)))
      (right_mem_Icc.2 zero_le_one) (Or.inr rfl) hz hzh
    rw [gauged, zoomAt, h1, h2]
    simp only [sub_zero, zero_mul, add_zero, zoom_one]
    exact re_stretch_lt (Model.norm_straighten_add_nine_lt n hmem)
  have hs := shrinkAt_pos hm hm' r
  have hs' := shrinkAt_le_one hm' r
  rw [placed]
  simp only [Complex.add_re,
    Complex.ofReal_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
  have hmid : mid n < n := by
    unfold mid
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  nlinarith

/-- The centres stay in the half-plane along the path. -/
theorem re_placed_centre_lt (hc : IsCentres c) (hm : 0 < m) (hm' : m ≤ straightScale n) (r : ℝ)
    (k : Fin n) : (placed n m r (c k)).re < n := by
  refine re_lt_of_norm_sub_mid ?_
  rw [norm_placed_sub hm hm']
  refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (shrinkAt_le_one hm' r)) ?_
  have h₁ := hc.re_mem k
  have h₂ := hc.abs_im_le k
  have hre : |(c k - mid n).re| ≤ ((n : ℝ) - 1) / 2 := by
    rw [Complex.sub_re, Complex.ofReal_re, mid, abs_le]
    constructor <;> linarith
  have him : |(c k - mid n).im| = |(c k).im| := by simp
  linarith [Complex.norm_le_abs_re_add_abs_im (c k - mid n)]

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end

/-
The band sum by rounded caps in the coordinates of the window of a slide.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Curve

/-!
# The band sum in the window

The band sum by caps with rounded corners runs, for `480 t` in `[224, 480]`, in the flat band:
outside `(233, 471)` along the finger, and on `[231, 473]` in the level through the parallel, at
the time `windowTime` and the coordinate `windowX`.

## Main definitions

* `Kirby.SlideHandlebody.windowCap`: the rounded cap.
* `Kirby.SlideHandlebody.SlideWindow.reflect`, `Kirby.SlideHandlebody.SlideWindow.fingerY`: the
  reflection of the time and the height of the finger.

## Main results

* `Kirby.SlideHandlebody.isBandCap_windowCap`.
* `Kirby.SlideHandlebody.SlideWindow.sum_left`, `sum_outer` and `sum_inner`: the band sum.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cap at height `-9/16` with corners rounded with width `ε`. -/
def windowCap (ε u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-1 + 2 * shiftShare ε u, -9 / 16 - ramp (7 / 16 - 16 * u) - ramp (16 * u - 9 / 16), 0]

/-- A point of the flat band. -/
def bandPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, 0]

/-- Flat points depend smoothly on their coordinates. -/
theorem contDiff_bandPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => bandPoint (f p) (g p) := contDiff_euclidean.2 fun k => by
  fin_cases k
  exacts [hf, hg, contDiff_const]

/-- The coordinates of a flat point. -/
@[simp] theorem bandPoint_apply (x y : ℝ) :
    bandPoint x y 0 = x ∧ bandPoint x y 1 = y ∧ bandPoint x y 2 = 0 := by simp [bandPoint]

/-- The rounded cap is a flat point. -/
theorem windowCap_eq (ε u : ℝ) : windowCap ε u =
    bandPoint (-1 + 2 * shiftShare ε u)
      (-9 / 16 - ramp (7 / 16 - 16 * u) - ramp (16 * u - 9 / 16)) := rfl

/-- **The rounded cap is a cap.** -/
theorem isBandCap_windowCap {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 256) :
    IsBandCap (windowCap ε) := by
  have hs := contDiff_shiftShare ε
  have hcd : ContDiff ℝ ∞ (windowCap ε) := contDiff_bandPoint
    (contDiff_const.add (contDiff_const.mul hs))
    ((contDiff_const.sub (contDiff_ramp.comp (by fun_prop))).sub
      (contDiff_ramp.comp (by fun_prop)))
  have hy : ∀ u, HasDerivAt (fun u => windowCap ε u 1)
      (16 * deriv ramp (-16 * u + 7 / 16) - 16 * deriv ramp (16 * u - 9 / 16)) u := fun u => by
    have h₂ := hasDerivAt_ramp_affine 16 (-(9 / 16)) u
    simp only [← sub_eq_add_neg] at h₂
    refine ((((hasDerivAt_ramp_affine (-16) (7 / 16) u).const_sub (-9 / 16)).sub
      h₂).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [windowCap]
    ring_nf
  have hx : ∀ u, HasDerivAt (fun u => windowCap ε u 0) (2 * deriv (shiftShare ε) u) u := fun u =>
    (((hs.differentiable (by simp) u).hasDerivAt.const_mul 2).const_add
      (-1)).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [windowCap])
  refine ⟨hcd, fun u h => ?_, fun u hu => ?_, fun u hu => ?_, fun u => by simp [windowCap],
    fun u hu => ?_, fun u hu v hv e => ?_⟩
  · have hd := (hcd.differentiable (by simp) u).hasDerivAt
    rw [h] at hd
    have hk : ∀ k, HasDerivAt (fun x => windowCap ε x k) 0 u := fun k => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u hd
    have e0 := (hk 0).unique (hx u)
    have e1 := (hk 1).unique (hy u)
    obtain ⟨-, a0, a1, -⟩ := deriv_ramp (-16 * u + 7 / 16)
    obtain ⟨-, b0, b1, -⟩ := deriv_ramp (16 * u - 9 / 16)
    rcases lt_or_ge u (7 / 256) with h7 | h7
    · rw [b0 (by linarith)] at e1
      linarith [a1 (by linarith)]
    rcases lt_or_ge (9 / 256) u with h9 | h9
    · rw [a0 (by linarith)] at e1
      linarith [b1 (by linarith)]
    linarith [deriv_shiftShare_pos hε.le (u := u) ⟨by linarith, by linarith⟩]
  · simp only [windowCap, shiftShare_of_le hε.le (u := u) (by linarith),
      ramp_of_ge (v := 7 / 16 - 16 * u) (by linarith),
      ramp_of_nonpos (v := 16 * u - 9 / 16) (by linarith)]
    ext k
    fin_cases k <;> simp
    ring
  · simp only [windowCap, shiftShare_of_ge hε.le (u := u) (by linarith),
      ramp_of_nonpos (v := 7 / 16 - 16 * u) (by linarith),
      ramp_of_ge (v := 16 * u - 9 / 16) (by linarith)]
    ext k
    fin_cases k <;> simp <;> ring
  · obtain ⟨u0, u1⟩ := hu
    obtain ⟨s0, s1⟩ := shiftShare_mem ε u
    have h0 := ramp_nonneg (7 / 16 - 16 * u)
    have h0' := ramp_nonneg (16 * u - 9 / 16)
    have h1 := ramp_le_max (7 / 16 - 16 * u)
    have h1' := ramp_le_max (16 * u - 9 / 16)
    simp only [windowCap_eq, bandPoint_apply]
    refine ⟨by rw [abs_le]; constructor <;> linarith, ?_, by linarith, fun h => ?_⟩
    · rcases le_total u (7 / 256) with h | h
      · rw [max_eq_left (by linarith)] at h1
        rw [ramp_of_nonpos (v := 16 * u - 9 / 16) (by linarith)]
        linarith
      · rw [ramp_of_nonpos (v := 7 / 16 - 16 * u) (by linarith)]
        rcases le_total (16 * u - 9 / 16) 0 with h' | h'
        · rw [ramp_of_nonpos h']; linarith
        · rw [max_eq_left h'] at h1'; linarith
    · rcases le_total u (7 / 256) with h' | h'
      · rw [max_eq_left (by linarith)] at h1
        rw [ramp_of_nonpos (v := 16 * u - 9 / 16) (by linarith)] at h
        rw [shiftShare_of_le hε.le (by linarith)]
        ring
      · rw [ramp_of_nonpos (v := 7 / 16 - 16 * u) (by linarith)] at h
        rcases le_total (16 * u - 9 / 16) 0 with h'' | h''
        · rw [ramp_of_nonpos h''] at h; norm_num at h
        · rw [max_eq_left h''] at h1'; linarith
  · by_contra hne
    wlog hlt : u < v generalizing u v
    · exact this v hv u hu e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have e0 : windowCap ε u 0 = windowCap ε v 0 := by rw [e]
    have e1 : windowCap ε u 1 = windowCap ε v 1 := by rw [e]
    have hxc : ContinuousOn (fun x => windowCap ε x 0) (Icc u v) :=
      fun x _ => (hx x).continuousAt.continuousWithinAt
    have hyc : ContinuousOn (fun x => windowCap ε x 1) (Icc u v) :=
      fun x _ => (hy x).continuousAt.continuousWithinAt
    rcases le_or_gt v (7 / 256) with h7 | h7
    · refine (strictMonoOn_of_deriv_pos (convex_Icc u v) hyc (fun x hx' => ?_)
        (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne e1
      rw [interior_Icc] at hx'
      obtain ⟨-, -, a1, -⟩ := deriv_ramp (-16 * x + 7 / 16)
      obtain ⟨-, b0, -, -⟩ := deriv_ramp (16 * x - 9 / 16)
      rw [(hy x).deriv, b0 (by linarith [hx'.2])]
      linarith [a1 (by linarith [hx'.2])]
    rcases le_or_gt (9 / 256) u with h9 | h9
    · refine (strictAntiOn_of_deriv_neg (convex_Icc u v) hyc (fun x hx' => ?_)
        (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne' e1
      rw [interior_Icc] at hx'
      obtain ⟨-, a0, -, -⟩ := deriv_ramp (-16 * x + 7 / 16)
      obtain ⟨-, -, b1, -⟩ := deriv_ramp (16 * x - 9 / 16)
      rw [(hy x).deriv, a0 (by linarith [hx'.1])]
      linarith [b1 (by linarith [hx'.1])]
    -- the share rises strictly somewhere between the two parameters
    have hm : StrictMonoOn (shiftShare ε) (Icc (7 / 256 - ε) (9 / 256 + ε)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hs.continuous.continuousOn fun x hx' =>
        deriv_shiftShare_pos hε.le (by rwa [interior_Icc] at hx')
    have hst : max u (7 / 256 - ε) < min v (9 / 256 + ε) :=
      max_lt (lt_min hlt (by linarith)) (lt_min (by linarith) (by linarith))
    have := hm ⟨le_max_right _ _, (hst.trans_le (min_le_right _ _)).le⟩
      ⟨(le_max_right _ _).trans hst.le, min_le_right _ _⟩ hst
    simp only [windowCap_eq, bandPoint_apply] at e0
    linarith [monotone_shiftShare hε.le (le_max_left u (7 / 256 - ε)),
      monotone_shiftShare hε.le (min_le_left v (9 / 256 + ε))]

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- The cap of the window. -/
theorem isBandCap_cap : IsBandCap (windowCap C.eps) :=
  isBandCap_windowCap C.eps_pos C.eps_le

/-- The time on the far component reflected across the two ends of the strip. -/
def reflect (T : ℝ) : ℝ := C.rho.toFun (1 - C.rho.symm.toFun T)

/-- The inverse parameter at the two ends. -/
theorem rho_symm_ends :
    C.rho.symm.toFun (41 / 256) = 1 / 2 ∧ C.rho.symm.toFun (279 / 256) = 1 := by
  constructor <;> apply C.rho.strictMono.injective <;>
    rw [show C.rho.toFun (C.rho.symm.toFun _) = _ from C.rho.toFun_symm _]
  · exact C.rho_half.symm
  · rw [show (1 : ℝ) = 0 + 1 by norm_num, C.rho.map_add_one, C.rho_zero]
    norm_num

/-- The reflection is smooth and decreasing, fixes the first end and carries the second to
`23/256`. -/
theorem reflect_props : ContDiff ℝ ∞ C.reflect ∧ (∀ T, deriv C.reflect T < 0) ∧
    C.reflect (41 / 256) = 41 / 256 ∧ C.reflect (279 / 256) = 23 / 256 := by
  obtain ⟨h2, h1⟩ := C.rho_symm_ends
  refine ⟨C.rho.smooth.comp (contDiff_const.sub C.rho.symm.smooth), fun T => ?_, ?_, ?_⟩
  · have h := (C.rho.differentiable (1 - C.rho.symm.toFun T)).hasDerivAt.comp T
      ((C.rho.symm.differentiable T).hasDerivAt.const_sub 1)
    rw [show deriv C.reflect T = _ from h.deriv, mul_neg, neg_lt_zero]
    exact mul_pos (C.rho.deriv_pos _) (C.rho.symm.deriv_pos _)
  · rw [reflect, h2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, C.rho_half]
  · rw [reflect, h1, sub_self, C.rho_zero]

/-- The height of the finger. -/
def fingerY (t : ℝ) : ℝ := windowHeight C.reflect t

/-- The height is smooth, does not fall and is `30 t - 15` and `30 t - 29` near the ends. -/
theorem fingerY_props : ContDiff ℝ ∞ C.fingerY ∧ Monotone C.fingerY ∧
    (∀ t, 480 * t ≤ 230 → C.fingerY t = 30 * t - 15) ∧
    (∀ t, 474 ≤ 480 * t → C.fingerY t = 30 * t - 29) := by
  obtain ⟨hr, hr', h2, h1⟩ := C.reflect_props
  refine ⟨contDiff_windowHeight hr, monotone_of_deriv_nonneg
    ((contDiff_windowHeight hr).differentiable (by simp))
    fun t => (deriv_windowHeight hr hr' t).1, fun t ht => ?_, fun t ht => ?_⟩
  · rw [fingerY, windowHeight, windowTime_of_le (by linarith), h2, ramp_of_ge (by linarith),
      ramp_of_nonpos (by linarith)]
    ring
  · rw [fingerY, windowHeight, windowTime_of_ge (by linarith), h1,
      ramp_of_nonpos (v := -30 * t + 231 / 16) (by linarith), ramp_of_ge (by linarith)]
    ring

/-- In the window the height stays in `[-1, 1]`. -/
theorem abs_fingerY_le {t : ℝ} (h : 224 ≤ 480 * t) (h' : t ≤ 1) : |C.fingerY t| ≤ 1 := by
  obtain ⟨-, hm, hl, hr⟩ := C.fingerY_props
  rw [abs_le]
  constructor
  · have := hm (show (224 / 480 : ℝ) ≤ t by linarith)
    rw [hl _ (by norm_num)] at this
    linarith
  · have := hm h'
    rw [hr 1 (by norm_num)] at this
    linarith

/-- The band sum on one period, with its framing. -/
theorem sumBand_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t =
        (spliceRaw (fun u => (D.a u, D.va u)) (fun u => (D.b u, D.vb u))
          (fun u => (D.φ (windowCap C.eps u), chartVertical D.φ (windowCap C.eps u)))
          (fun u => (D.φ (-windowCap C.eps u), chartVertical D.φ (-windowCap C.eps u)))
          (15 / 8 * t)).1 ∧
      D.sumFraming (windowCap C.eps) (windowCap C.eps) t =
        (spliceRaw (fun u => (D.a u, D.va u)) (fun u => (D.b u, D.vb u))
          (fun u => (D.φ (windowCap C.eps u), chartVertical D.φ (windowCap C.eps u)))
          (fun u => (D.φ (-windowCap C.eps u), chartVertical D.φ (-windowCap C.eps u)))
          (15 / 8 * t)).2 := by
  simp only [SlideData.sumCurve, SlideData.sumFraming, SlideData.sumBand, bandSplice,
    periodicContinuation_eq one_pos _ ht, and_self]

/-- **Before the window** the band sum runs along the first curve. -/
theorem sum_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : 480 * t ≤ 224) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t = D.a (1 + (C.fingerY t + 2) / 16) ∧
      D.sumFraming (windowCap C.eps) (windowCap C.eps) t = D.va (1 + (C.fingerY t + 2) / 16) := by
  rw [C.fingerY_props.2.2.1 t (by linarith),
    show 1 + (30 * t - 15 + 2) / 16 = 15 / 8 * t + 3 / 16 by ring]
  obtain ⟨e, e'⟩ := C.sumBand_eq ht
  rw [e, e', spliceRaw, if_pos (by linarith)]
  exact ⟨rfl, rfl⟩

/-- **Outside the inner part of the window** the band sum runs along the finger, framed by the
vertical. -/
theorem sum_outer {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : 224 < 480 * t)
    (h' : 480 * t ≤ 233 ∨ 471 ≤ 480 * t) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t =
        D.φ (bandPoint (windowX C.eps t) (C.fingerY t)) ∧
      D.sumFraming (windowCap C.eps) (windowCap C.eps) t =
        chartVertical D.φ (bandPoint (windowX C.eps t) (C.fingerY t)) := by
  obtain ⟨e, e'⟩ := C.sumBand_eq ht
  obtain ⟨-, -, hr2, hr1⟩ := C.reflect_props
  have hε := C.eps_pos.le
  have hε' := C.eps_le
  suffices hq : ∀ q : E3, q = bandPoint (windowX C.eps t) (C.fingerY t) →
      (D.φ q, chartVertical D.φ q) =
        (D.φ (bandPoint (windowX C.eps t) (C.fingerY t)),
          chartVertical D.φ (bandPoint (windowX C.eps t) (C.fingerY t))) by
    rcases h' with h' | h'
    · rw [e, e', spliceRaw, if_neg (by linarith), if_pos (by linarith), hq _ ?_]
      · exact ⟨rfl, rfl⟩
      rw [windowCap_eq, fingerY, windowHeight, windowTime_of_le h', hr2,
        windowX_of_left hε (by linarith),
        ramp_of_nonpos (v := 16 * (15 / 8 * t - 7 / 8) - 9 / 16) (by linarith),
        ramp_of_nonpos (v := 30 * t - 473 / 16) (by linarith),
        show 7 / 16 - 16 * (15 / 8 * t - 7 / 8) = -30 * t + 231 / 16 by ring]
      congr 1
      ring
    · rw [e, e', spliceRaw, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        hq _ ?_]
      · exact ⟨rfl, rfl⟩
      rw [fingerY, windowHeight, windowTime_of_ge h', hr1, windowX_of_right hε (by linarith),
        ramp_of_nonpos (v := -30 * t + 231 / 16) (by linarith), windowCap_eq,
        ramp_of_nonpos (v := 7 / 16 - 16 * (15 / 8 * t - 29 / 16)) (by linarith),
        show 16 * (15 / 8 * t - 29 / 16) - 9 / 16 = 30 * t - 473 / 16 by ring]
      ext k
      fin_cases k <;> simp [bandPoint] <;> ring
  rintro q rfl
  rfl

/-- The framing of the band sum in the inner part: the framing of the second curve or, near the
caps, the vertical. -/
def innerFraming (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (windowX C.eps t = 1 ∧ v = D.vb (windowTime t)) ∨
    ∃ k : ℤ, windowTime t - k ∈ Icc (22 / 256 : ℝ) (42 / 256) ∧
      v = chartVertical D.φ (bandPoint (windowX C.eps t) (2 - 16 * (windowTime t - k)))

/-- A point over the middle of the side lies in the level through the parallel. -/
theorem G_side {T : ℝ} (k : ℤ) (hT : T - k ∈ Icc (5 / 64 : ℝ) (11 / 64)) (x : ℝ) :
    C.G (T, D.width, x - 1) = D.φ (bandPoint x (2 - 16 * (T - k))) := by
  rw [show T = T - k + k by ring, C.periodic_G_int, C.side_G _ hT, bandPoint]
  congr 1
  ext i
  fin_cases i <;> simp

/-- **In the inner part of the window** the band sum runs in the level through the parallel. -/
theorem sum_inner {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : 480 * t ∈ Icc (231 : ℝ) 473) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t =
        C.G (windowTime t, D.width, windowX C.eps t - 1) ∧
      C.innerFraming t (D.sumFraming (windowCap C.eps) (windowCap C.eps) t) := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨e, e'⟩ := C.sumBand_eq ht
  have hε := C.eps_pos.le
  have hε' := C.eps_le
  have hb : ∀ u, C.G (u, D.width, (1 : ℝ) - 1) = D.b u := fun u => by simp [C.annulus_G]
  rw [e, e', spliceRaw, if_neg (by linarith)]
  rcases lt_or_ge (480 * t) 234 with h2 | h2
  · -- the lower corner
    rw [if_pos (by linarith)]
    have hT : windowTime t - ((0 : ℤ) : ℝ) ∈ Icc (22 / 256 : ℝ) (42 / 256) := by
      have := windowTime_le_add (ε := 1 / 256) (by norm_num) le_rfl (t := t) (by linarith)
      push_cast
      exact ⟨by linarith [(windowTime_mem t).1], by linarith⟩
    have hc : windowCap C.eps (15 / 8 * t - 7 / 8) =
        bandPoint (windowX C.eps t) (2 - 16 * (windowTime t - ((0 : ℤ) : ℝ))) := by
      rw [windowCap_eq, windowX_of_left hε (by linarith), windowTime,
        ramp_of_ge (v := -30 * t + 471 / 16) (by linarith),
        ramp_of_nonpos (v := 7 / 16 - 16 * (15 / 8 * t - 7 / 8)) (by linarith),
        show 16 * (15 / 8 * t - 7 / 8) - 9 / 16 = 30 * t - 233 / 16 by ring]
      congr 1
      push_cast
      ring
    refine ⟨?_, .inr ⟨0, hT, ?_⟩⟩
    · simp only
      rw [hc, C.G_side 0 ⟨by linarith [hT.1], by linarith [hT.2]⟩]
    · simp only [hc]
  rcases le_or_gt (480 * t) 470 with h3 | h3
  · -- along the second curve
    have hX : windowX C.eps t = 1 := windowX_of_middle hε (by linarith) (by linarith)
    have hT := windowTime_of_middle h2 h3
    split_ifs with h4 h5
    · obtain ⟨ea, ev⟩ := D.side_b (15 / 8 * t - 3 / 4) ⟨by linarith, by linarith⟩
      have hc : windowCap C.eps (15 / 8 * t - 7 / 8) =
          !₂[1, 2 - 16 * (15 / 8 * t - 3 / 4), 0] := by
        rw [(C.isBandCap_cap).eq_of_ge _ (by linarith)]
        ext k
        fin_cases k <;> simp
        ring
      refine ⟨?_, .inl ⟨hX, ?_⟩⟩
      · simp only [hX, hb, hT, hc, ea]
      · simp only [hT, hc, ev]
    · exact ⟨by simp only [hX, hb, hT], .inl ⟨hX, by simp only [hT]⟩⟩
    · obtain ⟨ea, ev⟩ := D.side_b (15 / 8 * t - 7 / 4) ⟨by linarith, by linarith⟩
      have hc : -windowCap C.eps (15 / 8 * t - 29 / 16) =
          !₂[1, 2 - 16 * (15 / 8 * t - 7 / 4), 0] := by
        rw [(C.isBandCap_cap).neg_of_le (by linarith)]
        ext k
        fin_cases k <;> simp
        ring
      have hper : 15 / 8 * t - 3 / 4 = 15 / 8 * t - 7 / 4 + 1 := by ring
      refine ⟨?_, .inl ⟨hX, ?_⟩⟩
      · simp only [hX, hb, hT, hc, hper, D.periodic_b _, ea]
      · simp only [hT, hc, hper, D.periodic_vb _, ev]
  · -- the upper corner
    rw [if_neg (by linarith), if_neg (by linarith)]
    have hT : windowTime t - ((1 : ℤ) : ℝ) ∈ Icc (22 / 256 : ℝ) (42 / 256) := by
      have := sub_le_windowTime (ε := 1 / 256) (by norm_num) le_rfl (t := t) (by linarith)
      push_cast
      exact ⟨by linarith, by linarith [(windowTime_mem t).2]⟩
    have hc : -windowCap C.eps (15 / 8 * t - 29 / 16) =
        bandPoint (windowX C.eps t) (2 - 16 * (windowTime t - ((1 : ℤ) : ℝ))) := by
      rw [windowX_of_right hε (by linarith), windowTime,
        ramp_of_ge (v := 30 * t - 233 / 16) (by linarith), windowCap_eq,
        ramp_of_nonpos (v := 16 * (15 / 8 * t - 29 / 16) - 9 / 16) (by linarith),
        show 7 / 16 - 16 * (15 / 8 * t - 29 / 16) = -30 * t + 471 / 16 by ring]
      ext k
      fin_cases k <;> simp [bandPoint] <;> ring
    refine ⟨?_, .inr ⟨1, hT, ?_⟩⟩
    · simp only
      rw [hc, C.G_side 1 ⟨by linarith [hT.1], by linarith [hT.2]⟩]
    · simp only [hc]

end SlideWindow

end Kirby.SlideHandlebody

end

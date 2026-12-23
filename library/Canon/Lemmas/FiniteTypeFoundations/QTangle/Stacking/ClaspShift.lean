import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Tangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Model
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# One clasp with its two hooks shifted apart

In the cube a clasp is the image of one curve `(Q, Y, H)` and of `(-Q, Y, -H)`. Moving the first
sideways by `λ d` and the second in the opposite direction, and turning the framing towards the
viewer, gives for `0 ≤ λ ≤ 1` framed tangles isotopic to the clasp; for `λ = 1` the minimum of the
top arc is outside the bottom arc and the two crossings lie at two heights.

## Main definitions and results

* `FiniteTypeFoundations.Clasp.stageTangle`: the shifted clasp.
* `FiniteTypeFoundations.Clasp.freeEndIsotopic_stageTangle`: the isotopy.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations.Clasp

variable {T T' l : ℝ}

theorem hookRise_neg (T : ℝ) : hookRise (-T) = hookRise T := by
  rw [hookRise, hookRise, hookSide_neg]; ring

theorem hookSide_pos (h : 0 < T) : 0 < hookSide T := by
  rcases le_or_gt 1 T with h' | h'
  · rw [hookSide_of_ge h']; exact one_pos
  · exact hookSide_zero ▸ hookSide_lt (by norm_num) h'.le h

theorem hookRise_zero : hookRise 0 = -1 := by
  rw [hookRise, zero_mul, zero_sub]

theorem hookRise_lt (h : 0 ≤ T) (hlt : T < T') : hookRise T < hookRise T' := by
  have h' := hookSide_pos (h.trans_lt hlt)
  have := monotone_hookSide hlt.le
  simp only [hookRise]
  nlinarith [mul_le_mul_of_nonneg_left this h]

theorem hookHeight_lt_of_lt (hl : l ∈ Ioc (0 : ℝ) (1 / 3)) (hlt : hookRise T < hookRise T') :
    hookHeight T l < hookHeight T' l := by
  rcases le_or_gt 0 (hookRise T) with h | h
  · exact hookHeight_lt hl h hlt
  rcases le_or_gt (hookRise T') 0 with h' | h'
  · rw [hookHeight_of_nonpos h.le, hookHeight_of_nonpos h']
    nlinarith [mul_lt_mul_of_pos_right hlt hl.1]
  · have s0 := smoothTransition.nonneg (hookRise T')
    have hm : 0 < l + (1 / 3 - l) * smoothTransition (hookRise T') := by nlinarith [hl.1, hl.2]
    rw [hookHeight_of_nonpos h.le]
    simp only [hookHeight]
    nlinarith [mul_pos h' hm, mul_neg_of_neg_of_pos h hl.1]

/-- The height over the middle of the cube of the point `T` of the middle line of a hook. -/
def height (T : ℝ) : ℝ :=
  hookHeight T (1 / 4)

/-- The angle in the plane of the pairs of the middle line of a top hook. -/
def phase (T : ℝ) : ℝ :=
  π / 4 * (1 - outward T)

/-- The part of the shift that a point of a hook makes. -/
def fall (T : ℝ) : ℝ :=
  1 - smoothTransition (hookRise T - 1)

/-- The shift of a hook. -/
def shiftSize : ℝ :=
  √2 / 16 * (1 + hookSide (1 / 2))

/-- The first coordinate of a top hook shifted by the part `u` of the shift. -/
def horiz (u T : ℝ) : ℝ :=
  hookSide T * cos (phase T) / 4 - u * shiftSize * fall T

/-- The depth of a point of a hook. -/
def depth (T : ℝ) : ℝ :=
  hookSide T * sin (phase T) / 4

theorem contDiff_height : ContDiff ℝ ∞ height := by
  have hS := smoothTransition.contDiff (n := ⊤).comp contDiff_hookRise
  exact contDiff_const.mul
    (contDiff_hookRise.mul (contDiff_const.add (contDiff_const.mul hS)))

theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  contDiff_const.mul (contDiff_const.sub contDiff_outward)

theorem contDiff_fall : ContDiff ℝ ∞ fall :=
  contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_hookRise.sub contDiff_const))

theorem contDiff_horiz : ContDiff ℝ ∞ fun p : ℝ × ℝ => horiz p.1 p.2 :=
  (((contDiff_hookSide.comp contDiff_snd).mul
    ((contDiff_phase.comp contDiff_snd).cos)).div_const _).sub
    ((contDiff_fst.mul contDiff_const).mul (contDiff_fall.comp contDiff_snd))

theorem contDiff_depth : ContDiff ℝ ∞ depth :=
  (contDiff_hookSide.mul contDiff_phase.sin).div_const _

theorem height_neg (T : ℝ) : height (-T) = height T := by
  rw [height, height, hookHeight, hookHeight, hookRise_neg]

theorem height_zero : height 0 = -(3 / 20) := by
  rw [height, hookHeight_of_nonpos (by rw [hookRise_zero]; norm_num), hookRise_zero]
  norm_num

theorem height_lt (h : 0 ≤ T) (hlt : T < T') : height T < height T' :=
  hookHeight_lt_of_lt ⟨by norm_num, by norm_num⟩ (hookRise_lt h hlt)

theorem height_six : height 6 = 1 := by
  have h : hookRise 6 = 5 := by rw [hookRise, hookSide_of_ge (by norm_num)]; norm_num
  rw [height, hookHeight_of_one_le (by rw [h]; norm_num), h]
  norm_num

/-- The height is one-to-one up to the sign of the parameter. -/
theorem abs_eq_of_height_eq (h : height T = height T') : |T| = |T'| := by
  have hh : ∀ T, height |T| = height T := fun T => by
    rcases abs_choice T with e | e <;> rw [e]
    exact height_neg T
  rw [← hh T, ← hh T'] at h
  rcases lt_trichotomy |T| |T'| with e | e | e
  · exact absurd h (height_lt (abs_nonneg T) e).ne
  · exact e
  · exact absurd h (height_lt (abs_nonneg T') e).ne'

theorem height_neg_iff : height T < 0 ↔ |T| < 1 := by
  have h1 : height 1 = 0 := by
    rw [height, hookHeight_of_nonpos] <;> simp [hookRise, hookSide_of_ge le_rfl]
  have hh : height |T| = height T := by
    rcases abs_choice T with e | e <;> rw [e]
    exact height_neg T
  rw [← hh, ← h1]
  refine ⟨fun h => ?_, height_lt (abs_nonneg T)⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with e | e
  · linarith [height_lt zero_le_one e]
  · rw [← e] at h; exact lt_irrefl _ h

/-- Below the height `1/5` the hook is in its plane and makes the whole shift. -/
theorem hookRise_lt_one_of_height_lt (h : height T < 1 / 5) : hookRise T < 1 := by
  by_contra h'
  rw [height, hookHeight_of_one_le (not_lt.1 h')] at h
  linarith [not_lt.1 h']

theorem abs_height_lt (h : hookRise T < 1) : |height T| < 1 / 5 :=
  abs_lt.2 (hookHeight_mem ⟨by norm_num, by norm_num⟩ h)

theorem phase_eq (h : hookRise T < 1) : phase T = π / 4 := by
  rw [phase, outward_of_le (by linarith)]; ring

theorem fall_eq (h : hookRise T < 1) : fall T = 1 := by
  rw [fall, smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem horiz_eq (u : ℝ) (h : hookRise T < 1) :
    horiz u T = √2 / 8 * hookSide T - u * shiftSize := by
  rw [horiz, phase_eq h, fall_eq h, cos_pi_div_four]; ring

theorem depth_eq (h : hookRise T < 1) : depth T = √2 / 8 * hookSide T := by
  rw [depth, phase_eq h, sin_pi_div_four]; ring

theorem cos_phase_pos (T : ℝ) : 0 < cos (phase T) ∧ 0 ≤ sin (phase T) := by
  have h0 := smoothTransition.nonneg (hookRise T - 2)
  have h1 := smoothTransition.le_one (hookRise T - 2)
  have hp := pi_pos
  constructor
  · refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> simp only [phase, outward] <;> nlinarith
  · refine sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> simp only [phase, outward] <;> nlinarith

theorem shiftSize_mem : shiftSize ∈ Ioo (√2 / 16) (√2 / 8) := by
  have h0 := hookSide_pos (T := 1 / 2) (by norm_num)
  have h1 := (abs_lt.1 (abs_hookSide_lt (T := 1 / 2) (by norm_num [abs_lt]))).2
  have h2 : 0 < √2 := by positivity
  constructor <;> simp only [shiftSize] <;> nlinarith

/-! ### Velocities -/

theorem hasDerivAt_hookParam (t : ℝ) : HasDerivAt hookParam 12 t := by
  have h := (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul 6
  norm_num at h
  exact h

theorem deriv_height_pos (h : 0 < T) : 0 < deriv height T := by
  obtain ⟨k, hk, hd⟩ := exists_hasDerivAt_hookHeight (l := 1 / 4) ⟨by norm_num, by norm_num⟩ h.ne'
  have e : deriv height T = k := hd.deriv
  have hmono : MonotoneOn height (Ici 0) := fun x hx y _ hxy => by
    rcases hxy.lt_or_eq with h | h
    · exact (height_lt hx h).le
    · rw [h]
  have := hmono.derivWithin_nonneg (x := T)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds h)] at this
  rw [e] at this ⊢
  exact lt_of_le_of_ne this hk.symm

theorem deriv_height_neg (h : T < 0) : deriv height T < 0 := by
  have e : deriv (fun x => height (-x)) T = deriv height T := by simp only [height_neg]
  rw [deriv_comp_neg] at e
  linarith [deriv_height_pos (neg_pos.2 h)]

theorem deriv_height_ne_zero (h : T ≠ 0) : deriv height T ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (deriv_height_neg h).ne
  · exact (deriv_height_pos h).ne'

theorem eventually_hookRise_lt (h : hookRise T < 1) : ∀ᶠ x in 𝓝 T, hookRise x < 1 :=
  contDiff_hookRise.continuous.continuousAt.eventually_lt_const h

theorem deriv_horiz_depth (u : ℝ) (h : hookRise T < 1) :
    deriv (horiz u) T = √2 / 8 * deriv hookSide T ∧
      deriv depth T = √2 / 8 * deriv hookSide T := by
  have hC := ((contDiff_hookSide.differentiable (by simp) T).hasDerivAt).const_mul (√2 / 8)
  refine ⟨(hC.sub_const (u * shiftSize)).congr_of_eventuallyEq ?_ |>.deriv,
    (hC.congr_of_eventuallyEq ?_).deriv⟩
  · filter_upwards [eventually_hookRise_lt h] with x hx using horiz_eq u hx
  · filter_upwards [eventually_hookRise_lt h] with x hx using depth_eq hx

/-! ### The tangles -/

/-- The part of the shift at the time `s`. -/
def stageOf (s : ℝ) : ℝ :=
  smoothTransition s

/-- The sign of the `i`-th component of a clasp. -/
def sign (i : Fin (1 + 1)) : ℝ :=
  if i = 0 then 1 else -1

theorem sign_eq_or (i : Fin (1 + 1)) : sign i = 1 ∨ sign i = -1 := by
  fin_cases i <;> simp [sign]

theorem sign_eq_faceSign (a : ArcIndex 1 1) : sign (finSumFinEquiv a) = faceSign a := by
  rcases a with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> simp [sign, faceSign] <;> decide

/-- The point at the parameter `t` of the `i`-th component at the time `s`. -/
def curve (i : Fin (1 + 1)) (s t : ℝ) : ℝ × ℝ × ℝ :=
  (sign i * horiz (stageOf s) (hookParam t) + 1, depth (hookParam t),
    sign i * height (hookParam t) + 1)

/-- The framing at the parameter `t` of the `i`-th component at the time `s`. -/
def frame (i : Fin (1 + 1)) (s t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - stageOf s) * (sign i * (discScale (hookParam t) * sin (phase (hookParam t)))),
    -((1 - stageOf s) * (discScale (hookParam t) * cos (phase (hookParam t))) + stageOf s), 0)

theorem stageOf_mem (s : ℝ) : stageOf s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩

theorem contDiff_curve (i : Fin (1 + 1)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => curve i p.1 p.2 := by
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => hookParam p.2 := by unfold hookParam; fun_prop
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => stageOf p.1 := smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.mul (contDiff_horiz.comp (hS.prodMk hT))).add contDiff_const).prodMk
    ((contDiff_depth.comp hT).prodMk
      ((contDiff_const.mul (contDiff_height.comp hT)).add contDiff_const))

theorem contDiff_frame (i : Fin (1 + 1)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => frame i p.1 p.2 := by
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => hookParam p.2 := by unfold hookParam; fun_prop
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => stageOf p.1 := smoothTransition.contDiff.comp contDiff_fst
  have hD := contDiff_discScale.comp hT
  have hP := contDiff_phase.comp hT
  exact ((contDiff_const.sub hS).mul (contDiff_const.mul (hD.mul hP.sin))).prodMk
    (((((contDiff_const.sub hS).mul (hD.mul hP.cos)).add hS).neg).prodMk contDiff_const)

theorem hasDerivAt_curve (i : Fin (1 + 1)) (s t : ℝ) :
    HasDerivAt (curve i s)
      (sign i * (deriv (horiz (stageOf s)) (hookParam t) * 12),
        deriv depth (hookParam t) * 12, sign i * (deriv height (hookParam t) * 12)) t := by
  have hp := hasDerivAt_hookParam t
  have h1 : ContDiff ℝ ∞ (horiz (stageOf s)) := by
    have h := contDiff_horiz.comp (contDiff_prodMk_right (stageOf s) : ContDiff ℝ ∞ _)
    exact h
  have key : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun x => f (hookParam x)) (deriv f (hookParam t) * 12) t := fun {f} hf =>
    (hf.differentiable (by simp) (hookParam t)).hasDerivAt.comp t hp
  exact (((key h1).const_mul (sign i)).add_const 1).prodMk
    ((key contDiff_depth).prodMk (((key contDiff_height).const_mul (sign i)).add_const 1))

theorem curve_mem_openBox (i : Fin (1 + 1)) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    curve i s t ∈ TangleB.openBox 2 2 := by
  set T := hookParam t
  obtain ⟨hu0, hu1⟩ := stageOf_mem s
  obtain ⟨hd0, hd1⟩ := shiftSize_mem
  have hf0 : 0 ≤ fall T ∧ fall T ≤ 1 := by
    have := smoothTransition.nonneg (hookRise T - 1)
    have := smoothTransition.le_one (hookRise T - 1)
    constructor <;> simp only [fall] <;> linarith
  have hC := abs_le.1 (abs_hookSide_le T)
  have h2 : 0 < √2 := by positivity
  have h22 : √2 < 3 / 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hsh : 0 ≤ stageOf s * shiftSize * fall T ∧ stageOf s * shiftSize * fall T ≤ 1 / 4 := by
    have a := mul_le_mul hu1 (show shiftSize ≤ 1 / 4 by linarith) (by linarith) zero_le_one
    refine ⟨mul_nonneg (mul_nonneg hu0 (by linarith)) hf0.1, ?_⟩
    exact (mul_le_of_le_one_right (mul_nonneg hu0 (by linarith)) hf0.2).trans (by linarith)
  have hx : |horiz (stageOf s) T| < 1 := abs_lt.2 (by
    constructor <;> simp only [horiz] <;>
      nlinarith [cos_le_one (phase T), (cos_phase_pos T).1])
  have hy : |depth T| < 1 := abs_lt.2 (by
    constructor <;> simp only [depth] <;> nlinarith [sin_le_one (phase T), (cos_phase_pos T).2])
  have hz : |height T| < 1 := by
    rcases lt_or_ge (hookRise T) 1 with h | h
    · linarith [abs_height_lt h]
    · rw [height, hookHeight_of_one_le h, abs_of_nonneg (by linarith)]
      linarith [hookRise_le_five ht]
  have hs : |sign i| = 1 := by rcases sign_eq_or i with h | h <;> simp [h]
  have hx' : |sign i * horiz (stageOf s) T| < 1 := by rwa [abs_mul, hs, one_mul]
  have hz' : |sign i * height T| < 1 := by rwa [abs_mul, hs, one_mul]
  rw [abs_lt] at hx' hy hz'
  show 0 < sign i * horiz (stageOf s) T + 1 ∧ sign i * horiz (stageOf s) T + 1 < 2 ∧
    -1 < depth T ∧ depth T < 1 ∧ 0 < sign i * height T + 1 ∧ sign i * height T + 1 < 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem curve_end (i : Fin (1 + 1)) (s : ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    curve i s t ∈ TangleB.endLines 2 2 ∧ frame i s t = (0, -1, 0) := by
  set T := hookParam t
  have hT : |T| = 6 := by rcases ht with rfl | rfl <;> norm_num [T, hookParam]
  have hR : hookRise T = 5 := by rw [hookRise_eq (by rw [hT]; norm_num), hT]; norm_num
  have ho : outward T = 1 := outward_of_ge (by rw [hR]; norm_num)
  have hH : height T = 1 := by
    rw [height, hookHeight_of_one_le (by rw [hR]; norm_num), hR]; norm_num
  have hf : fall T = 0 := by
    rw [fall, hR, smoothTransition.one_of_one_le (by norm_num), sub_self]
  have hp : phase T = 0 := by rw [phase, ho, sub_self, mul_zero]
  have hC := abs_le.1 (abs_hookSide_le T)
  have hd : discScale T = 1 := by rw [discScale, ho]; norm_num
  refine ⟨?_, ?_⟩
  · show 0 < sign i * horiz (stageOf s) T + 1 ∧ sign i * horiz (stageOf s) T + 1 < 2 ∧
      depth T = 0 ∧ (sign i * height T + 1 = 0 ∨ sign i * height T + 1 = 2)
    simp only [horiz, depth, hf, hp, hH, cos_zero, sin_zero]
    rcases sign_eq_or i with h | h <;> rw [h] <;>
      refine ⟨by linarith, by linarith, by ring, ?_⟩ <;> norm_num
  · simp [frame, show hookParam t = T from rfl, hp, hd]

/-- The shifted hooks do not meet. -/
theorem curve_injective {i i' : Fin (1 + 1)} {s t t' : ℝ}
    (h : curve i s t = curve i' s t') : i = i' ∧ t = t' := by
  set T := hookParam t
  set T' := hookParam t'
  simp only [curve, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨hx, hy, hz⟩ := h
  by_cases hi : i = i'
  · subst hi
    refine ⟨rfl, hookParam_injective ?_⟩
    have hs : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
    have habs := abs_eq_of_height_eq (mul_left_cancel₀ hs hz)
    rcases abs_eq_abs.1 habs with e | e
    · exact e
    · have hx' := mul_left_cancel₀ hs hx
      simp only [horiz] at hx' ⊢
      rw [show hookParam t = -hookParam t' from e] at hx' ⊢
      simp only [phase, fall, outward, hookRise_neg, hookSide_neg] at hx'
      have hc := (cos_phase_pos (hookParam t')).1
      simp only [phase, outward] at hc
      have h0 : hookSide (hookParam t') = 0 :=
        mul_right_cancel₀ hc.ne' (show hookSide (hookParam t') * _ = 0 * _ by linarith)
      suffices hookParam t' = 0 by linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hookSide_pos (neg_pos.2 hlt)
        rw [hookSide_neg, h0] at this
        linarith
      · exact (hookSide_pos hlt).ne' h0
  · exfalso
    have hs : sign i' = -sign i := by
      fin_cases i <;> fin_cases i' <;> simp_all [sign]
    have hs0 : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
    rw [hs] at hx hz
    have hH : height T = -height T' := mul_left_cancel₀ hs0 (by linarith)
    have hR : hookRise T < 1 ∧ hookRise T' < 1 := by
      constructor <;> by_contra hc <;> rw [not_lt] at hc
      · have e : height T = hookRise T / 5 := hookHeight_of_one_le hc
        rcases lt_or_ge (hookRise T') 1 with h | h
        · linarith [(abs_lt.1 (abs_height_lt h)).1]
        · have : height T' = hookRise T' / 5 := hookHeight_of_one_le h
          linarith
      · have e : height T' = hookRise T' / 5 := hookHeight_of_one_le hc
        rcases lt_or_ge (hookRise T) 1 with h | h
        · linarith [(abs_lt.1 (abs_height_lt h)).1]
        · have : height T = hookRise T / 5 := hookHeight_of_one_le h
          linarith
    have hx' : horiz (stageOf s) T = -horiz (stageOf s) T' := mul_left_cancel₀ hs0 (by linarith)
    rw [horiz_eq _ hR.1, horiz_eq _ hR.2] at hx'
    rw [depth_eq hR.1, depth_eq hR.2] at hy
    obtain ⟨hu0, hu1⟩ := stageOf_mem s
    obtain ⟨hd0, hd1⟩ := shiftSize_mem
    have h2 : 0 < √2 / 8 := by positivity
    have hC : hookSide T = hookSide T' := mul_left_cancel₀ h2.ne' hy
    have hlt : |hookSide T| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have key : ∀ T, |hookSide T| < 1 → height T < 0 := fun T h => height_neg_iff.2 (by
      by_contra hc
      rcases le_abs.1 (not_lt.1 hc) with h' | h'
      · simp [hookSide_of_ge h'] at h
      · simp [hookSide_of_le (show T ≤ -1 by linarith)] at h)
    linarith [key T hlt, key T' (hC ▸ hlt)]

theorem frame_not_tangent (i : Fin (1 + 1)) (s t c : ℝ) :
    frame i s t ≠ c • deriv (curve i s) t := by
  intro h
  set T := hookParam t
  rw [(hasDerivAt_curve i s t).deriv] at h
  simp only [frame, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨hu0, hu1⟩ := stageOf_mem s
  obtain ⟨hc, hsn⟩ := cos_phase_pos T
  obtain ⟨hD, -⟩ := discScale_mem T
  have hpos : 0 < (1 - stageOf s) * (discScale T * cos (phase T)) + stageOf s := by
    rcases hu0.lt_or_eq with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 hu1) (mul_nonneg (show 0 ≤ discScale T by linarith) hc.le)]
    · nlinarith [mul_pos (show 0 < discScale T by linarith) hc]
  have hs : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
  by_cases hT : T = 0
  · obtain ⟨e1, e2⟩ := deriv_horiz_depth (T := T) (stageOf s) (by
      rw [hT, hookRise_zero]; norm_num)
    rw [show hookParam t = T from rfl, e1] at hx
    rw [show hookParam t = T from rfl, e2] at hy
    have e : (1 - stageOf s) * (discScale T * sin (phase T)) =
        -((1 - stageOf s) * (discScale T * cos (phase T)) + stageOf s) :=
      mul_left_cancel₀ hs (by linear_combination hx - sign i * hy)
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (mul_nonneg (show 0 ≤ discScale T by linarith) hsn)]
  · have h0 : c = 0 := by
      rcases mul_eq_zero.1 hz.symm with h | h
      · exact h
      · exact absurd h (mul_ne_zero hs (mul_ne_zero (deriv_height_ne_zero hT) (by norm_num)))
    rw [h0, zero_mul] at hy
    linarith

theorem deriv_curve_ne_zero (i : Fin (1 + 1)) (s t : ℝ) : deriv (curve i s) t ≠ 0 := by
  intro h
  have hs : sign i ≠ 0 := by rcases sign_eq_or i with h | h <;> norm_num [h]
  rw [(hasDerivAt_curve i s t).deriv] at h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨hx, -, hz⟩ := h
  by_cases hT : hookParam t = 0
  · rw [(deriv_horiz_depth _ (by rw [hT, hookRise_zero]; norm_num)).1, hT] at hx
    have := mul_pos (show (0 : ℝ) < √2 / 8 by positivity) deriv_hookSide_zero_pos
    exact (mul_ne_zero hs (mul_ne_zero this.ne' (by norm_num))) hx
  · exact mul_ne_zero hs (mul_ne_zero (deriv_height_ne_zero hT) (by norm_num)) hz

/-- The clasp with the part `stageOf s` of the shift. -/
def stageTangle (s : ℝ) : FramedTangleB (1 + 1) 0 where
  width := 2
  height := 2
  width_pos := two_pos
  height_pos := two_pos
  arc i := curve i s
  circle j := j.elim0
  arc_contDiff i := by
    have h := (contDiff_curve i).comp (contDiff_prodMk_right s : ContDiff ℝ ∞ _)
    exact h
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ := deriv_curve_ne_zero i s t
  circle_deriv_ne_zero j := j.elim0
  arc_injective _ _ _ _ _ _ h := curve_injective h
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox i _ ht := curve_mem_openBox i s ht
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := (curve_end i s (.inl rfl)).1
  arc_one_mem i := (curve_end i s (.inr rfl)).1
  arcFrame i := frame i s
  circleFrame j := j.elim0
  arcFrame_not_tangent i t _ := frame_not_tangent i s t
  arcFrame_zero i := (curve_end i s (.inl rfl)).2
  arcFrame_one i := (curve_end i s (.inr rfl)).2
  arcFrame_contDiff i := by
    have h := (contDiff_frame i).comp (contDiff_prodMk_right s : ContDiff ℝ ∞ _)
    exact h
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

theorem isBlackboard_stageTangle : (stageTangle 1).IsBlackboard := by
  refine ⟨fun i t _ => ?_, fun j => j.elim0⟩
  simp [stageTangle, frame, stageOf]

/-- **The clasp is isotopic to the shifted one**, every component keeping its number. -/
theorem freeEndIsotopic_stageTangle {S : FramedTangleB (1 + 1) 0} (hw : S.width = 2)
    (hh : S.height = 2)
    (hS : ∀ a, S.arc (finSumFinEquiv a) = (fun t => Knot.coords3 (claspCore a t) + (1, 0, 1)) ∧
      S.arcFrame (finSumFinEquiv a) = fun t => Knot.coords3 (claspFrame a t)) :
    S.FreeEndIsotopic (stageTangle 1) := by
  have hF : FramedTangleB.IsSmoothFamily stageTangle :=
    ⟨⟨fun _ => rfl, fun _ => rfl, contDiff_curve, fun j => j.elim0⟩, contDiff_frame,
      fun j => j.elim0⟩
  have hu : stageOf 0 = 0 := smoothTransition.zero
  have e : ∀ a : ArcIndex 1 1, (∀ t, S.arc (finSumFinEquiv a) t = curve (finSumFinEquiv a) 0 t) ∧
      ∀ t, S.arcFrame (finSumFinEquiv a) t = frame (finSumFinEquiv a) 0 t := by
    intro a
    obtain ⟨h1, h2⟩ := hS a
    constructor <;> intro t
    · rw [h1]
      rcases a with i | i <;> obtain rfl := Subsingleton.elim i 0 <;>
        simp [curve, sign_eq_faceSign, hu, horiz, depth, height, claspCore, claspTube, handlePoint,
          hookSize, pair, faceSign, Clasp.angle, phase, Knot.coords3, neg_mul,
          -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right] <;>
        ring_nf <;> simp
    · rw [h2]
      rcases a with i | i <;> obtain rfl := Subsingleton.elim i 0 <;>
        simp [frame, sign_eq_faceSign, hu, claspFrame, faceSign, Clasp.angle, phase, Knot.coords3,
          neg_mul, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right] <;>
        ring_nf
  refine ⟨S, FramedTangleB.IsRescaling.refl S, stageTangle, hF, ?_, FramedTangleB.IsReparam.refl _⟩
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun j => j.elim0,
    ⟨hw, hh, fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t _ => ?_⟩, fun j => j.elim0⟩,
    fun i t _ => ?_, fun j => j.elim0⟩
  · obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := 1) (n := 1)).surjective i
    exact ((e a).1 t).symm
  · obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := 1) (n := 1)).surjective i
    exact ((e a).2 t).symm

end FiniteTypeFoundations.Clasp

end

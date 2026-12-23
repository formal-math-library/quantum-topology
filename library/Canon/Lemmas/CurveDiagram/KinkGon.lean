/-
The kink of the kinked loop as a chain, for the example of a gon at a corner that is not marked.
-/
import Canon.Skein.Diagram.KChain
import Canon.Lemmas.CurveDiagram.GonExamples

/-!
# The kink of the kinked loop

The kinked loop `CurveDiagram.kinkedLoop` is the limaçon `s ↦ exp (2πis) + exp (2πis) ^ 2` in the
plane with the marked point `1`.  Between the parameters `1 / 3` and `2 / 3` it runs round its
small loop, the kink, from the crossing `-1` back to it.  This file has the material for the
statement that the kink is a monogon whose corner, at the crossing, is not a marked point.

* General tool: `CurveDiagram.injective_trans_trans_of_re`, a corner made of a path up to a
  vertical line, a path on the line and a path from the line on, has no double point.
* The kink lies in the closed disc of centre `-1` and radius `1`
  (`CurveDiagram.curve_kinkedLoop_mem_closedBall`), below the real axis in its first half and
  above it in its second half, and its real part is injective on each half.
* `CurveDiagram.kinkChain`: the kink as a `1`-chain; `CurveDiagram.kinkTurn`: the arc along the
  vertical chord from the point of parameter `7 / 12` to the point of parameter `5 / 12`, which
  rounds its corner (`CurveDiagram.injective_corner_kinkTurn`); the loop along this arc
  contracts away from the marked point (`CurveDiagram.exists_homotopy_kinkTurn`).
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-! ### A corner on a vertical line -/

/-- A corner without double point in the plane: a path `p` up to a vertical line, a path `L` on
this line and a path `r` from the line on, when the three paths are injective, `p` and `r` meet
the line only where they join `L`, and `p` and `r` have no two points at the same height. -/
theorem injective_trans_trans_of_re {w x y z : ℂ} (p : Path w x) (L : Path x y) (r : Path y z)
    (hp : Function.Injective p) (hL : Function.Injective L) (hr : Function.Injective r) {a : ℝ}
    (hre : ∀ t, (L t).re = a) (h1 : ∀ t, (p t).re = a → t = 1) (h3 : ∀ t, (r t).re = a → t = 0)
    (him : ∀ s t, (p s).im ≠ (r t).im) : Function.Injective (p.trans (L.trans r)) := by
  refine injective_trans _ _ hp (injective_trans _ _ hL hr fun s t h ↦ ?_) fun s t h ↦ ?_
  · have ht0 : t = 0 := h3 t (by
      rw [← hre s]
      exact congrArg Complex.re h.symm)
    refine ⟨hL (h.trans ?_), ht0⟩
    rw [ht0, Path.source, Path.target]
  · rw [Path.trans_apply] at h
    split_ifs at h with ht
    · have hs1 : s = 1 := h1 s (by
        rw [← hre ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩]
        exact congrArg Complex.re h)
      have h2 := congrArg Subtype.val (hL (h.symm.trans (by rw [hs1, Path.target, Path.source])))
      exact ⟨hs1, Subtype.ext (by
        change 2 * (t : ℝ) = 0 at h2
        change (t : ℝ) = 0
        linarith)⟩
    · exact absurd (congrArg Complex.im h) (him s _)

/-! ### The kink -/

/-- The real part of a point of the kinked loop, in terms of `cos (2πs)`. -/
theorem re_curve_kinkedLoop (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) (s : ℝ) :
    (kinkedLoop.curve c s).re =
      2 * Real.cos (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) - 1 := by
  rw [curve_kinkedLoop, exp_two_pi_I_mul_eq]
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]

/-- The imaginary part of a point of the kinked loop. -/
theorem im_curve_kinkedLoop (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) (s : ℝ) :
    (kinkedLoop.curve c s).im =
      Real.sin (2 * Real.pi * s) * (1 + 2 * Real.cos (2 * Real.pi * s)) := by
  rw [curve_kinkedLoop, exp_two_pi_I_mul_eq]
  simp only [sq, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add]
  ring

/-- On the first half of the kink the angle `2πs` lies between `2π / 3` and `π`. -/
theorem two_pi_mul_mem_of_mem_lower {s : ℝ} (hs : s ∈ Icc (1 / 3 : ℝ) (1 / 2)) :
    2 * Real.pi * s ∈ Icc (2 * Real.pi / 3) Real.pi :=
  ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩

/-- The cosine of `2π / 3` is `-1 / 2`. -/
private theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

/-- On the kink `cos (2πs)` is at most `-1 / 2`. -/
theorem cos_le_of_mem_kink {s : ℝ} (hs : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    Real.cos (2 * Real.pi * s) ≤ -1 / 2 := by
  rw [← cos_two_pi_div_three]
  rcases le_total s (1 / 2) with h | h
  · have h1 := two_pi_mul_mem_of_mem_lower ⟨hs.1, h⟩
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h1.2 h1.1
  · have h1 := two_pi_mul_mem_of_mem_lower (s := 1 - s) ⟨by linarith [hs.2], by linarith⟩
    rw [← Real.cos_two_pi_sub (2 * Real.pi * s),
      show 2 * Real.pi - 2 * Real.pi * s = 2 * Real.pi * (1 - s) by ring]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h1.2 h1.1

/-- Strictly inside the kink `cos (2πs)` is less than `-1 / 2`. -/
theorem cos_lt_of_mem_kink {s : ℝ} (hs : s ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    Real.cos (2 * Real.pi * s) < -1 / 2 := by
  rw [← cos_two_pi_div_three]
  rcases le_total s (1 / 2) with h | h
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hs.1])
  · rw [← Real.cos_two_pi_sub (2 * Real.pi * s)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hs.2])

/-- The kink lies in the closed disc of centre `-1` and radius `1`. -/
theorem curve_kinkedLoop_mem_closedBall (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) {s : ℝ}
    (hs : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    kinkedLoop.curve c s ∈ Metric.closedBall (-1 : ℂ) 1 := by
  have hc := cos_le_of_mem_kink hs
  have hc' := Real.neg_one_le_cos (2 * Real.pi * s)
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e : (2 * Real.cos (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) - 1 + 1) ^ 2 +
      (Real.sin (2 * Real.pi * s) * (1 + 2 * Real.cos (2 * Real.pi * s)) + 0) ^ 2 =
      (2 * Real.cos (2 * Real.pi * s) + 1) ^ 2 *
        (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) := by
    ring
  have h : ‖kinkedLoop.curve c s + 1‖ ^ 2 ≤ 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      re_curve_kinkedLoop, im_curve_kinkedLoop, Complex.one_re, Complex.one_im, ← sq, ← sq, e,
      hsq]
    nlinarith
  rw [mem_closedBall_iff_norm, sub_neg_eq_add]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The first half of the kink lies below the real axis. -/
theorem im_curve_kinkedLoop_neg (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) {s : ℝ}
    (hs : s ∈ Ioo (1 / 3 : ℝ) (1 / 2)) : (kinkedLoop.curve c s).im < 0 := by
  rw [im_curve_kinkedLoop]
  have h1 : 0 < Real.sin (2 * Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
      (by nlinarith [Real.pi_pos, hs.2])
  have h2 := cos_lt_of_mem_kink (s := s) ⟨hs.1, by linarith [hs.2]⟩
  nlinarith

/-- The second half of the kink lies above the real axis. -/
theorem im_curve_kinkedLoop_pos (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) {s : ℝ}
    (hs : s ∈ Ioo (1 / 2 : ℝ) (2 / 3)) : 0 < (kinkedLoop.curve c s).im := by
  rw [im_curve_kinkedLoop]
  have h1 : Real.sin (2 * Real.pi * s) < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, hs.2])
      (by nlinarith [Real.pi_pos, hs.1])
  have h2 := cos_lt_of_mem_kink (s := s) ⟨by linarith [hs.1], hs.2⟩
  nlinarith

/-- The kinked loop is symmetric in the real axis: the points of parameters `s` and `1 - s` have
the same real part. -/
theorem re_curve_kinkedLoop_one_sub (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) (s : ℝ) :
    (kinkedLoop.curve c (1 - s)).re = (kinkedLoop.curve c s).re := by
  rw [re_curve_kinkedLoop, re_curve_kinkedLoop,
    show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.cos_two_pi_sub]

/-- On the first half of the kink the real part determines the parameter. -/
theorem injOn_re_curve_kinkedLoop_lower (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    InjOn (fun s ↦ (kinkedLoop.curve c s).re) (Icc (1 / 3 : ℝ) (1 / 2)) := by
  intro s hs t ht h
  simp only [re_curve_kinkedLoop] at h
  have hs' := cos_le_of_mem_kink (s := s) ⟨hs.1, by linarith [hs.2]⟩
  have ht' := cos_le_of_mem_kink (s := t) ⟨ht.1, by linarith [ht.2]⟩
  have h0 : (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) *
      (2 * (Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * t)) + 1) = 0 := by
    linear_combination h
  have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) :=
    sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (by linarith))
  have hs2 := two_pi_mul_mem_of_mem_lower hs
  have ht2 := two_pi_mul_mem_of_mem_lower ht
  have h2 := Real.injOn_cos ⟨by linarith [Real.pi_pos, hs2.1], hs2.2⟩
    ⟨by linarith [Real.pi_pos, ht2.1], ht2.2⟩ hcos
  nlinarith [Real.pi_pos]

/-- On the second half of the kink the real part determines the parameter. -/
theorem injOn_re_curve_kinkedLoop_upper (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    InjOn (fun s ↦ (kinkedLoop.curve c s).re) (Icc (1 / 2 : ℝ) (2 / 3)) := by
  intro s hs t ht h
  have h1 : (kinkedLoop.curve c (1 - s)).re = (kinkedLoop.curve c (1 - t)).re := by
    rw [re_curve_kinkedLoop_one_sub, re_curve_kinkedLoop_one_sub]
    exact h
  have h2 := injOn_re_curve_kinkedLoop_lower c (⟨by linarith [hs.2], by linarith [hs.1]⟩ :
    1 - s ∈ Icc (1 / 3 : ℝ) (1 / 2)) (⟨by linarith [ht.2], by linarith [ht.1]⟩ :
    1 - t ∈ Icc (1 / 3 : ℝ) (1 / 2)) h1
  linarith

/-- A stretch of the kinked loop inside one half of the kink is an injective path. -/
theorem injective_strandPath_kinkedLoop (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL)
    {J : Set ℝ} (hJ : Convex ℝ J) (hinj : InjOn (fun s ↦ (kinkedLoop.curve c s).re) J) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b) :
    Function.Injective (kinkedLoop.strandPath c a b) := by
  intro s t hst
  have h := hinj (strandParam_mem hJ ha hb s) (strandParam_mem hJ ha hb t)
    (congrArg Complex.re hst)
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel h))

/-! ### The kink as a chain, and the chord that rounds its corner -/

/-- The kink of the kinked loop as a `1`-chain: its corner is the crossing `-1`, which is not
marked, so that no turn is chosen. -/
noncomputable def kinkChain : kinkedLoop.KChain 1 where
  seg _ := kinkSeg
  loop h := absurd h one_ne_zero
  junction _ := (curve_kinkedLoop_two_thirds _).trans (curve_kinkedLoop_one_third _).symm
  turn _ h := absurd ((curve_kinkedLoop_two_thirds _).symm ▸ h) neg_one_notMem_marks
  isSegment _ := Or.inr (by
    change |(2 / 3 : ℝ) - 1 / 3| < 1
    rw [abs_of_nonneg (by norm_num)]
    norm_num)
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The marked point `1` of the kinked loop lies outside the closed disc of centre `-1` and
radius `1`. -/
theorem one_notMem_closedBall : (1 : ℂ) ∉ Metric.closedBall (-1 : ℂ) 1 := fun h ↦ by
  rw [mem_closedBall_iff_norm, sub_neg_eq_add, one_add_one_eq_two, Complex.norm_two] at h
  norm_num at h

/-- The arc that rounds the corner of the kink: in the closed disc of centre `-1` and radius
`1`, the straight path from the point of parameter `7 / 12` of the kink to the point of parameter
`5 / 12`, its mirror image in the real axis. -/
noncomputable def kinkTurn : kinkSeg.TurnArc kinkSeg true false :=
  .mk (Metric.closedBall (-1) 1) (7 / 12) (5 / 12)
    (linePath (kinkedLoop.curve kinkSeg.comp (7 / 12)) (kinkedLoop.curve kinkSeg.comp (5 / 12)))
    ⟨isClosedDisc_closedBall (-1) one_pos, by
      rw [show kinkedLoop.curve kinkSeg.comp (kinkSeg.endpoint true) = -1 from
        curve_kinkedLoop_two_thirds _]
      exact Metric.closedBall_mem_nhds _ one_pos, by
      rintro x ⟨hx, hx'⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hx
      rw [hx] at hx'
      exact absurd hx' one_notMem_closedBall,
      (curve_kinkedLoop_one_third _).trans (curve_kinkedLoop_two_thirds _).symm, by
      change (7 / 12 : ℝ) ∈ uIcc (1 / 3 : ℝ) (2 / 3) \ {2 / 3}
      rw [uIcc_of_le (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change (5 / 12 : ℝ) ∈ uIcc (1 / 3 : ℝ) (2 / 3) \ {1 / 3}
      rw [uIcc_of_le (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change kinkedLoop.curve kinkSeg.comp '' uIcc (7 / 12 : ℝ) (2 / 3) ⊆ _
      rw [uIcc_of_le (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦ curve_kinkedLoop_mem_closedBall _
        ⟨by linarith [hs.1], hs.2⟩, by
      change kinkedLoop.curve kinkSeg.comp '' uIcc (1 / 3 : ℝ) (5 / 12) ⊆ _
      rw [uIcc_of_le (by norm_num)]
      exact image_subset_iff.2 fun s hs ↦ curve_kinkedLoop_mem_closedBall _
        ⟨hs.1, by linarith [hs.2]⟩, by
      rintro _ ⟨t, rfl⟩
      have h := linePath_mem (convex_closedBall (-1 : ℂ) 1)
        (curve_kinkedLoop_mem_closedBall kinkSeg.comp
          (⟨by norm_num, by norm_num⟩ : (7 / 12 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3)))
        (curve_kinkedLoop_mem_closedBall kinkSeg.comp
          (⟨by norm_num, by norm_num⟩ : (5 / 12 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3))) t
      refine ⟨h, fun hP ↦ one_notMem_closedBall ?_⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hP
      rwa [hP] at h⟩

/-- The arc `CurveDiagram.kinkTurn` leaves the kink at the parameter `7 / 12`. -/
theorem fst_kinkTurn : kinkTurn.fst = 7 / 12 :=
  rfl

/-- The arc `CurveDiagram.kinkTurn` comes back to the kink at the parameter `5 / 12`. -/
theorem snd_kinkTurn : kinkTurn.snd = 5 / 12 :=
  rfl

/-- The arc `CurveDiagram.kinkTurn` lies on a vertical line, through the point of parameter
`7 / 12` of the kink. -/
theorem re_kinkTurn (t : unitInterval) :
    (kinkTurn.arc t).re = (kinkedLoop.curve kinkSeg.comp (7 / 12)).re := by
  change (linePath (kinkedLoop.curve kinkSeg.comp (7 / 12))
    (kinkedLoop.curve kinkSeg.comp (5 / 12)) t).re = _
  rw [re_linePath, show (5 / 12 : ℝ) = 1 - 7 / 12 by norm_num, re_curve_kinkedLoop_one_sub,
    sub_self, mul_zero, add_zero]

/-- The corner of the kink rounded along the arc `CurveDiagram.kinkTurn` has no double point:
the stretch of the kink from the parameter `13 / 24` to the arc, the arc, and the stretch of the
kink from the arc to the parameter `11 / 24`. -/
theorem injective_corner_kinkTurn :
    Function.Injective ((kinkedLoop.strandPath kinkSeg.comp (13 / 24) kinkTurn.fst).trans
      (kinkTurn.arc.trans (kinkedLoop.strandPath kinkSeg.comp kinkTurn.snd (11 / 24)))) := by
  change Function.Injective ((kinkedLoop.strandPath kinkSeg.comp (13 / 24) (7 / 12)).trans
    (kinkTurn.arc.trans (kinkedLoop.strandPath kinkSeg.comp (5 / 12) (11 / 24))))
  have hU : Icc (13 / 24 : ℝ) (7 / 12) ⊆ Icc (1 / 2 : ℝ) (2 / 3) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hL : Icc (5 / 12 : ℝ) (11 / 24) ⊆ Icc (1 / 3 : ℝ) (1 / 2) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hJ : ∀ t : unitInterval, (13 / 24 : ℝ) + t * (7 / 12 - 13 / 24) ∈
      Icc (13 / 24 : ℝ) (7 / 12) := fun t ↦
    strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have hJ' : ∀ t : unitInterval, (5 / 12 : ℝ) + t * (11 / 24 - 5 / 12) ∈
      Icc (5 / 12 : ℝ) (11 / 24) := fun t ↦
    strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have hpos : ∀ t : unitInterval, 0 < (kinkedLoop.curve kinkSeg.comp
      ((13 / 24 : ℝ) + t * (7 / 12 - 13 / 24))).im := fun t ↦
    im_curve_kinkedLoop_pos _ ⟨by linarith [(hJ t).1], by linarith [(hJ t).2]⟩
  have hneg : ∀ t : unitInterval, (kinkedLoop.curve kinkSeg.comp
      ((5 / 12 : ℝ) + t * (11 / 24 - 5 / 12))).im < 0 := fun t ↦
    im_curve_kinkedLoop_neg _ ⟨by linarith [(hJ' t).1], by linarith [(hJ' t).2]⟩
  have hne : kinkedLoop.curve kinkSeg.comp (7 / 12) ≠ kinkedLoop.curve kinkSeg.comp (5 / 12) :=
    fun h ↦ by
      have h1 := im_curve_kinkedLoop_pos kinkSeg.comp
        (⟨by norm_num, by norm_num⟩ : (7 / 12 : ℝ) ∈ Ioo (1 / 2 : ℝ) (2 / 3))
      have h2 := im_curve_kinkedLoop_neg kinkSeg.comp
        (⟨by norm_num, by norm_num⟩ : (5 / 12 : ℝ) ∈ Ioo (1 / 3 : ℝ) (1 / 2))
      rw [h] at h1
      exact lt_asymm h1 h2
  refine injective_trans_trans_of_re _ _ _
    (injective_strandPath_kinkedLoop _ (convex_Icc _ _)
      ((injOn_re_curve_kinkedLoop_upper _).mono hU) ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩ (by norm_num))
    (injective_linePath hne)
    (injective_strandPath_kinkedLoop _ (convex_Icc _ _)
      ((injOn_re_curve_kinkedLoop_lower _).mono hL) ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩ (by norm_num))
    re_kinkTurn (fun t h ↦ ?_) (fun t h ↦ ?_) fun s t ↦ ((hneg t).trans (hpos s)).ne'
  · have h1 := injOn_re_curve_kinkedLoop_upper kinkSeg.comp (hU (hJ t))
      (⟨by norm_num, by norm_num⟩ : (7 / 12 : ℝ) ∈ Icc (1 / 2 : ℝ) (2 / 3)) h
    exact Subtype.ext (by
      change (t : ℝ) = 1
      have h2 : (13 / 24 : ℝ) + t * (7 / 12 - 13 / 24) = 7 / 12 := h1
      linarith)
  · have h0 : (kinkedLoop.curve kinkSeg.comp ((5 / 12 : ℝ) + t * (11 / 24 - 5 / 12))).re =
        (kinkedLoop.curve kinkSeg.comp (5 / 12)).re := by
      rw [show (5 / 12 : ℝ) = 1 - 7 / 12 by norm_num, re_curve_kinkedLoop_one_sub _ (7 / 12)]
      rw [show (1 - 7 / 12 : ℝ) = 5 / 12 by norm_num]
      exact h
    have h1 := injOn_re_curve_kinkedLoop_lower kinkSeg.comp (hL (hJ' t))
      (⟨by norm_num, by norm_num⟩ : (5 / 12 : ℝ) ∈ Icc (1 / 3 : ℝ) (1 / 2)) h0
    exact Subtype.ext (by
      change (t : ℝ) = 0
      have h2 : (5 / 12 : ℝ) + t * (11 / 24 - 5 / 12) = 5 / 12 := h1
      linarith)

/-- The loop of the kink along the arc `CurveDiagram.kinkTurn`, the stretch of the kink from the
end of the arc to its start followed by the arc, contracts away from the marked point: it lies
in the closed disc of centre `-1` and radius `1`. -/
theorem exists_homotopy_kinkTurn :
    ∃ F : Path.Homotopy ((kinkedLoop.strandPath kinkSeg.comp kinkTurn.snd kinkTurn.fst).trans
      kinkTurn.arc) (Path.refl _), ∀ q, F q ∉ ({1} : Finset ℂ) := by
  have h1 : ∀ t, kinkedLoop.strandPath kinkSeg.comp kinkTurn.snd kinkTurn.fst t ∈
      Metric.closedBall (-1 : ℂ) 1 := fun t ↦ by
    change kinkedLoop.curve kinkSeg.comp ((5 / 12 : ℝ) + t * (7 / 12 - 5 / 12)) ∈ _
    exact curve_kinkedLoop_mem_closedBall _ (strandParam_mem (convex_Icc _ _)
      (⟨by norm_num, by norm_num⟩ : (5 / 12 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3))
      (⟨by norm_num, by norm_num⟩ : (7 / 12 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3)) t)
  have h2 : ∀ t, kinkTurn.arc t ∈ Metric.closedBall (-1 : ℂ) 1 := fun t ↦
    (kinkTurn.range_arc (mem_range_self t)).1
  obtain ⟨F, hF⟩ := exists_homotopy_of_convex (convex_closedBall (-1 : ℂ) 1) _ (Path.refl _)
    (Path.trans_mem h1 h2) fun _ ↦ curve_kinkedLoop_mem_closedBall kinkSeg.comp
      (⟨by norm_num, by norm_num⟩ : (5 / 12 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3))
  refine ⟨F, fun q h ↦ one_notMem_closedBall ?_⟩
  have h3 := hF q
  rwa [Finset.mem_singleton.1 h] at h3

end CurveDiagram

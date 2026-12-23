/-
The kinked arc as a chain, and a corner rounded along a chord through its crossing.
-/
import Canon.Lemmas.CurveDiagram.KinkGon
import Canon.Lemmas.CurveDiagram.KinkedArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The kinked arc as a chain

The kinked arc of `Canon.Lemmas.CurveDiagram.KinkedArc` runs from the marked point `2` round a
limaçon back to `2`, and crosses itself once, at `-1`.  Run from its start to its end it is a
`1`-chain with its corner at the marked point.  The vertical chord from the point `-1 - i` of
parameter `3 / 4` to the point `-1 + i` of parameter `1 / 4` is an arc at this corner inside the
closed disc of centre `0` and radius `3`.  The chord runs through the crossing: it serves as an
example of a rounding of a corner that is not confined to a small neighbourhood of the corner.

The chord between the points of parameters `23 / 24` and `1 / 24`, near the marked point, is an
arc at the corner inside the closed disc of centre `2` and radius `1`, which does not contain
the crossing; the loop of the chain along it lies on the left of the marked point.

## Main definitions

* `CurveDiagram.kinkedSeg`, `CurveDiagram.kinkedChain`: the kinked arc as a weak segment and,
  with a turn at the marked point, as a `1`-chain.
* `CurveDiagram.crossArc`: the chord through the crossing, as an arc at the marked point.
* `CurveDiagram.nearArc`: the chord near the marked point, as an arc at the marked point.

## Main results

* `CurveDiagram.crossArc_half`: the chord through the crossing passes through `-1`.
* `CurveDiagram.exists_injective_corner_crossArc`,
  `CurveDiagram.exists_injective_corner_nearArc`: each of the two chords makes no double point
  with the two stretches of the kinked arc next to it.
* `CurveDiagram.exists_homotopy_nearArc`: the loop along the chord near the marked point
  contracts away from the marked point.
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-! ### The limaçon -/

/-- The real part of a point of the kinked curve, in terms of `cos (2πs)`. -/
theorem re_kinkedCurve (s : ℝ) : (kinkedCurve.curve s).re =
    Real.cos (2 * Real.pi * s) * (2 * Real.cos (2 * Real.pi * s) + 1) - 1 := by
  change (Complex.exp (2 * Real.pi * Complex.I * s) +
    Complex.exp (2 * Real.pi * Complex.I * s) ^ 2).re = _
  rw [exp_two_pi_I_mul_eq]
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, add_zero,
    zero_add, sub_self]
  linear_combination (-1 : ℝ) * Real.cos_sq_add_sin_sq (2 * Real.pi * s)

/-- The imaginary part of a point of the kinked curve, in terms of `cos (2πs)` and
`sin (2πs)`. -/
theorem im_kinkedCurve (s : ℝ) : (kinkedCurve.curve s).im =
    Real.sin (2 * Real.pi * s) * (1 + 2 * Real.cos (2 * Real.pi * s)) := by
  change (Complex.exp (2 * Real.pi * Complex.I * s) +
    Complex.exp (2 * Real.pi * Complex.I * s) ^ 2).im = _
  rw [exp_two_pi_I_mul_eq]
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, add_zero,
    zero_add, sub_self]
  ring

/-- The kinked curve is symmetric in the real axis: the points of parameters `s` and `1 - s`
have the same real part. -/
theorem re_kinkedCurve_one_sub (s : ℝ) :
    (kinkedCurve.curve (1 - s)).re = (kinkedCurve.curve s).re := by
  rw [re_kinkedCurve, re_kinkedCurve,
    show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.cos_two_pi_sub]

/-- The kinked curve is symmetric in the real axis: the points of parameters `s` and `1 - s`
have opposite imaginary parts. -/
theorem im_kinkedCurve_one_sub (s : ℝ) :
    (kinkedCurve.curve (1 - s)).im = -(kinkedCurve.curve s).im := by
  rw [im_kinkedCurve, im_kinkedCurve,
    show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub]
  ring

/-- Before the parameter `1 / 3` the cosine of the angle of the kinked curve is greater than
`-1 / 2`. -/
theorem neg_half_lt_cos {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 3)) :
    -(1 / 2) < Real.cos (2 * Real.pi * s) := by
  have h1 : Real.cos (Real.pi - Real.pi / 3) = -(1 / 2) := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [← h1]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hs.1])
    (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hs.2])

/-- Between the parameters `1 / 4` and `7 / 24` the kinked curve meets the line `re z = -1` at
the parameter `1 / 4` only. -/
theorem eq_quarter_of_re_kinkedCurve {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) (7 / 24))
    (h : (kinkedCurve.curve s).re = -1) : s = 1 / 4 := by
  rw [re_kinkedCurve] at h
  have h0 : Real.cos (2 * Real.pi * s) = 0 :=
    (mul_eq_zero.1 (by linarith : Real.cos (2 * Real.pi * s) *
      (2 * Real.cos (2 * Real.pi * s) + 1) = 0)).resolve_right
      (by linarith [neg_half_lt_cos (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩])
  have h2 := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (h0.trans Real.cos_pi_div_two.symm)
  nlinarith [Real.pi_pos]

/-- Before the parameter `1 / 3` the kinked curve lies above the real axis. -/
theorem im_kinkedCurve_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 3)) :
    0 < (kinkedCurve.curve s).im := by
  rw [im_kinkedCurve]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
    (by nlinarith [Real.pi_pos, hs.2])) (by linarith [neg_half_lt_cos (Ioo_subset_Ico_self hs)])

/-- Between the parameters `17 / 24` and `3 / 4` the kinked curve meets the line `re z = -1` at
the parameter `3 / 4` only. -/
theorem eq_three_quarters_of_re_kinkedCurve {s : ℝ} (hs : s ∈ Icc (17 / 24 : ℝ) (3 / 4))
    (h : (kinkedCurve.curve s).re = -1) : s = 3 / 4 := by
  have h1 := eq_quarter_of_re_kinkedCurve (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    ((re_kinkedCurve_one_sub s).trans h)
  linarith

/-- After the parameter `2 / 3` the kinked curve lies below the real axis. -/
theorem im_kinkedCurve_neg {s : ℝ} (hs : s ∈ Ioo (2 / 3 : ℝ) 1) :
    (kinkedCurve.curve s).im < 0 := by
  have h1 := im_kinkedCurve_pos (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [im_kinkedCurve_one_sub] at h1
  linarith

/-- On its first quarter the kinked curve is determined by its real part. -/
theorem eq_of_re_kinkedCurve_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4))
    (ht : t ∈ Icc (0 : ℝ) (1 / 4)) (h : (kinkedCurve.curve s).re = (kinkedCurve.curve t).re) :
    s = t := by
  rw [re_kinkedCurve, re_kinkedCurve] at h
  have cs : 0 ≤ Real.cos (2 * Real.pi * s) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
  have ct : 0 ≤ Real.cos (2 * Real.pi * t) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
  have h0 : (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) *
      (2 * (Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * t)) + 1) = 0 := by
    linear_combination h
  have h1 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
    rcases mul_eq_zero.1 h0 with h | h <;> linarith
  have h2 := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
    ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩ h1
  have h3 : (2 * Real.pi) * s = (2 * Real.pi) * t := h2
  exact mul_left_cancel₀ (by positivity) h3

/-- Between the parameters `1 / 24` and `23 / 24` the kinked curve lies on the left of its point
of parameter `1 / 24`. -/
theorem re_kinkedCurve_le {s : ℝ} (hs : s ∈ Icc (1 / 24 : ℝ) (23 / 24)) :
    (kinkedCurve.curve s).re ≤ (kinkedCurve.curve (1 / 24)).re := by
  have key : ∀ u : ℝ, u ∈ Icc (1 / 24 : ℝ) (1 / 2) →
      (kinkedCurve.curve u).re ≤ (kinkedCurve.curve (1 / 24)).re := by
    intro u hu
    rw [re_kinkedCurve, re_kinkedCurve]
    have h1 : Real.cos (2 * Real.pi * u) ≤ Real.cos (2 * Real.pi * (1 / 24)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, hu.2])
        (by nlinarith [Real.pi_pos, hu.1])
    have h2 : 1 / 2 ≤ Real.cos (2 * Real.pi * (1 / 24)) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    nlinarith [Real.neg_one_le_cos (2 * Real.pi * u)]
  rcases le_total s (1 / 2) with h | h
  · exact key s ⟨hs.1, h⟩
  · rw [← re_kinkedCurve_one_sub]
    exact key (1 - s) ⟨by linarith [hs.2], by linarith⟩

/-- The point of parameter `1 / 24` of the kinked curve lies on the left of the point `2`. -/
theorem re_kinkedCurve_lt_two : (kinkedCurve.curve (1 / 24)).re < 2 := by
  rw [re_kinkedCurve]
  have h1 : Real.cos (2 * Real.pi * (1 / 24)) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)
  rw [Real.cos_zero] at h1
  nlinarith [Real.neg_one_le_cos (2 * Real.pi * (1 / 24))]

/-- Near the parameter `0` the kinked curve is near the point `2`. -/
theorem norm_kinkedCurve_sub_two_le (u : ℝ) :
    ‖kinkedCurve.curve u - 2‖ ≤ 6 * Real.pi * |u| := by
  have e : kinkedCurve.curve u - 2 = (Complex.exp (Complex.I * (2 * Real.pi * u : ℝ)) - 1) +
      (Complex.exp (Complex.I * (4 * Real.pi * u : ℝ)) - 1) := by
    change Complex.exp (2 * Real.pi * Complex.I * u) +
      Complex.exp (2 * Real.pi * Complex.I * u) ^ 2 - 2 = _
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * u)
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 4 * Real.pi * u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at h1 h2
  linarith

/-- The first twenty-fourth of the kinked curve lies in the closed disc of centre `2` and
radius `1`. -/
theorem kinkedCurve_mem_closedBall_of_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 24)) :
    kinkedCurve.curve s ∈ Metric.closedBall (2 : ℂ) 1 := by
  rw [mem_closedBall_iff_norm]
  refine (norm_kinkedCurve_sub_two_le s).trans ?_
  rw [abs_of_nonneg hs.1]
  nlinarith [Real.pi_le_four, Real.pi_pos, hs.1, hs.2]

/-- The last twenty-fourth of the kinked curve lies in the closed disc of centre `2` and radius
`1`. -/
theorem kinkedCurve_mem_closedBall_of_ge {s : ℝ} (hs : s ∈ Icc (23 / 24 : ℝ) 1) :
    kinkedCurve.curve s ∈ Metric.closedBall (2 : ℂ) 1 := by
  have h := kinkedCurve.periodic (s - 1)
  rw [sub_add_cancel] at h
  rw [mem_closedBall_iff_norm, h]
  refine (norm_kinkedCurve_sub_two_le (s - 1)).trans ?_
  rw [abs_of_nonpos (by linarith [hs.2])]
  nlinarith [Real.pi_le_four, Real.pi_pos, hs.1, hs.2]

/-- The kinked curve has no double point in one period away from its crossing. -/
theorem eq_of_kinkedCurve_curve_eq {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : kinkedCurve.curve s = kinkedCurve.curve t) (hne : kinkedCurve.curve s ≠ -1) : s = t := by
  by_contra hst
  exact hne (add_sq_eq_neg_one (norm_exp_two_pi_I_mul s) (norm_exp_two_pi_I_mul t)
    (exp_add_exp_eq_neg_one hs ht hst h))

/-- The point of parameter `1 / 4` of the kinked curve is `-1 + i`. -/
theorem kinkedCurve_curve_quarter : kinkedCurve.curve (1 / 4) = -1 + Complex.I := by
  change Complex.exp (2 * Real.pi * Complex.I * (1 / 4 : ℝ)) +
    Complex.exp (2 * Real.pi * Complex.I * (1 / 4 : ℝ)) ^ 2 = _
  rw [exp_two_pi_I_mul_eq, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, Complex.I_sq]
  ring

/-- The point of parameter `3 / 4` of the kinked curve is `-1 - i`. -/
theorem kinkedCurve_curve_three_quarters : kinkedCurve.curve (3 / 4) = -1 - Complex.I := by
  apply Complex.ext
  · have h := re_kinkedCurve_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, kinkedCurve_curve_quarter] at h
    rw [h]
    simp
  · have h := im_kinkedCurve_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, kinkedCurve_curve_quarter] at h
    rw [h]
    simp

/-- The kinked curve stays in the closed disc of centre `0` and radius `2`. -/
theorem norm_kinkedCurve_le (s : ℝ) : ‖kinkedCurve.curve s‖ ≤ 2 := by
  change ‖Complex.exp (2 * Real.pi * Complex.I * s) +
    Complex.exp (2 * Real.pi * Complex.I * s) ^ 2‖ ≤ 2
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_exp_two_pi_I_mul]
  norm_num

/-! ### The kinked arc as a chain -/

/-- On `[0, 1]` the kinked arc, as a continuous map of the line, is the kinked curve. -/
theorem curve_kinkedArc (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : kinkedArc.curve c s = kinkedCurve.curve s := by
  rcases c with i | j
  · change kinkedArc.path (.inl i) (projIcc 0 1 zero_le_one s) = _
    rw [projIcc_of_mem _ hs]
    rfl
  · exact j.elim0

/-- The kinked arc stays in the closed disc of centre `0` and radius `2`. -/
theorem norm_curve_kinkedArc_le (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL) (s : ℝ) :
    ‖kinkedArc.curve c s‖ ≤ 2 := by
  rcases c with i | j
  · exact norm_kinkedCurve_le _
  · exact j.elim0

/-- The kinked arc, run forwards from its start to its end, as a weak segment. -/
noncomputable def kinkedSeg : kinkedArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 0, 1, left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, zero_ne_one,
    .inr ⟨rfl, .inl rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩

/-- The kinked arc ends at the marked point `2`. -/
theorem curve_kinkedSeg_tgt : kinkedArc.curve kinkedSeg.comp kinkedSeg.tgt = 2 :=
  (curve_kinkedArc _ (right_mem_Icc.2 zero_le_one)).trans kinkedCurve_curve_one

/-- The kinked arc starts at the marked point `2`. -/
theorem curve_kinkedSeg_src : kinkedArc.curve kinkedSeg.comp kinkedSeg.src = 2 :=
  (curve_kinkedArc _ (left_mem_Icc.2 zero_le_one)).trans kinkedCurve_curve_zero

/-- The kinked arc with a turn at the marked point, from its end to its start, as a
`1`-chain. -/
noncomputable def kinkedChain (t : kinkedSeg.Turn kinkedSeg true false) : kinkedArc.KChain 1 where
  seg _ := kinkedSeg
  loop h := absurd h one_ne_zero
  junction _ := curve_kinkedSeg_tgt.trans curve_kinkedSeg_src.symm
  turn _ _ := t
  isSegment _ := Or.inl rfl
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- A stretch of the kinked arc between two different parameters of a convex set of parameters
inside `[0, 1)` that contains neither `1 / 3` nor `2 / 3` is an injective path. -/
theorem injective_strandPath_kinkedArc (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL) {J : Set ℝ}
    (hJ : Convex ℝ J) (hJ' : J ⊆ Ico (0 : ℝ) 1 \ {1 / 3, 2 / 3}) {a b : ℝ} (ha : a ∈ J)
    (hb : b ∈ J) (hab : a ≠ b) : Function.Injective (kinkedArc.strandPath c a b) := by
  intro s t hst
  have hs := hJ' (strandParam_mem hJ ha hb s)
  have ht := hJ' (strandParam_mem hJ ha hb t)
  have e : kinkedCurve.curve (a + s * (b - a)) = kinkedCurve.curve (a + t * (b - a)) := by
    rw [← curve_kinkedArc c (Ico_subset_Icc_self hs.1),
      ← curve_kinkedArc c (Ico_subset_Icc_self ht.1)]
    exact hst
  have h := eq_of_kinkedCurve_curve_eq hs.1 ht.1 e fun h1 ↦
    hs.2 ((kinkedCurve_curve_eq_neg_one_iff hs.1).1 h1)
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel h))

/-! ### The chord through the crossing -/

/-- The chord from `-1 - i` to `-1 + i`, as an arc at the marked point `2` of the kinked arc
from its end to its start, inside the closed disc of centre `0` and radius `3`.  It leaves the
kinked arc at the parameter `3 / 4` and comes back to it at the parameter `1 / 4`. -/
noncomputable def crossArc : kinkedSeg.TurnArc kinkedSeg true false :=
  .mk (Metric.closedBall 0 3) (3 / 4) (1 / 4)
    ((linePath (-1 - Complex.I) (-1 + Complex.I)).cast
      ((curve_kinkedArc _ ⟨by norm_num, by norm_num⟩).trans kinkedCurve_curve_three_quarters)
      ((curve_kinkedArc _ ⟨by norm_num, by norm_num⟩).trans kinkedCurve_curve_quarter))
    ⟨isClosedDisc_closedBall 0 three_pos, by
      rw [show kinkedArc.curve kinkedSeg.comp (kinkedSeg.endpoint true) = 2 from
        curve_kinkedSeg_tgt]
      exact Metric.closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, dist_zero_right]
        norm_num), by
      rw [show kinkedArc.curve kinkedSeg.comp (kinkedSeg.endpoint true) = 2 from
        curve_kinkedSeg_tgt]
      exact fun x hx ↦ Finset.mem_singleton.1 hx.1,
      curve_kinkedSeg_src.trans curve_kinkedSeg_tgt.symm, by
      change (3 / 4 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {1}
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change (1 / 4 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {0}
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
      image_subset_iff.2 fun s _ ↦ mem_closedBall_zero_iff.2
        ((norm_curve_kinkedArc_le _ s).trans (by norm_num)),
      image_subset_iff.2 fun s _ ↦ mem_closedBall_zero_iff.2
        ((norm_curve_kinkedArc_le _ s).trans (by norm_num)), by
      rintro _ ⟨t, rfl⟩
      change linePath (-1 - Complex.I) (-1 + Complex.I) t ∈ Metric.closedBall (0 : ℂ) 3 \ _
      have hre : (linePath (-1 - Complex.I) (-1 + Complex.I) t).re = -1 := by
        rw [re_linePath]
        simp
      have him : |(linePath (-1 - Complex.I) (-1 + Complex.I) t).im| ≤ 1 := by
        change |(-1 - Complex.I + (t : ℝ) • (-1 + Complex.I - (-1 - Complex.I))).im| ≤ 1
        simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im,
          Complex.I_im, Complex.smul_im, smul_eq_mul]
        rw [abs_le]
        constructor <;> nlinarith [t.2.1, t.2.2]
      refine ⟨mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_),
        fun h ↦ ?_⟩
      · rw [hre]
        norm_num
        linarith
      · have h2 := congrArg Complex.re (Finset.mem_singleton.1 h)
        rw [hre] at h2
        norm_num at h2⟩

/-- The chord leaves the kinked arc at the parameter `3 / 4`. -/
theorem fst_crossArc : crossArc.fst = 3 / 4 :=
  rfl

/-- The chord comes back to the kinked arc at the parameter `1 / 4`. -/
theorem snd_crossArc : crossArc.snd = 1 / 4 :=
  rfl

/-- The chord lies on the line `re z = -1`. -/
theorem re_crossArc (t : unitInterval) : (crossArc.arc t).re = -1 := by
  change (linePath (-1 - Complex.I) (-1 + Complex.I) t).re = -1
  rw [re_linePath]
  simp

/-- The chord passes through the crossing `-1` of the kinked arc, at its middle. -/
theorem crossArc_half : crossArc.arc ⟨1 / 2, by norm_num, by norm_num⟩ = -1 := by
  change (-1 - Complex.I : ℂ) + ((1 / 2 : ℝ) : ℝ) • (-1 + Complex.I - (-1 - Complex.I)) = -1
  apply Complex.ext <;> simp
  norm_num

/-- The chord comes back to the kinked arc before the point where it leaves it. -/
theorem snd_crossArc_mem : crossArc.snd ∈ uIcc (0 : ℝ) crossArc.fst \ {crossArc.fst} := by
  rw [fst_crossArc, snd_crossArc, uIcc_of_le (by norm_num)]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The corner of the kinked arc rounded along the chord has no double point: the stretch of
the kinked arc from the parameter `17 / 24` to the chord, the chord, and the stretch of the
kinked arc from the chord to the parameter `7 / 24`. -/
theorem injective_corner_crossArc :
    Function.Injective ((kinkedArc.strandPath kinkedSeg.comp (17 / 24) crossArc.fst).trans
      (crossArc.arc.trans (kinkedArc.strandPath kinkedSeg.comp crossArc.snd (7 / 24)))) := by
  have hJ : ∀ t : unitInterval, (17 / 24 : ℝ) + t * (3 / 4 - 17 / 24) ∈ Icc (17 / 24 : ℝ) (3 / 4) :=
    fun t ↦ strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have hJ' : ∀ t : unitInterval, (1 / 4 : ℝ) + t * (7 / 24 - 1 / 4) ∈ Icc (1 / 4 : ℝ) (7 / 24) :=
    fun t ↦ strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have e : ∀ t : unitInterval, kinkedArc.strandPath kinkedSeg.comp (17 / 24) crossArc.fst t =
      kinkedCurve.curve (17 / 24 + t * (3 / 4 - 17 / 24)) := fun t ↦
    curve_kinkedArc kinkedSeg.comp (Icc_subset_Icc (by norm_num) (by norm_num) (hJ t))
  have e' : ∀ t : unitInterval, kinkedArc.strandPath kinkedSeg.comp crossArc.snd (7 / 24) t =
      kinkedCurve.curve (1 / 4 + t * (7 / 24 - 1 / 4)) := fun t ↦
    curve_kinkedArc kinkedSeg.comp (Icc_subset_Icc (by norm_num) (by norm_num) (hJ' t))
  have hne : (-1 - Complex.I : ℂ) ≠ -1 + Complex.I := fun h ↦ by
    have h1 := congrArg Complex.im h
    norm_num at h1
  refine injective_trans_trans_of_re _ _ _
    (injective_strandPath_kinkedArc _ (convex_Ioo (2 / 3 : ℝ) 1) ?_
      (⟨by norm_num, by norm_num⟩ : (17 / 24 : ℝ) ∈ Ioo (2 / 3 : ℝ) 1)
      (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Ioo (2 / 3 : ℝ) 1)
      (by norm_num : (17 / 24 : ℝ) ≠ 3 / 4))
    (injective_linePath hne)
    (injective_strandPath_kinkedArc _ (convex_Ioo (0 : ℝ) (1 / 3)) ?_
      (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 3))
      (⟨by norm_num, by norm_num⟩ : (7 / 24 : ℝ) ∈ Ioo (0 : ℝ) (1 / 3))
      (by norm_num : (1 / 4 : ℝ) ≠ 7 / 24))
    re_crossArc (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun s t ↦ ?_
  · intro u hu
    refine ⟨⟨by linarith [hu.1], hu.2⟩, fun h ↦ ?_⟩
    rcases h with h | h
    · linarith [hu.1, hu.2]
    · linarith [hu.1, hu.2, mem_singleton_iff.1 h]
  · intro u hu
    refine ⟨⟨hu.1.le, by linarith [hu.2]⟩, fun h ↦ ?_⟩
    rcases h with h | h
    · linarith [hu.1, hu.2]
    · linarith [hu.1, hu.2, mem_singleton_iff.1 h]
  · rw [e t] at ht
    have h1 := eq_three_quarters_of_re_kinkedCurve (hJ t) ht
    exact Subtype.ext (by
      change (t : ℝ) = 1
      linarith)
  · rw [e' t] at ht
    have h1 := eq_quarter_of_re_kinkedCurve (hJ' t) ht
    exact Subtype.ext (by
      change (t : ℝ) = 0
      linarith)
  · rw [e s, e' t]
    exact (lt_trans (im_kinkedCurve_neg ⟨by linarith [(hJ s).1], by linarith [(hJ s).2]⟩)
      (im_kinkedCurve_pos ⟨by linarith [(hJ' t).1], by linarith [(hJ' t).2]⟩)).ne

/-- The chord rounds the corner of the kinked arc without double point. -/
theorem exists_injective_corner_crossArc :
    ∃ c ∈ uIcc crossArc.snd crossArc.fst \ {crossArc.fst},
      ∃ d ∈ uIcc crossArc.snd crossArc.fst \ {crossArc.snd}, Function.Injective
        ((kinkedArc.strandPath kinkedSeg.comp c crossArc.fst).trans
          (crossArc.arc.trans (kinkedArc.strandPath kinkedSeg.comp crossArc.snd d))) := by
  refine ⟨17 / 24, ?_, 7 / 24, ?_, injective_corner_crossArc⟩
  · rw [fst_crossArc, snd_crossArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · rw [fst_crossArc, snd_crossArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-! ### The chord near the marked point -/

/-- The points of parameters `23 / 24` and `1 / 24` of the kinked arc have the same real
part. -/
theorem re_curve_kinkedArc_near (c : Fin kinkedArc.nA ⊕ Fin kinkedArc.nL) :
    (kinkedArc.curve c (23 / 24)).re = (kinkedArc.curve c (1 / 24)).re := by
  rw [curve_kinkedArc c ⟨by norm_num, by norm_num⟩, curve_kinkedArc c ⟨by norm_num, by norm_num⟩,
    ← re_kinkedCurve_one_sub]
  norm_num

/-- The chord between the points of parameters `23 / 24` and `1 / 24` of the kinked arc, two
conjugate points near the marked point `2`, as an arc at the marked point from the end of the
kinked arc to its start, inside the closed disc of centre `2` and radius `1`.  This disc does
not contain the crossing. -/
noncomputable def nearArc : kinkedSeg.TurnArc kinkedSeg true false :=
  .mk (Metric.closedBall 2 1) (23 / 24) (1 / 24)
    (linePath (kinkedArc.curve kinkedSeg.comp (23 / 24)) (kinkedArc.curve kinkedSeg.comp (1 / 24)))
    ⟨isClosedDisc_closedBall 2 one_pos, by
      rw [show kinkedArc.curve kinkedSeg.comp (kinkedSeg.endpoint true) = 2 from
        curve_kinkedSeg_tgt]
      exact Metric.closedBall_mem_nhds _ one_pos, by
      rw [show kinkedArc.curve kinkedSeg.comp (kinkedSeg.endpoint true) = 2 from
        curve_kinkedSeg_tgt]
      exact fun x hx ↦ Finset.mem_singleton.1 hx.1,
      curve_kinkedSeg_src.trans curve_kinkedSeg_tgt.symm, by
      change (23 / 24 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {1}
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change (1 / 24 : ℝ) ∈ uIcc (0 : ℝ) 1 \ {0}
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by
      change kinkedArc.curve kinkedSeg.comp '' uIcc (23 / 24 : ℝ) 1 ⊆ _
      rw [uIcc_of_le (by norm_num)]
      rintro _ ⟨s, hs, rfl⟩
      rw [curve_kinkedArc _ ⟨by linarith [hs.1], hs.2⟩]
      exact kinkedCurve_mem_closedBall_of_ge hs, by
      change kinkedArc.curve kinkedSeg.comp '' uIcc (0 : ℝ) (1 / 24) ⊆ _
      rw [uIcc_of_le (by norm_num)]
      rintro _ ⟨s, hs, rfl⟩
      rw [curve_kinkedArc _ ⟨hs.1, by linarith [hs.2]⟩]
      exact kinkedCurve_mem_closedBall_of_le hs, by
      rintro _ ⟨t, rfl⟩
      refine ⟨linePath_mem (convex_closedBall 2 1) ?_ ?_ t, fun h ↦ ?_⟩
      · rw [curve_kinkedArc _ ⟨by norm_num, by norm_num⟩]
        exact kinkedCurve_mem_closedBall_of_ge ⟨le_rfl, by norm_num⟩
      · rw [curve_kinkedArc _ ⟨by norm_num, by norm_num⟩]
        exact kinkedCurve_mem_closedBall_of_le ⟨by norm_num, le_rfl⟩
      · have h2 := congrArg Complex.re (Finset.mem_singleton.1 h)
        rw [re_linePath, re_curve_kinkedArc_near, sub_self, mul_zero, add_zero,
          curve_kinkedArc _ ⟨by norm_num, by norm_num⟩] at h2
        exact re_kinkedCurve_lt_two.ne h2⟩

/-- The chord near the marked point leaves the kinked arc at the parameter `23 / 24`. -/
theorem fst_nearArc : nearArc.fst = 23 / 24 :=
  rfl

/-- The chord near the marked point comes back to the kinked arc at the parameter `1 / 24`. -/
theorem snd_nearArc : nearArc.snd = 1 / 24 :=
  rfl

/-- The chord near the marked point lies on a vertical line, through the point of parameter
`1 / 24` of the kinked curve. -/
theorem re_nearArc (t : unitInterval) : (nearArc.arc t).re = (kinkedCurve.curve (1 / 24)).re := by
  change (linePath (kinkedArc.curve kinkedSeg.comp (23 / 24))
    (kinkedArc.curve kinkedSeg.comp (1 / 24)) t).re = _
  rw [re_linePath, re_curve_kinkedArc_near, sub_self, mul_zero, add_zero,
    curve_kinkedArc _ ⟨by norm_num, by norm_num⟩]

/-- The chord near the marked point comes back to the kinked arc before the point where it
leaves it. -/
theorem snd_nearArc_mem : nearArc.snd ∈ uIcc (0 : ℝ) nearArc.fst \ {nearArc.fst} := by
  rw [fst_nearArc, snd_nearArc, uIcc_of_le (by norm_num)]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The disc of the chord near the marked point contains no crossing of the kinked arc. -/
theorem cross_inter_nhd_nearArc :
    kinkedArc.cross ∩ nearArc.nhd ⊆ {kinkedArc.curve kinkedSeg.comp kinkedSeg.tgt} := by
  rintro x ⟨hx, hx'⟩
  rw [cross_kinkedArc, mem_singleton_iff] at hx
  have h : x ∈ Metric.closedBall (2 : ℂ) 1 := hx'
  rw [hx, mem_closedBall_iff_norm] at h
  norm_num at h

/-- The corner of the kinked arc rounded along the chord near the marked point has no double
point: the stretch of the kinked arc from the parameter `3 / 4` to the chord, the chord, and the
stretch of the kinked arc from the chord to the parameter `1 / 4`. -/
theorem injective_corner_nearArc :
    Function.Injective ((kinkedArc.strandPath kinkedSeg.comp (3 / 4) nearArc.fst).trans
      (nearArc.arc.trans (kinkedArc.strandPath kinkedSeg.comp nearArc.snd (1 / 4)))) := by
  have hJ : ∀ t : unitInterval, (3 / 4 : ℝ) + t * (23 / 24 - 3 / 4) ∈ Icc (3 / 4 : ℝ) (23 / 24) :=
    fun t ↦ strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have hJ' : ∀ t : unitInterval, (1 / 24 : ℝ) + t * (1 / 4 - 1 / 24) ∈ Icc (1 / 24 : ℝ) (1 / 4) :=
    fun t ↦ strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
  have e : ∀ t : unitInterval, kinkedArc.strandPath kinkedSeg.comp (3 / 4) nearArc.fst t =
      kinkedCurve.curve (3 / 4 + t * (23 / 24 - 3 / 4)) := fun t ↦
    curve_kinkedArc kinkedSeg.comp (Icc_subset_Icc (by norm_num) (by norm_num) (hJ t))
  have e' : ∀ t : unitInterval, kinkedArc.strandPath kinkedSeg.comp nearArc.snd (1 / 4) t =
      kinkedCurve.curve (1 / 24 + t * (1 / 4 - 1 / 24)) := fun t ↦
    curve_kinkedArc kinkedSeg.comp (Icc_subset_Icc (by norm_num) (by norm_num) (hJ' t))
  have hne : kinkedArc.curve kinkedSeg.comp (23 / 24) ≠ kinkedArc.curve kinkedSeg.comp (1 / 24) :=
    fun h ↦ by
      have h1 := congrArg Complex.im h
      rw [curve_kinkedArc _ ⟨by norm_num, by norm_num⟩,
        curve_kinkedArc _ ⟨by norm_num, by norm_num⟩] at h1
      have h2 := im_kinkedCurve_neg (s := 23 / 24) ⟨by norm_num, by norm_num⟩
      have h3 := im_kinkedCurve_pos (s := 1 / 24) ⟨by norm_num, by norm_num⟩
      linarith
  refine injective_trans_trans_of_re _ _ _
    (injective_strandPath_kinkedArc _ (convex_Ioo (2 / 3 : ℝ) 1) ?_
      (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Ioo (2 / 3 : ℝ) 1)
      (⟨by norm_num, by norm_num⟩ : (23 / 24 : ℝ) ∈ Ioo (2 / 3 : ℝ) 1)
      (by norm_num : (3 / 4 : ℝ) ≠ 23 / 24))
    (injective_linePath hne)
    (injective_strandPath_kinkedArc _ (convex_Ioo (0 : ℝ) (1 / 3)) ?_
      (⟨by norm_num, by norm_num⟩ : (1 / 24 : ℝ) ∈ Ioo (0 : ℝ) (1 / 3))
      (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 3))
      (by norm_num : (1 / 24 : ℝ) ≠ 1 / 4))
    re_nearArc (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun s t ↦ ?_
  · intro u hu
    refine ⟨⟨by linarith [hu.1], hu.2⟩, fun h ↦ ?_⟩
    rcases h with h | h
    · linarith [hu.1, hu.2]
    · linarith [hu.1, hu.2, mem_singleton_iff.1 h]
  · intro u hu
    refine ⟨⟨hu.1.le, by linarith [hu.2]⟩, fun h ↦ ?_⟩
    rcases h with h | h
    · linarith [hu.1, hu.2]
    · linarith [hu.1, hu.2, mem_singleton_iff.1 h]
  · rw [e t, ← re_kinkedCurve_one_sub] at ht
    have h1 := eq_of_re_kinkedCurve_eq ⟨by linarith [(hJ t).2], by linarith [(hJ t).1]⟩
      ⟨by norm_num, by norm_num⟩ ht
    exact Subtype.ext (by
      change (t : ℝ) = 1
      linarith)
  · rw [e' t] at ht
    have h1 := eq_of_re_kinkedCurve_eq ⟨by linarith [(hJ' t).1], (hJ' t).2⟩
      ⟨by norm_num, by norm_num⟩ ht
    exact Subtype.ext (by
      change (t : ℝ) = 0
      linarith)
  · rw [e s, e' t]
    exact (lt_trans (im_kinkedCurve_neg ⟨by linarith [(hJ s).1], by linarith [(hJ s).2]⟩)
      (im_kinkedCurve_pos ⟨by linarith [(hJ' t).1], by linarith [(hJ' t).2]⟩)).ne

/-- The chord near the marked point rounds the corner of the kinked arc without double
point. -/
theorem exists_injective_corner_nearArc :
    ∃ c ∈ uIcc nearArc.snd nearArc.fst \ {nearArc.fst},
      ∃ d ∈ uIcc nearArc.snd nearArc.fst \ {nearArc.snd}, Function.Injective
        ((kinkedArc.strandPath kinkedSeg.comp c nearArc.fst).trans
          (nearArc.arc.trans (kinkedArc.strandPath kinkedSeg.comp nearArc.snd d))) := by
  refine ⟨3 / 4, ?_, 1 / 4, ?_, injective_corner_nearArc⟩
  · rw [fst_nearArc, snd_nearArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · rw [fst_nearArc, snd_nearArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The loop of the kinked arc along the chord near the marked point contracts away from the
marked point: it lies on the left of the vertical line of the chord, and the marked point on
the right. -/
theorem exists_homotopy_nearArc :
    ∃ F : Path.Homotopy ((kinkedArc.strandPath kinkedSeg.comp nearArc.snd nearArc.fst).trans
      nearArc.arc) (Path.refl _), ∀ q, F q ∉ ({2} : Finset ℂ) := by
  have h1 : ∀ t, (kinkedArc.strandPath kinkedSeg.comp nearArc.snd nearArc.fst t).re ≤
      (kinkedCurve.curve (1 / 24)).re := fun t ↦ by
    have hm : (1 / 24 : ℝ) + t * (23 / 24 - 1 / 24) ∈ Icc (1 / 24 : ℝ) (23 / 24) :=
      strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
    change (kinkedArc.curve kinkedSeg.comp ((1 / 24 : ℝ) + t * (23 / 24 - 1 / 24))).re ≤ _
    rw [curve_kinkedArc _ (Icc_subset_Icc (by norm_num) (by norm_num) hm)]
    exact re_kinkedCurve_le hm
  have h2 : (kinkedArc.curve kinkedSeg.comp nearArc.snd).re ≤ (kinkedCurve.curve (1 / 24)).re := by
    change (kinkedArc.curve kinkedSeg.comp (1 / 24)).re ≤ _
    rw [curve_kinkedArc _ ⟨by norm_num, by norm_num⟩]
  obtain ⟨F, hF⟩ := exists_homotopy_of_convex
    (convex_halfSpace_re_le (kinkedCurve.curve (1 / 24)).re) _ (Path.refl _)
    (Path.trans_mem h1 fun t ↦ (re_nearArc t).le) fun _ ↦ h2
  refine ⟨F, fun q h ↦ ?_⟩
  have h3 : (F q).re ≤ (kinkedCurve.curve (1 / 24)).re := hF q
  rw [Finset.mem_singleton.1 h] at h3
  exact absurd h3 (not_le.2 (by simpa using re_kinkedCurve_lt_two))

end CurveDiagram

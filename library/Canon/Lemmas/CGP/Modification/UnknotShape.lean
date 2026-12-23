/-
A standing unknot, a cube around an arc of it, and functions vanishing on its modifications.
-/
import Canon.Lemmas.CGP.Modification.Shape
import Canon.Lemmas.CGP.Modification.UnknotVelocity
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A standing unknot and the cube around one of its arcs

The standing unknot is the circle of radius `1 / 4` around the centre of the cube in the plane
`x = 1 / 2`.  A map `CGP.StandingUnknot.tube` of space carries the cube into a neighbourhood of
the arc of the circle through `(1 / 2, 3 / 4, 1 / 2)`, the axis onto the arc.  The graph of a
local modification, carried by it, replaces this arc.  Its two middle ribbons and the rest of
the circle close up to two curves, the zero sets of two complex functions
`CGP.StandingUnknot.curveFunction c`, `c = ∓1`; for `c = 0` the zero set is the circle.  Away
from the image of the cube the three functions agree.

## Main definitions and results

* `CGP.StandingUnknot.tube`, `CGP.StandingUnknot.tubeDom`: the map of space, and an open set
  around the cube on which it is injective and preserves orientation.
* `CGP.StandingUnknot.curveFunction`: the three functions.
* `CGP.StandingUnknot.mem_of_curveFunction_eq_zero`,
  `CGP.StandingUnknot.curveFunction_zero_eq_zero_iff`: their zeros.
* `CGP.StandingUnknot.exists_hasFDerivAt_curve`, `CGP.StandingUnknot.exists_hasFDerivAt_arc`:
  their derivatives on the ribbons and on the rest of the circle.
-/

open Set RibbonGraphB RibbonSkein
open scoped ContDiff Manifold Topology

noncomputable section

namespace CGP.StandingUnknot

/-! ### The tube around the arc -/

/-- A function equal to `q` for `1 / 64 ≤ q`, and positive everywhere. -/
def guardPos (q : ℝ) : ℝ :=
  smoothStep (1 / 128) (1 / 64) q * q + (1 - smoothStep (1 / 128) (1 / 64) q)

theorem guardPos_of_ge {q : ℝ} (hq : 1 / 64 ≤ q) : guardPos q = q := by
  rw [guardPos, smoothStep_of_ge (by norm_num) hq]
  ring

theorem guardPos_pos (q : ℝ) : 0 < guardPos q := by
  unfold guardPos
  rcases le_or_gt q (1 / 128) with h | h
  · rw [smoothStep_of_le (by norm_num) h]
    norm_num
  · have h0 := smoothStep_nonneg (1 / 128) (1 / 64) q
    have h1 := smoothStep_le_one (1 / 128) (1 / 64) q
    rcases h1.eq_or_lt with h2 | h2
    · rw [h2]
      linarith
    · nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ q by linarith)]

/-- The map of space that carries the cube around the arc of the standing circle, with the axis
onto the arc: depths and heights are divided by `8` around the centre, and the second coordinate
becomes the radius. -/
def tube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (p.1 - 1 / 2) / 8, 1 / 2 + Real.sqrt (guardPos (tubeRadiusSq p)),
    1 / 2 + (p.2.2 - 1 / 2) / 8)

/-- An open set around the cube on which the tube map is injective. -/
def tubeDom : Set (ℝ × ℝ × ℝ) :=
  {p | 1 / 64 < tubeRadiusSq p ∧ 0 < 1 / 4 + (p.2.1 - 1 / 2) / 8}

theorem continuous_tubeRadiusSq : Continuous tubeRadiusSq := by
  unfold tubeRadiusSq
  fun_prop

theorem isOpen_tubeDom : IsOpen tubeDom :=
  (isOpen_lt continuous_const continuous_tubeRadiusSq).inter
    (isOpen_lt continuous_const
      (show Continuous fun p : ℝ × ℝ × ℝ => 1 / 4 + (p.2.1 - 1 / 2) / 8 by fun_prop))

theorem Icc_subset_tubeDom : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ tubeDom := by
  intro p hp
  obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := mem_Icc_space_iff.1 hp
  refine ⟨?_, by linarith⟩
  unfold tubeRadiusSq
  nlinarith

theorem contDiff_tube : ContDiff ℝ ∞ tube := by
  have hs := contDiff_smoothStep (1 / 128) (1 / 64)
  have hR : ContDiff ℝ ∞ tubeRadiusSq := by
    unfold tubeRadiusSq
    fun_prop
  have hG : ContDiff ℝ ∞ fun p => guardPos (tubeRadiusSq p) := by
    unfold guardPos
    exact ((hs.comp hR).mul hR).add (contDiff_const.sub (hs.comp hR))
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 / 2 + (p.1 - 1 / 2) / 8 := by fun_prop
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 / 2 + (p.2.2 - 1 / 2) / 8 := by fun_prop
  exact h1.prodMk ((contDiff_const.add (hG.sqrt fun p => (guardPos_pos _).ne')).prodMk h3)

theorem tube_of_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDom) :
    tube p = (1 / 2 + (p.1 - 1 / 2) / 8, 1 / 2 + Real.sqrt (tubeRadiusSq p),
      1 / 2 + (p.2.2 - 1 / 2) / 8) := by
  rw [tube, guardPos_of_ge hp.1.le]

/-- The tube map is injective on its domain. -/
theorem injOn_tube : InjOn tube tubeDom := by
  rintro ⟨x, y, t⟩ hp ⟨x', y', t'⟩ hp' h
  rw [tube_of_mem hp, tube_of_mem hp'] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : x = x' := by linarith
  obtain rfl : t = t' := by linarith
  have h4 : tubeRadiusSq (x, y, t) = tubeRadiusSq (x, y', t) := by
    have h5 : Real.sqrt (tubeRadiusSq (x, y, t)) = Real.sqrt (tubeRadiusSq (x, y', t)) := by
      linarith
    rwa [Real.sqrt_inj (by linarith [hp.1]) (by linarith [hp'.1])] at h5
  simp only [tubeRadiusSq] at h4
  have h6 : 1 / 4 + (y - 1 / 2) / 8 = 1 / 4 + (y' - 1 / 2) / 8 :=
    (sq_eq_sq₀ hp.2.le hp'.2.le).1 (by linarith)
  obtain rfl : y = y' := by linarith
  rfl

/-- The derivative of the tube map at a point of its domain. -/
def tubeDeriv (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((1 / 8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((1 / (8 * Real.sqrt (tubeRadiusSq p))) •
      ((1 / 4 + (p.2.1 - 1 / 2) / 8) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
        ((p.2.2 - 1 / 2) / 8) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((1 / 8 : ℝ) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem tubeDeriv_apply (p v : ℝ × ℝ × ℝ) :
    tubeDeriv p v = (v.1 / 8, ((1 / 4 + (p.2.1 - 1 / 2) / 8) * v.2.1 -
      (p.2.2 - 1 / 2) / 8 * v.2.2) / (8 * Real.sqrt (tubeRadiusSq p)), v.2.2 / 8) := by
  simp only [tubeDeriv, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The derivative of the tube map on its domain. -/
theorem hasFDerivAt_tube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDom) :
    HasFDerivAt tube (tubeDeriv p) p := by
  have hx : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h1 := ((hx.sub_const (1 / 2)).const_mul (1 / 8 : ℝ)).const_add (1 / 2)
  have hρ := ((hy.sub_const (1 / 2)).const_mul (1 / 8 : ℝ)).const_add (1 / 4)
  have hZ := (hz.sub_const (1 / 2)).const_mul (1 / 8 : ℝ)
  have hR0 : (1 / 4 + 1 / 8 * (p.2.1 - 1 / 2)) ^ 2 - (1 / 8 * (p.2.2 - 1 / 2)) ^ 2 ≠ 0 := by
    have h := hp.1
    unfold tubeRadiusSq at h
    intro h0
    linarith
  have h2 := (((hρ.pow 2).sub (hZ.pow 2)).sqrt hR0).const_add (1 / 2)
  have h3 := hZ.const_add (1 / 2)
  refine ((h1.prodMk (h2.prodMk h3)).congr_fderiv ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [tubeDeriv_apply]
    simp [tubeRadiusSq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · filter_upwards [isOpen_tubeDom.mem_nhds hp] with q hq
    rw [tube_of_mem hq, tubeRadiusSq]
    simp only [Pi.sub_apply]
    ring_nf

theorem fderiv_tube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDom) : fderiv ℝ tube p = tubeDeriv p :=
  (hasFDerivAt_tube hp).fderiv

theorem det3_tubeDeriv_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDom) :
    0 < det3 (tubeDeriv p (1, 0, 0)) (tubeDeriv p (0, 1, 0)) (tubeDeriv p (0, 0, 1)) := by
  have hρ := hp.2
  have hs : 0 < Real.sqrt (tubeRadiusSq p) := Real.sqrt_pos.2 (by linarith [hp.1])
  simp only [tubeDeriv_apply, det3]
  ring_nf
  have : 0 < (Real.sqrt (tubeRadiusSq p))⁻¹ := inv_pos.2 hs
  nlinarith

theorem preservesAt_tube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDom) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) tube p := by
  refine preservesAt_space_of_det3_pos ?_
  rw [fderiv_tube hp]
  exact det3_tubeDeriv_pos hp

/-- A point far from the axis in the second coordinate is the tube point of its radius and
height. -/
theorem tube_preimage {p : ℝ × ℝ × ℝ} (hp : 1 / 8 ≤ p.2.1 - 1 / 2) :
    tube (1 / 2 + 8 * (p.1 - 1 / 2),
      1 / 2 + 8 * (Real.sqrt ((p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2) - 1 / 4),
      8 * (p.2.2 - 1 / 2) + 1 / 2) = p := by
  obtain ⟨x, y, z⟩ := p
  dsimp only at hp ⊢
  have hR : tubeRadiusSq (1 / 2 + 8 * (x - 1 / 2),
      1 / 2 + 8 * (Real.sqrt ((y - 1 / 2) ^ 2 + (z - 1 / 2) ^ 2) - 1 / 4),
      8 * (z - 1 / 2) + 1 / 2) = (y - 1 / 2) ^ 2 := by
    simp only [tubeRadiusSq]
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ (y - 1 / 2) ^ 2 + (z - 1 / 2) ^ 2 by positivity)
    linear_combination h
  rw [tube, hR, guardPos_of_ge (by nlinarith), Real.sqrt_sq (by linarith)]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### The axis and the two middle ribbons -/

/-- The axis of the cube for `c = 0`, and the curves of the two middle ribbons of the graph of a
local modification for `c = -1` and `c = 1`. -/
def line (c t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + c * bigonWidth t, t)

theorem abs_mul_bigonWidth_le {c : ℝ} (hc : |c| ≤ 1) (t : ℝ) : |c * bigonWidth t| ≤ 1 / 4 := by
  have hw := bigonWidth_mem t
  rw [abs_mul, abs_of_pos (show 0 < bigonWidth t by linarith [hw.1])]
  calc |c| * bigonWidth t ≤ 1 * bigonWidth t :=
        mul_le_mul_of_nonneg_right hc (by linarith [hw.1])
    _ ≤ 1 / 4 := by linarith [hw.2]

theorem line_mem_Icc {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    line c t ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have h := abs_le.1 (abs_mul_bigonWidth_le hc t)
  refine mem_Icc_space_iff.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ht⟩ <;> simp only [line] <;> linarith

theorem line_mem_tubeDom {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    line c t ∈ tubeDom :=
  Icc_subset_tubeDom (line_mem_Icc hc ht)

theorem hasDerivAt_line (c t : ℝ) :
    HasDerivAt (line c) ((0 : ℝ), c * bigonSlope t, (1 : ℝ)) t :=
  (hasDerivAt_const t (1 / 2 : ℝ)).prodMk
    ((((hasDerivAt_bigonWidth t).const_mul c).const_add (1 / 2)).prodMk (hasDerivAt_id t))

theorem tube_line {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    tube (line c t) = (1 / 2,
      1 / 2 + Real.sqrt ((1 / 4 + c * bigonWidth t / 8) ^ 2 - ((t - 1 / 2) / 8) ^ 2),
      1 / 2 + (t - 1 / 2) / 8) := by
  rw [tube_of_mem (line_mem_tubeDom hc ht), tubeRadiusSq]
  simp only [line]
  ring_nf

theorem tubeDeriv_line {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    tubeDeriv (line c t) ((0 : ℝ), c * bigonSlope t, (1 : ℝ)) =
      (1 / (8 * Real.sqrt (tubeRadiusSq (line c t)))) • velocity c (tube (line c t)) := by
  have hp := line_mem_tubeDom hc ht
  have hs : 0 < Real.sqrt (tubeRadiusSq (line c t)) := Real.sqrt_pos.2 (by linarith [hp.1])
  rw [tubeDeriv_apply, tube_of_mem hp, velocity]
  simp only [line] at hs ⊢
  rw [show 8 * (1 / 2 + (t - 1 / 2) / 8 - 1 / 2) + 1 / 2 = t by ring]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, ?_, ?_⟩
  · ring
  · rw [show ∀ u : ℝ, 1 / 2 + u - 1 / 2 = u from fun u => by ring]
    generalize Real.sqrt (tubeRadiusSq (1 / 2, 1 / 2 + c * bigonWidth t, t)) = u at hs ⊢
    field_simp

theorem tubeDeriv_fst (p : ℝ × ℝ × ℝ) :
    tubeDeriv p ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = ((1 / 8 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  rw [tubeDeriv_apply]
  simp

theorem hasDerivAt_tube_line {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => tube (line c t))
      ((1 / (8 * Real.sqrt (tubeRadiusSq (line c t)))) • velocity c (tube (line c t))) t := by
  rw [← tubeDeriv_line hc ht]
  exact (hasFDerivAt_tube (line_mem_tubeDom hc ht)).comp_hasDerivAt t (hasDerivAt_line c t)

theorem tube_line_scale_pos {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 / (8 * Real.sqrt (tubeRadiusSq (line c t))) := by
  have := Real.sqrt_pos.2 (show 0 < tubeRadiusSq (line c t) by
    linarith [(line_mem_tubeDom hc ht).1])
  positivity

/-! ### The circle -/

/-- The part of the standing circle that a local modification keeps: what is left when the
middle two thirds of the arc in the cube are removed. -/
def outerArc : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ circle ∧ p.2.1 - 1 / 2 ≤ Real.sqrt 35 / 24}

theorem outerArc_subset_circle : outerArc ⊆ circle :=
  fun _ hp => hp.1

theorem tube_line_zero_mem_circle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tube (line 0 t) ∈ circle := by
  rw [tube_line (by simp) ht]
  refine ⟨rfl, ?_⟩
  dsimp only
  have h : (0 : ℝ) ≤ (1 / 4 + 0 * bigonWidth t / 8) ^ 2 - ((t - 1 / 2) / 8) ^ 2 := by
    nlinarith [ht.1, ht.2]
  linear_combination Real.sq_sqrt h

/-- A point of the circle in the image of the cube is an image of a point of the axis. -/
theorem exists_tube_line_zero_of_mem_circle {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h : tube q ∈ circle) : q = line 0 q.2.2 := by
  have hd := Icc_subset_tubeDom hq
  rw [tube_of_mem hd] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, y, t⟩ := q
  dsimp only at h1 h2 ⊢
  have h3 := Real.sq_sqrt (show 0 ≤ tubeRadiusSq (x, y, t) by linarith [hd.1])
  have h5 : tubeRadiusSq (x, y, t) = (1 / 4 + (y - 1 / 2) / 8) ^ 2 - ((t - 1 / 2) / 8) ^ 2 := rfl
  have h4 : (1 / 4 + (y - 1 / 2) / 8) ^ 2 = (1 / 4) ^ 2 := by linear_combination h2 - h3 - h5
  have h6 : 1 / 4 + (y - 1 / 2) / 8 = 1 / 4 := (sq_eq_sq₀ hd.2.le (by norm_num)).1 h4
  simp only [line, zero_mul, add_zero, Prod.mk.injEq, and_true]
  exact ⟨by linarith, by linarith⟩

theorem tube_line_zero_mem_outerArc_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tube (line 0 t) ∈ outerArc ↔ t ≤ 1 / 6 ∨ 5 / 6 ≤ t := by
  have hR : (0 : ℝ) ≤ 1 / 16 - ((t - 1 / 2) / 8) ^ 2 := by nlinarith [ht.1, ht.2]
  have he : (tube (line 0 t)).2.1 - 1 / 2 = Real.sqrt (1 / 16 - ((t - 1 / 2) / 8) ^ 2) := by
    rw [tube_line (by simp) ht]
    ring_nf
  have h35 : Real.sqrt 35 / 24 = Real.sqrt (35 / 576) := by
    rw [Real.sqrt_div (by norm_num), show (576 : ℝ) = 24 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24)]
  constructor
  · rintro ⟨-, h⟩
    rw [he, h35, Real.sqrt_le_sqrt_iff (by norm_num)] at h
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    nlinarith [hc.1, hc.2]
  · intro h
    refine ⟨tube_line_zero_mem_circle ht, ?_⟩
    rw [he, h35]
    refine Real.sqrt_le_sqrt ?_
    rcases h with h | h <;> nlinarith

/-- A point of the circle lies on the outer arc or is the image of a point of the middle of the
axis. -/
theorem mem_circle_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ circle) :
    p ∈ outerArc ∨ ∃ t ∈ Ioo (1 / 6 : ℝ) (5 / 6), p = tube (line 0 t) := by
  rcases le_or_gt (p.2.1 - 1 / 2) (Real.sqrt 35 / 24) with h | h
  · exact Or.inl ⟨hp, h⟩
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hc⟩ := hp
  dsimp only at hx hc h
  subst hx
  have h35 : (5 : ℝ) < Real.sqrt 35 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 35 by norm_num)
  have hz : (z - 1 / 2) ^ 2 < 1 / 576 := by nlinarith
  have hz' := abs_lt_of_sq_lt_sq (show (z - 1 / 2) ^ 2 < (1 / 24) ^ 2 by linarith) (by norm_num)
  rw [abs_lt] at hz'
  refine Or.inr ⟨8 * (z - 1 / 2) + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have hpre := tube_preimage (p := (1 / 2, y, z)) (by dsimp only; linarith)
  dsimp only at hpre
  rw [hc, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hpre
  conv_lhs => rw [← hpre]
  simp [line]

/-! ### The functions -/

/-- The bump of the middle heights times the half width of the bigon. -/
def shift (t : ℝ) : ℝ :=
  bigonWidth t * (smoothStep (1 / 5) (3 / 10) t - smoothStep (7 / 10) (4 / 5) t)

/-- The sideways displacement of the two curves, supported in the image of the cube. -/
def perturb (p : ℝ × ℝ × ℝ) : ℝ :=
  shift (8 * (p.2.2 - 1 / 2) + 1 / 2) *
    (smoothStep (19 / 100) (21 / 100) (p.2.1 - 1 / 2) -
      smoothStep (29 / 100) (61 / 200) (p.2.1 - 1 / 2)) *
    (1 - smoothStep (1 / 1024) (1 / 512) ((p.1 - 1 / 2) ^ 2))

/-- The square of the distance from the centre. -/
def distSq (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2

/-- The radius of the curve `c` at a point. -/
def radius (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  1 / 4 + c * perturb p / 8

/-- A cut-off function, `1` near the curves and `0` outside the cube. -/
def cut (p : ℝ × ℝ × ℝ) : ℝ :=
  1 - smoothStep (1 / 8) (1 / 4) (distSq p)

/-- A complex function of space, `1` outside the cube, which vanishes on the circle for `c = 0`
and on the circle with the middle of the arc replaced by the curve `c` for `c = ∓1`. -/
def curveFunction (c : ℝ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨cut p * (distSq p - radius c p ^ 2) + (1 - cut p), cut p * (-(p.1 - 1 / 2) / 2)⟩

/-- The difference of two successive smooth steps lies between `0` and `1`. -/
theorem smoothStep_sub_mem {a b a' b' : ℝ} (hab : a < b) (hba : b ≤ a') (hab' : a' < b')
    (t : ℝ) : smoothStep a b t - smoothStep a' b' t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rcases le_total t a' with h | h
    · rw [smoothStep_of_le hab' h, sub_zero]
      exact smoothStep_nonneg _ _ _
    · rw [smoothStep_of_ge hab (hba.trans h)]
      linarith [smoothStep_le_one a' b' t]
  · linarith [smoothStep_le_one a b t, smoothStep_nonneg a' b' t]

theorem perturb_mem (p : ℝ × ℝ × ℝ) : perturb p ∈ Icc (0 : ℝ) (1 / 4) := by
  obtain ⟨w0, w1⟩ := bigonWidth_mem (8 * (p.2.2 - 1 / 2) + 1 / 2)
  obtain ⟨a0, a1⟩ := smoothStep_sub_mem (show (1 / 5 : ℝ) < 3 / 10 by norm_num)
    (show (3 / 10 : ℝ) ≤ 7 / 10 by norm_num) (show (7 / 10 : ℝ) < 4 / 5 by norm_num)
    (8 * (p.2.2 - 1 / 2) + 1 / 2)
  obtain ⟨b0, b1⟩ := smoothStep_sub_mem (show (19 / 100 : ℝ) < 21 / 100 by norm_num)
    (show (21 / 100 : ℝ) ≤ 29 / 100 by norm_num) (show (29 / 100 : ℝ) < 61 / 200 by norm_num)
    (p.2.1 - 1 / 2)
  have c0 := smoothStep_nonneg (1 / 1024) (1 / 512) ((p.1 - 1 / 2) ^ 2)
  have c1 := smoothStep_le_one (1 / 1024) (1 / 512) ((p.1 - 1 / 2) ^ 2)
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by linarith) a0) b0) (by linarith), ?_⟩
  calc perturb p ≤ 1 / 4 * 1 * 1 * 1 := by
        unfold perturb shift
        refine mul_le_mul (mul_le_mul (mul_le_mul w1 a1 a0 (by norm_num)) b1 b0 (by norm_num))
          (by linarith) (by linarith) (by norm_num)
    _ = 1 / 4 := by norm_num

theorem radius_mem {c : ℝ} (hc : |c| ≤ 1) (p : ℝ × ℝ × ℝ) :
    radius c p ∈ Icc (7 / 32 : ℝ) (9 / 32) := by
  obtain ⟨h0, h1⟩ := perturb_mem p
  obtain ⟨hc0, hc1⟩ := abs_le.1 hc
  unfold radius
  constructor <;> nlinarith

theorem radius_zero (p : ℝ × ℝ × ℝ) : radius 0 p = 1 / 4 := by
  simp [radius]

theorem continuous_curveFunction (c : ℝ) : Continuous (curveFunction c) := by
  have hw : Continuous bigonWidth :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_bigonWidth t).continuousAt
  have hs : ∀ a b, Continuous (smoothStep a b) := fun a b => (contDiff_smoothStep a b).continuous
  have hd : Continuous distSq := by
    unfold distSq
    fun_prop
  have hsh : Continuous shift := by
    unfold shift
    exact hw.mul ((hs _ _).sub (hs _ _))
  have hp : Continuous perturb := by
    unfold perturb
    exact ((hsh.comp (by fun_prop)).mul (((hs _ _).comp (by fun_prop)).sub
      ((hs _ _).comp (by fun_prop)))).mul (continuous_const.sub ((hs _ _).comp (by fun_prop)))
  have hcut : Continuous cut := by
    unfold cut
    exact continuous_const.sub ((hs _ _).comp hd)
  have hr : Continuous (radius c) := by
    unfold radius
    fun_prop
  have h1 : Continuous fun p => cut p * (distSq p - radius c p ^ 2) + (1 - cut p) := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => cut p * (-(p.1 - 1 / 2) / 2) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

theorem curveFunction_eq_one_of_notMem {c : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∉ Icc (0 : ℝ × ℝ × ℝ) 1) : curveFunction c p = 1 := by
  have hd : 1 / 4 ≤ distSq p := by
    by_contra h
    rw [not_le] at h
    unfold distSq at h
    refine hp (mem_Icc_space_iff.2 ⟨?_, ?_, ?_⟩) <;> constructor <;>
      nlinarith [sq_nonneg (p.1 - 1 / 2), sq_nonneg (p.2.1 - 1 / 2), sq_nonneg (p.2.2 - 1 / 2)]
  have hcut : cut p = 0 := by
    rw [cut, smoothStep_of_ge (by norm_num) hd, sub_self]
  simp only [curveFunction, hcut]
  apply Complex.ext <;> simp

/-- The zero set of a function: the points of the plane `x = 1 / 2` at the distance `radius c` from
the centre. -/
theorem curveFunction_eq_zero_iff {c : ℝ} (hc : |c| ≤ 1) {p : ℝ × ℝ × ℝ} :
    curveFunction c p = 0 ↔
      p.1 = 1 / 2 ∧ (p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2 = radius c p ^ 2 := by
  obtain ⟨hr0, hr1⟩ := radius_mem hc p
  have hr2 : radius c p ^ 2 < 1 / 8 := by nlinarith
  simp only [curveFunction, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have hS0 := smoothStep_nonneg (1 / 8) (1 / 4) (distSq p)
    have hS1 := smoothStep_le_one (1 / 8) (1 / 4) (distSq p)
    have hd : distSq p ≤ 1 / 8 := by
      by_contra hd
      rw [not_le] at hd
      unfold cut at h1
      rcases hS0.eq_or_lt with h | h
      · rw [← h] at h1
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hS1)
          (show (0 : ℝ) ≤ distSq p - radius c p ^ 2 by linarith)]
    have hcut : cut p = 1 := by
      rw [cut, smoothStep_of_le (by norm_num) hd, sub_zero]
    rw [hcut] at h1 h2
    have hx : p.1 = 1 / 2 := by linarith
    refine ⟨hx, ?_⟩
    unfold distSq at h1
    rw [hx] at h1
    linarith
  · rintro ⟨hx, h⟩
    have hd : distSq p = radius c p ^ 2 := by
      rw [distSq, hx]
      linarith
    have hcut : cut p = 1 := by
      rw [cut, smoothStep_of_le (by norm_num) (by linarith), sub_zero]
    rw [hcut, hd, hx]
    constructor <;> ring

theorem curveFunction_zero_eq_zero_iff {p : ℝ × ℝ × ℝ} :
    curveFunction 0 p = 0 ↔ p ∈ circle := by
  rw [curveFunction_eq_zero_iff (by simp), radius_zero]
  norm_num [circle]

/-- Below the second coordinate `19 / 100` and at the outer heights there is no displacement. -/
theorem perturb_eq_zero_of_outer {p : ℝ × ℝ × ℝ}
    (h : p.2.1 - 1 / 2 ≤ 19 / 100 ∨ 8 * (p.2.2 - 1 / 2) + 1 / 2 ≤ 1 / 5 ∨
      4 / 5 ≤ 8 * (p.2.2 - 1 / 2) + 1 / 2) : perturb p = 0 := by
  unfold perturb shift
  rcases h with h | h | h
  · rw [smoothStep_of_le (a := 19 / 100) (b := 21 / 100) (by norm_num) h,
      smoothStep_of_le (a := 29 / 100) (b := 61 / 200) (by norm_num)
        (show p.2.1 - 1 / 2 ≤ 29 / 100 by linarith)]
    ring
  · rw [smoothStep_of_le (by norm_num) h,
      smoothStep_of_le (a := 7 / 10) (by norm_num) (by linarith)]
    ring
  · rw [smoothStep_of_ge (by norm_num) h,
      smoothStep_of_ge (a := 1 / 5) (b := 3 / 10) (by norm_num) (by linarith)]
    ring

/-- Near the middle ribbons the displacement is the half width of the bigon. -/
theorem perturb_eq_bigonWidth {p : ℝ × ℝ × ℝ}
    (ht : 8 * (p.2.2 - 1 / 2) + 1 / 2 ∈ Icc (3 / 10 : ℝ) (7 / 10))
    (hy : p.2.1 - 1 / 2 ∈ Icc (21 / 100 : ℝ) (29 / 100)) (hx : (p.1 - 1 / 2) ^ 2 ≤ 1 / 1024) :
    perturb p = bigonWidth (8 * (p.2.2 - 1 / 2) + 1 / 2) := by
  unfold perturb shift
  rw [smoothStep_of_ge (by norm_num) ht.1, smoothStep_of_le (a := 7 / 10) (by norm_num) ht.2,
    smoothStep_of_ge (by norm_num) hy.1, smoothStep_of_le (a := 29 / 100) (by norm_num) hy.2,
    smoothStep_of_le (by norm_num) hx]
  ring

/-- Away from the image of the cube there is no displacement. -/
theorem perturb_eq_zero_of_notMem {p : ℝ × ℝ × ℝ} (hp : p ∉ tube '' Icc 0 1) :
    perturb p = 0 := by
  by_contra h
  apply hp
  have ht : 1 / 5 < 8 * (p.2.2 - 1 / 2) + 1 / 2 ∧ 8 * (p.2.2 - 1 / 2) + 1 / 2 < 4 / 5 ∧
      19 / 100 < p.2.1 - 1 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> by_contra h' <;> apply h <;>
      apply perturb_eq_zero_of_outer <;>
      [exact Or.inr (Or.inl (not_lt.1 h')); exact Or.inr (Or.inr (not_lt.1 h'));
        exact Or.inl (not_lt.1 h')]
  have hy : p.2.1 - 1 / 2 < 61 / 200 := by
    by_contra h'
    apply h
    unfold perturb
    rw [smoothStep_of_ge (by norm_num) (not_lt.1 h'),
      smoothStep_of_ge (a := 19 / 100) (b := 21 / 100) (by norm_num) (by linarith [not_lt.1 h'])]
    ring
  have hx : (p.1 - 1 / 2) ^ 2 < 1 / 512 := by
    by_contra h'
    apply h
    unfold perturb
    rw [smoothStep_of_ge (by norm_num) (not_lt.1 h')]
    ring
  refine ⟨_, ?_, tube_preimage (by linarith [ht.2.2])⟩
  obtain ⟨ht1, ht2, ht3⟩ := ht
  have hx' := abs_lt_of_sq_lt_sq (show (p.1 - 1 / 2) ^ 2 < (1 / 16) ^ 2 by linarith) (by norm_num)
  rw [abs_lt] at hx'
  have hs1 : (3 / 16 : ℝ) ≤ Real.sqrt ((p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
  have hs2 : Real.sqrt ((p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2) ≤ 5 / 16 :=
    (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  refine mem_Icc_space_iff.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- Away from the image of the cube the three functions agree. -/
theorem curveFunction_eq_of_notMem {p : ℝ × ℝ × ℝ} (hp : p ∉ tube '' Icc 0 1) (c : ℝ) :
    curveFunction c p = curveFunction 0 p := by
  simp only [curveFunction, radius, perturb_eq_zero_of_notMem hp, mul_zero, zero_div, add_zero]

/-- On the outer arc there is no displacement, also nearby. -/
theorem eventually_perturb_eq_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ outerArc) :
    ∀ᶠ q in 𝓝 p, perturb q = 0 := by
  obtain ⟨⟨-, hc⟩, hy⟩ := hp
  have hY : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 - 1 / 2 := by fun_prop
  have hT : Continuous fun q : ℝ × ℝ × ℝ => 8 * (q.2.2 - 1 / 2) + 1 / 2 := by fun_prop
  rcases lt_or_ge (p.2.1 - 1 / 2) (19 / 100) with h | h
  · filter_upwards [hY.continuousAt.eventually (gt_mem_nhds h)] with q hq
    exact perturb_eq_zero_of_outer (Or.inl hq.le)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 35 by norm_num)
  have hz : 1 / 576 ≤ (p.2.2 - 1 / 2) ^ 2 := by nlinarith
  rcases le_or_gt (p.2.2 - 1 / 2) 0 with h' | h'
  · have h1 : 8 * (p.2.2 - 1 / 2) + 1 / 2 < 1 / 5 := by nlinarith
    filter_upwards [hT.continuousAt.eventually (gt_mem_nhds h1)] with q hq
    exact perturb_eq_zero_of_outer (Or.inr (Or.inl hq.le))
  · have h1 : 4 / 5 < 8 * (p.2.2 - 1 / 2) + 1 / 2 := by nlinarith
    filter_upwards [hT.continuousAt.eventually (lt_mem_nhds h1)] with q hq
    exact perturb_eq_zero_of_outer (Or.inr (Or.inr hq.le))

/-- The coordinates of a point of a middle ribbon. -/
theorem tube_line_bounds {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    (tube (line c t)).1 = 1 / 2 ∧
      (tube (line c t)).2.1 - 1 / 2 ∈ Ioo (21 / 100 : ℝ) (29 / 100) ∧
      8 * ((tube (line c t)).2.2 - 1 / 2) + 1 / 2 = t ∧
      ((tube (line c t)).2.1 - 1 / 2) ^ 2 + ((tube (line c t)).2.2 - 1 / 2) ^ 2 =
        (1 / 4 + c * bigonWidth t / 8) ^ 2 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [tube_line hc ht']
  obtain ⟨h0, h1⟩ := abs_le.1 (abs_mul_bigonWidth_le hc t)
  set R := (1 / 4 + c * bigonWidth t / 8) ^ 2 - ((t - 1 / 2) / 8) ^ 2 with hR
  have hR0 : 0 ≤ R := by nlinarith [ht.1, ht.2]
  refine ⟨rfl, ⟨?_, ?_⟩, by ring, ?_⟩
  · show 21 / 100 < 1 / 2 + Real.sqrt R - 1 / 2
    have : 21 / 100 < Real.sqrt R := (Real.lt_sqrt (by norm_num)).2 (by nlinarith [ht.1, ht.2])
    linarith
  · show 1 / 2 + Real.sqrt R - 1 / 2 < 29 / 100
    have : Real.sqrt R < 29 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
    linarith
  · dsimp only
    linear_combination Real.sq_sqrt hR0

/-- Near a point of a middle ribbon the displacement is the half width of the bigon. -/
theorem eventually_perturb_eq_bigonWidth {c t : ℝ} (hc : |c| ≤ 1)
    (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    ∀ᶠ q in 𝓝 (tube (line c t)), perturb q = bigonWidth (8 * (q.2.2 - 1 / 2) + 1 / 2) := by
  obtain ⟨hx, hy, he, -⟩ := tube_line_bounds hc ht
  have hY : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 - 1 / 2 := by fun_prop
  have hT : Continuous fun q : ℝ × ℝ × ℝ => 8 * (q.2.2 - 1 / 2) + 1 / 2 := by fun_prop
  have hX : Continuous fun q : ℝ × ℝ × ℝ => (q.1 - 1 / 2) ^ 2 := by fun_prop
  have hT' : 8 * ((tube (line c t)).2.2 - 1 / 2) + 1 / 2 ∈ Ioo (3 / 10 : ℝ) (7 / 10) := by
    rw [he]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hX' : ((tube (line c t)).1 - 1 / 2) ^ 2 < 1 / 1024 := by
    rw [hx]
    norm_num
  filter_upwards [hY.continuousAt.eventually (Ioo_mem_nhds hy.1 hy.2),
    hT.continuousAt.eventually (Ioo_mem_nhds hT'.1 hT'.2),
    hX.continuousAt.eventually (gt_mem_nhds hX')] with q h1 h2 h3
  exact perturb_eq_bigonWidth (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self h1) h3.le

/-- The function `c` does not vanish on the middle ribbon `c'` for `c' ≠ c`. -/
theorem curveFunction_tube_line_ne_zero {c c' t : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1)
    (hne : c ≠ c') (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    curveFunction c (tube (line c' t)) ≠ 0 := by
  intro h
  obtain ⟨-, -, he, hsq⟩ := tube_line_bounds hc' ht
  obtain ⟨hr0, -⟩ := radius_mem hc (tube (line c' t))
  have h2 := ((curveFunction_eq_zero_iff hc).1 h).2
  rw [hsq] at h2
  unfold radius at hr0 h2
  rw [(eventually_perturb_eq_bigonWidth hc' ht).self_of_nhds, he] at hr0 h2
  obtain ⟨b0, -⟩ := abs_le.1 (abs_mul_bigonWidth_le hc' t)
  have h3 := (sq_eq_sq₀ (by linarith) (by linarith)).1 h2
  exact hne (mul_right_cancel₀ (show bigonWidth t ≠ 0 by linarith [(bigonWidth_mem t).1])
    (by linarith))

/-- The derivative of a function at a zero, near which its radius depends on the height only. -/
def curveDeriv (Y a : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℂ :=
  ((2 * Y) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (2 * a) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (1 : ℂ) +
    ((-1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight Complex.I

theorem curveDeriv_apply (Y a : ℝ) (v : ℝ × ℝ × ℝ) :
    curveDeriv Y a v = ⟨2 * Y * v.2.1 + 2 * a * v.2.2, -v.1 / 2⟩ := by
  unfold curveDeriv
  apply Complex.ext
  · simp
  · simp
    ring

/-- At a zero near which the radius depends on the height only, the function is differentiable,
with an orientation-preserving derivative across the curve. -/
theorem exists_hasFDerivAt_of_radius {c : ℝ} {p : ℝ × ℝ × ℝ} {ρ : ℝ → ℝ} {ρ' : ℝ}
    (hc : |c| ≤ 1) (h0 : curveFunction c p = 0)
    (hρ : ∀ᶠ q in 𝓝 p, radius c q = ρ (q.2.2 - 1 / 2)) (hρ' : HasDerivAt ρ ρ' (p.2.2 - 1 / 2)) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (curveFunction c) L p ∧
      ∀ u₁ u₂, (L u₁).re * (L u₂).im - (L u₁).im * (L u₂).re =
        det3 u₁ u₂ (0, ρ (p.2.2 - 1 / 2) * ρ' - (p.2.2 - 1 / 2), p.2.1 - 1 / 2) := by
  set a := (p.2.2 - 1 / 2) - ρ (p.2.2 - 1 / 2) * ρ' with ha
  refine ⟨curveDeriv (p.2.1 - 1 / 2) a, ?_, fun u₁ u₂ => ?_⟩
  swap
  · simp only [curveDeriv_apply, det3, ha]
    ring
  obtain ⟨hx0, hy0⟩ := (curveFunction_eq_zero_iff hc).1 h0
  obtain ⟨hr0, hr1⟩ := radius_mem hc p
  have hd : distSq p < 1 / 8 := by
    rw [distSq, hx0]
    nlinarith
  have hdc : Continuous distSq := by
    unfold distSq
    fun_prop
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1 - 1 / 2)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_fst.sub_const (1 / 2)
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1 - 1 / 2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_fst.comp p hasFDerivAt_snd).sub_const (1 / 2)
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2 - 1 / 2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_snd.comp p hasFDerivAt_snd).sub_const (1 / 2)
  have hr : HasFDerivAt (ρ ∘ fun q : ℝ × ℝ × ℝ => q.2.2 - 1 / 2)
      (ρ' • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    HasDerivAt.comp_hasFDerivAt p hρ' hz
  have hre := ((((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).sub (hr.pow 2)).smul_const (1 : ℂ)
  have him := (hx.const_mul (-1 / 2 : ℝ)).smul_const Complex.I
  refine ((hre.add him).congr_fderiv ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [curveDeriv_apply]
    apply Complex.ext
    · simp [hx0, ha]
      ring
    · simp [hx0]
      ring
  · filter_upwards [hρ, hdc.continuousAt.eventually (gt_mem_nhds hd)] with q h1 h2
    have hcut : cut q = 1 := by
      rw [cut, smoothStep_of_le (by norm_num) h2.le, sub_zero]
    simp only [curveFunction, hcut, h1, distSq]
    apply Complex.ext
    · simp [pow_two]
    · simp [pow_two]
      ring

/-- Across a middle ribbon its function is differentiable, with an orientation-preserving
derivative. -/
theorem exists_hasFDerivAt_curve {c t : ℝ} (hc : |c| ≤ 1) (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    curveFunction c (tube (line c t)) = 0 ∧
      ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (curveFunction c) L (tube (line c t)) ∧
        ∀ u₁ u₂, (L u₁).re * (L u₂).im - (L u₁).im * (L u₂).re =
          det3 u₁ u₂ (velocity c (tube (line c t))) := by
  obtain ⟨hx, -, he, hsq⟩ := tube_line_bounds hc ht
  have hev := eventually_perturb_eq_bigonWidth hc ht
  have hr : ∀ᶠ q in 𝓝 (tube (line c t)),
      radius c q = 1 / 4 + c * bigonWidth (8 * (q.2.2 - 1 / 2) + 1 / 2) / 8 := by
    filter_upwards [hev] with q hq
    rw [radius, hq]
  have h0 : curveFunction c (tube (line c t)) = 0 := by
    refine (curveFunction_eq_zero_iff hc).2 ⟨hx, ?_⟩
    rw [hr.self_of_nhds, he, hsq]
  refine ⟨h0, ?_⟩
  set Z := (tube (line c t)).2.2 - 1 / 2 with hZ
  have hd : HasDerivAt (fun z : ℝ => 1 / 4 + c * bigonWidth (8 * z + 1 / 2) / 8)
      (c * bigonSlope (8 * Z + 1 / 2)) Z := by
    have h1 : HasDerivAt (fun z : ℝ => 8 * z + 1 / 2) 8 Z := by
      simpa using ((hasDerivAt_id Z).const_mul 8).add_const (1 / 2)
    have h2 := ((((hasDerivAt_bigonWidth (8 * Z + 1 / 2)).comp Z h1).const_mul c).div_const
      8).const_add (1 / 4)
    exact h2.congr_deriv (by ring)
  exact exists_hasFDerivAt_of_radius (ρ := fun z => 1 / 4 + c * bigonWidth (8 * z + 1 / 2) / 8)
    hc h0 hr hd

/-- At a zero on the outer arc, or anywhere on the circle for `c = 0`, the functions are
differentiable, with an orientation-preserving derivative. -/
theorem exists_hasFDerivAt_arc {c : ℝ} (hc : |c| ≤ 1) {p : ℝ × ℝ × ℝ}
    (h : p ∈ outerArc ∨ c = 0 ∧ p ∈ circle) :
    curveFunction c p = 0 ∧ ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (curveFunction c) L p ∧
      ∀ u₁ u₂, (L u₁).re * (L u₂).im - (L u₁).im * (L u₂).re = det3 u₁ u₂ (velocity 0 p) := by
  obtain ⟨hp, hr⟩ : p ∈ circle ∧ ∀ᶠ q in 𝓝 p, radius c q = 1 / 4 := by
    rcases h with h | ⟨rfl, h⟩
    · refine ⟨h.1, ?_⟩
      filter_upwards [eventually_perturb_eq_zero h] with q hq
      simp [radius, hq]
    · exact ⟨h, Filter.Eventually.of_forall radius_zero⟩
  have h0 : curveFunction c p = 0 := by
    refine (curveFunction_eq_zero_iff hc).2 ⟨hp.1, ?_⟩
    rw [hr.self_of_nhds, hp.2]
    norm_num
  refine ⟨h0, ?_⟩
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_of_radius (ρ := fun _ => 1 / 4) hc h0 hr
    (hasDerivAt_const _ _)
  refine ⟨L, hL, fun u₁ u₂ => ?_⟩
  rw [hdet, velocity_zero, mul_zero, zero_sub]

/-- **The zeros of the function of a curve.**  They lie on the outer arc, on the curve, or in
the images of the squares of the two coupons. -/
theorem mem_of_curveFunction_eq_zero {c : ℝ} (hc : |c| ≤ 1) {p : ℝ × ℝ × ℝ}
    (h : curveFunction c p = 0) :
    p ∈ outerArc ∨ (∃ t ∈ Icc (1 / 3 : ℝ) (2 / 3), p = tube (line c t)) ∨
      ∃ y ∈ Icc (1 / 4 : ℝ) (3 / 4), ∃ t,
        (t ∈ Icc (1 / 6 : ℝ) (1 / 3) ∨ t ∈ Icc (2 / 3 : ℝ) (5 / 6)) ∧
          p = tube (1 / 2, y, t) := by
  obtain ⟨hx, hr⟩ := (curveFunction_eq_zero_iff hc).1 h
  obtain ⟨hr0, hr1⟩ := radius_mem hc p
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 35 by norm_num)
  have h35 : (5 : ℝ) < Real.sqrt 35 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h35' : Real.sqrt 35 < 6 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have harc : perturb p = 0 →
      (p.2.1 - 1 / 2 ≤ 0 ∨ 1 / 576 ≤ (p.2.2 - 1 / 2) ^ 2) → p ∈ outerArc := by
    intro hp0 hor
    have he : (p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2 = 1 / 16 := by
      rw [hr, radius, hp0]
      norm_num
    refine ⟨⟨hx, he⟩, ?_⟩
    rcases hor with h1 | h1
    · linarith
    · nlinarith
  rcases le_or_gt (p.2.1 - 1 / 2) 0 with hy | hy
  · exact Or.inl (harc (perturb_eq_zero_of_outer (Or.inl (by linarith))) (Or.inl hy))
  set t := 8 * (p.2.2 - 1 / 2) + 1 / 2 with ht
  by_cases hout : t < 1 / 6 ∨ 5 / 6 < t
  · refine Or.inl (harc (perturb_eq_zero_of_outer (Or.inr ?_)) (Or.inr ?_))
    · rcases hout with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases hout with h1 | h1 <;> nlinarith
  rw [not_or, not_lt, not_lt] at hout
  have hz : (p.2.2 - 1 / 2) ^ 2 ≤ 1 / 576 := by nlinarith [hout.1, hout.2]
  have hY : 1 / 8 ≤ p.2.1 - 1 / 2 := by nlinarith
  have hpre := tube_preimage hY
  rw [hr, Real.sqrt_sq (by linarith), hx, radius, ← ht] at hpre
  have hy' : (1 : ℝ) / 2 + 8 * (1 / 4 + c * perturb p / 8 - 1 / 4) = 1 / 2 + c * perturb p := by
    ring
  rw [hy', show (1 : ℝ) / 2 + 8 * (1 / 2 - 1 / 2) = 1 / 2 by norm_num] at hpre
  by_cases hmid : t ∈ Icc (1 / 3 : ℝ) (2 / 3)
  · refine Or.inr (Or.inl ⟨t, hmid, ?_⟩)
    have hz' : (p.2.2 - 1 / 2) ^ 2 ≤ (1 / 48) ^ 2 := by nlinarith [hmid.1, hmid.2]
    have hy1 : 21 / 100 ≤ p.2.1 - 1 / 2 := by nlinarith
    have hy2 : p.2.1 - 1 / 2 ≤ 29 / 100 := by nlinarith
    rw [perturb_eq_bigonWidth (p := p)
      ⟨by linarith [hmid.1], by linarith [hmid.2]⟩ ⟨hy1, hy2⟩ (by rw [hx]; norm_num)] at hpre
    exact hpre.symm
  · refine Or.inr (Or.inr ⟨1 / 2 + c * perturb p, ?_, t, ?_, hpre.symm⟩)
    · obtain ⟨h0, h1⟩ := perturb_mem p
      obtain ⟨hc0, hc1⟩ := abs_le.1 hc
      constructor <;> nlinarith
    · rw [mem_Icc, not_and_or, not_le, not_le] at hmid
      rcases hmid with h1 | h1
      · exact Or.inl ⟨hout.1, h1.le⟩
      · exact Or.inr ⟨h1.le, hout.2⟩

end CGP.StandingUnknot

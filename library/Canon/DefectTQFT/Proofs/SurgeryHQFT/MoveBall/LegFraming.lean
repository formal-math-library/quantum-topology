/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnStrands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Tilt
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming

/-!
# The framings of legs read in a column

A framed velocity faces the viewer weakly when its framing, having no sideways part, is on the
side of the viewer.  In a column this is decided by one horizontal vector made of the velocity and
the framing.  It is so at a coupon when two numbers of the linear part have the right signs, on a
straight segment when the framing is on the right side of it, and on a vertical when the framing
is, where it has no part from left to right, towards the viewer.

## Main definitions

* `DefectTQFT.MoveBall.FacesViewer`: the weak rule.
* `DefectTQFT.MoveBall.planeAcross`: the horizontal vector of a velocity and a framing.

## Main results

* `DefectTQFT.MoveBall.ColumnShape.facesViewer_read`: the rule in a column, with
  `facesViewer_segment`, `facesViewer_vertical` and `facesViewer_core` for the three regimes.
* `DefectTQFT.MoveBall.ColumnShape.facesViewer_turnedRead_vertical`: a vertical where turns act.
* `DefectTQFT.MoveBall.front_of_legs`: the rule for the curves of a system from that for its legs.
-/

open Set Filter RibbonGraphB
open DefectTQFT.FRS (depthCoord re_depthCoord im_depthCoord)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

/-- Where the framing `n` has no sideways part across the velocity `v` it is towards the viewer. -/
def FacesViewer (v n : ℝ × ℝ × ℝ) : Prop :=
  (depthCoord v n).im = 0 → 0 < (depthCoord v n).re

/-- The horizontal vector in the span of a velocity and a framing. -/
def planeAcross (v n : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  v.2.2 • (n.1, n.2.1) - n.2.2 • (v.1, v.2.1)

theorem planeAcross_horizontal (v n : ℝ × ℝ × ℝ) :
    ((planeAcross v n).1, (planeAcross v n).2, (0 : ℝ)) = v.2.2 • n - n.2.2 • v := by
  simp [planeAcross, Prod.ext_iff, mul_comm]

/-- The rule does not depend on the rate of the curve. -/
theorem FacesViewer.smul {v n : ℝ × ℝ × ℝ} (h : FacesViewer v n) {a : ℝ} (ha : a ≠ 0) {b : ℝ}
    (hb : 0 < b) : FacesViewer (a • v) (b • n) := fun him => by
  simp only [FacesViewer, re_depthCoord, im_depthCoord, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h him ⊢
  have h₀ := h ((mul_eq_zero.1 (?_ : a * b * _ = 0)).resolve_left (mul_ne_zero ha hb.ne'))
  · calc (0 : ℝ) < _ := mul_pos (mul_pos (sq_pos_iff.2 ha) hb) h₀
      _ = _ := by ring
  · linear_combination him

/-- **The rule under a linear map that keeps horizontal planes.** -/
theorem facesViewer_map (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ u, (L u).2.2 = c * u.2.2) {v n : ℝ × ℝ × ℝ}
    (h : (L ((planeAcross v n).1, (planeAcross v n).2, 0)).2.1 = 0 →
      0 < v.2.2 * (L ((planeAcross v n).1, (planeAcross v n).2, 0)).1) :
    FacesViewer (L v) (L n) := fun him => by
  rw [planeAcross_horizontal, map_sub, map_smul, map_smul] at h
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  simp only [im_depthCoord, re_depthCoord, hL] at him ⊢
  have h₁ : v.2.2 * (L n).2.1 - n.2.2 * (L v).2.1 = 0 :=
    (mul_eq_zero.1 (by linear_combination him : c * _ = 0)).resolve_left hc
  have h₂ := h h₁
  refine (mul_pos_iff_of_pos_left (sq_pos_iff.2 (fun e : v.2.2 = 0 => by simp [e] at h₂))).1 ?_
  calc (0 : ℝ) < v.2.2 * (v.2.2 * (L n).1 - n.2.2 * (L v).1) *
        ((L v).2.1 ^ 2 + (c * v.2.2) ^ 2) :=
        mul_pos h₂ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.2
          (mul_ne_zero hc fun e => by simp [e] at h₂)))
    _ = _ := by linear_combination v.2.2 * (L v).1 * (L v).2.1 * h₁

/-- A form from left to right and a transverse one on two vectors. -/
theorem planForm_cross (f y a b : ℝ × ℝ) :
    planForm f a * planForm y b - planForm y a * planForm f b =
    (f.1 * y.2 - f.2 * y.1) * (a.1 * b.2 - a.2 * b.1) := by
  simp only [planForm]
  ring

namespace ColumnShape

variable (S : ColumnShape) (T : EndTurns) {x v n : ℝ × ℝ × ℝ}

/-- The derivative of the reading along a vector of the plane. -/
theorem fderiv_read_plane (w : ℝ × ℝ) :
    fderiv ℝ S.read x (w.1, w.2, 0) =
      (planForm (S.front x.2.2) w + planForm (S.across x.2.2) w *
          fderiv ℝ S.depth (S.sidePlace x, x.2.2) (1, 0),
        planForm (S.across x.2.2) w, 0) :=
  S.fderiv_read_horizontal x w.1 w.2

/-- **The rule in a column**: where the horizontal vector of velocity and framing has no part from
left to right it is towards the viewer. -/
theorem facesViewer_read (h : planForm (S.across x.2.2) (planeAcross v n) = 0 →
      0 < v.2.2 * planForm (S.front x.2.2) (planeAcross v n)) :
    FacesViewer (fderiv ℝ S.read x v) (fderiv ℝ S.read x n) := by
  refine facesViewer_map _ (S.deriv_level_pos x.2.2).ne' (S.fderiv_read_height x) ?_
  simp only [fderiv_read_plane]
  intro h₀
  simpa [h₀] using h h₀

/-- **On a straight segment** the framing is on the right side of it. -/
theorem facesViewer_segment {d : ℝ × ℝ} {c : ℝ} (hv : v ≠ 0) (hd : (v.1, v.2.1) = c • d)
    (h : 0 < (n.1 * d.2 - n.2.1 * d.1) * planForm (S.across x.2.2) d) :
    FacesViewer (fderiv ℝ S.read x v) (fderiv ℝ S.read x n) := by
  set f := S.front x.2.2
  set y := S.across x.2.2
  have hdet : 0 < f.1 * y.2 - f.2 * y.1 := S.det_pos x.2.2
  obtain ⟨hd₁, hd₂⟩ : v.1 = c * d.1 ∧ v.2.1 = c * d.2 := by simpa [Prod.ext_iff] using hd
  rcases eq_or_ne v.2.2 0 with hz | hz
  · have hc : c ≠ 0 := fun e => hv (by simp [Prod.ext_iff, hd₁, hd₂, hz, e])
    have hy : planForm y d ≠ 0 := right_ne_zero_of_mul h.ne'
    intro him
    have hV : fderiv ℝ S.read x v = _ :=
      congrArg _ (show v = ((c * d.1, c * d.2, 0) : ℝ × ℝ × ℝ) by
        simp [Prod.ext_iff, hd₁, hd₂, hz]) |>.trans (S.fderiv_read_plane (c * d.1, c * d.2))
    have hn := S.fderiv_read_height x n
    simp only [im_depthCoord, re_depthCoord, hV] at him ⊢
    have hyv : planForm (S.across x.2.2) (c * d.1, c * d.2) = c * planForm y d := by
      simp only [planForm, y]; ring
    have hfv : planForm (S.front x.2.2) (c * d.1, c * d.2) = c * planForm f d := by
      simp only [planForm, f]; ring
    simp only [hyv, hn, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero, hc, hy, or_self, or_false,
      (S.deriv_level_pos x.2.2).ne', false_or] at him
    have hN : fderiv ℝ S.read x n = _ :=
      congrArg _ (show n = (n.1, n.2.1, (0 : ℝ)) by simp [Prod.ext_iff, him]) |>.trans
        (S.fderiv_read_plane (n.1, n.2.1))
    simp only [hN, hyv, hfv]
    have key := planForm_cross f y (n.1, n.2.1) d
    calc (0 : ℝ) < c ^ 2 * (f.1 * y.2 - f.2 * y.1) *
          ((n.1 * d.2 - n.2.1 * d.1) * planForm y d) := by
          have := mul_pos (mul_pos (sq_pos_iff.2 hc) hdet) h
          exact this
      _ = _ := by linear_combination (-(c ^ 2) * planForm y d) * key
  · refine S.facesViewer_read fun h₀ => ?_
    have key := planForm_cross f y (planeAcross v n) d
    rw [h₀, zero_mul, sub_zero] at key
    have hw : (planeAcross v n).1 * d.2 - (planeAcross v n).2 * d.1 =
        v.2.2 * (n.1 * d.2 - n.2.1 * d.1) := by
      simp only [planeAcross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, hd₁, hd₂]
      ring
    rw [hw] at key
    refine (mul_pos_iff_of_pos_right (sq_pos_iff.2 (right_ne_zero_of_mul h.ne'))).1 ?_
    calc (0 : ℝ) < v.2.2 ^ 2 * (f.1 * y.2 - f.2 * y.1) *
          ((n.1 * d.2 - n.2.1 * d.1) * planForm y d) :=
          mul_pos (mul_pos (sq_pos_iff.2 hz) hdet) h
      _ = _ := by linear_combination (-v.2.2 * planForm y d) * key

/-- **On a vertical** the framing, where it has no part from left to right, points forwards. -/
theorem facesViewer_vertical (h₁ : v.1 = 0) (h₂ : v.2.1 = 0) (h₃ : v.2.2 ≠ 0)
    (h : planForm (S.across x.2.2) (n.1, n.2.1) = 0 →
      0 < (S.across x.2.2).2 * n.1 - (S.across x.2.2).1 * n.2.1) :
    FacesViewer (fderiv ℝ S.read x v) (fderiv ℝ S.read x n) := by
  refine S.facesViewer_read fun h₀ => ?_
  have hw : planeAcross v n = v.2.2 • (n.1, n.2.1) := by simp [planeAcross, h₁, h₂]
  rw [hw, planForm_smul, mul_eq_zero] at h₀
  have hy := h₀.resolve_left h₃
  have hp := h hy
  have key := planForm_cross (S.front x.2.2) (S.across x.2.2) (n.1, n.2.1)
    ((S.across x.2.2).1, (S.across x.2.2).2)
  rw [hy, zero_mul, sub_zero] at key
  rw [hw, planForm_smul, ← mul_assoc, ← sq]
  refine mul_pos (sq_pos_iff.2 h₃) (pos_of_mul_pos_left (by
    rw [key]
    exact mul_pos (S.det_pos x.2.2) (by dsimp only; linarith)) ?_)
  simp only [planForm]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The turned reading has the derivative of the reading between the ends. -/
theorem fderiv_turnedRead_of_mem (h : S.level x.2.2 ∈ Ioo (1 / 20 : ℝ) (19 / 20)) :
    fderiv ℝ (S.turnedRead T) x = fderiv ℝ S.read x :=
  Filter.EventuallyEq.fderiv_eq
    ((T.shear_eventuallyEq (x := S.read x) h).comp_tendsto S.contDiff_read.continuous.continuousAt)

/-- **On a vertical where turns act** the framing is not behind the preserved form. -/
theorem facesViewer_turnedRead_vertical (h₁ : v.1 = 0) (h₂ : v.2.1 = 0) (h₃ : v.2.2 ≠ 0)
    (hn : (n.1, n.2.1) ≠ 0)
    (h : 0 ≤ planForm (S.front x.2.2) (n.1, n.2.1) + planForm (S.across x.2.2) (n.1, n.2.1) *
      (fderiv ℝ S.depth (S.sidePlace x, x.2.2) (1, 0) + T.ratioAt (S.level x.2.2))) :
    FacesViewer (fderiv ℝ (S.turnedRead T) x v) (fderiv ℝ (S.turnedRead T) x n) := by
  have hcomp : fderiv ℝ (S.turnedRead T) x =
      (fderiv ℝ T.shear (S.read x)).comp (fderiv ℝ S.read x) :=
    fderiv_comp x (T.contDiff_shear.differentiable (by simp) _)
      (S.contDiff_read.differentiable (by simp) _)
  rw [hcomp]
  refine facesViewer_map _ (S.deriv_level_pos x.2.2).ne' (fun u => ?_) ?_
  · rw [ContinuousLinearMap.comp_apply, T.fderiv_shear_height, S.fderiv_read_height]
  have hw : planeAcross v n = v.2.2 • (n.1, n.2.1) := by simp [planeAcross, h₁, h₂]
  rw [ContinuousLinearMap.comp_apply, fderiv_read_plane, T.fderiv_shear_horizontal, hw,
    planForm_smul, planForm_smul]
  simp only [show (S.read x).2.2 = S.level x.2.2 from rfl]
  set D := fderiv ℝ S.depth (S.sidePlace x, x.2.2) (1, 0)
  set r := T.ratioAt (S.level x.2.2)
  set q := deriv (fun l => T.push (l, S.level x.2.2)) (T.form (S.read x))
  set X := planForm (S.front x.2.2) (n.1, n.2.1) with hX
  set Y := planForm (S.across x.2.2) (n.1, n.2.1) with hY
  intro h₀
  have h₀' : Y + q * (X + Y * D + r * Y) = 0 :=
    (mul_eq_zero.1 (by linear_combination h₀ : v.2.2 * _ = 0)).resolve_left h₃
  rcases h.lt_or_eq with hp | hp
  · calc (0 : ℝ) < v.2.2 ^ 2 * (X + Y * (D + r)) := mul_pos (sq_pos_iff.2 h₃) hp
      _ = _ := by linear_combination (v.2.2 ^ 2 * r) * h₀'
  · exfalso
    have hy : Y = 0 := by linear_combination h₀' + q * hp
    have hx : X = 0 := by linear_combination (-(D + r)) * hy - hp
    have hd := (S.det_pos x.2.2).ne'
    simp only [hX, hY, planForm] at hx hy
    refine hn (Prod.ext ?_ ?_)
    · exact (mul_eq_zero.1 (by linear_combination (S.across x.2.2).2 * hx - (S.front x.2.2).2 * hy :
        ((S.front x.2.2).1 * (S.across x.2.2).2 - (S.front x.2.2).2 * (S.across x.2.2).1) * n.1 =
          0)).resolve_left hd
    · exact (mul_eq_zero.1 (by linear_combination (S.front x.2.2).1 * hy - (S.across x.2.2).1 * hx :
        ((S.front x.2.2).1 * (S.across x.2.2).2 - (S.front x.2.2).2 * (S.across x.2.2).1) * n.2.1 =
          0)).resolve_left hd

end ColumnShape

/-! ### The legs of the model -/

/-- **Along a leg of the model the horizontal vector of velocity and framing stays in one
quarter.** -/
theorem planeAcross_leg (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let v := deriv (DualModel.leg j) u
    let w := planeAcross v (DualModel.legFraming j u)
    0 ≤ v.2.2 * w.1 ∧ v.2.2 * w.2 ≤ 0 ∧ 0 < v.2.2 * w.1 - v.2.2 * w.2 := by
  intro v w
  have hv : v.2.2 = outward (DualModel.isUpper j) * (17 / 60) := DualModel.deriv_leg_snd_snd j u
  have hsq : 0 < v.2.2 ^ 2 := by
    rw [hv]; cases DualModel.isUpper j <;> norm_num [outward]
  set z := DualModel.height j u with hz
  obtain ⟨hb₀, hb₁⟩ := DualModel.blend_mem_Icc z
  have habs : |z| = 1 / 20 + 17 / 60 * u := DualModel.abs_height hu.1
  by_cases hlow : |z| ≤ 1 / 4
  · have hn : DualModel.legFraming j u = DualModel.front z := by
      simp [DualModel.legFraming, ← hz, DualModel.blend_eq_zero hlow]
    have hπ := Real.pi_pos
    have ha : DualModel.angle z ∈ Icc (-(Real.pi / 2)) 0 := by
      have a₀ := Real.smoothTransition.nonneg (10 * z + 2)
      have a₁ := Real.smoothTransition.le_one (10 * z + 2)
      have b₀ := Real.smoothTransition.nonneg (10 * z - 1)
      have b₁ := Real.smoothTransition.le_one (10 * z - 1)
      constructor <;> simp only [DualModel.angle] <;> nlinarith
    have hc : 0 ≤ Real.cos (DualModel.angle z) :=
      Real.cos_nonneg_of_mem_Icc ⟨ha.1, ha.2.trans (by linarith)⟩
    have hs : Real.sin (DualModel.angle z) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le ha.2 (by linarith [ha.1])
    have hone := Real.sin_sq_add_cos_sq (DualModel.angle z)
    simp only [w, hn, planeAcross, DualModel.front, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, zero_mul, sub_zero, ← mul_assoc, ← sq]
    refine ⟨mul_nonneg hsq.le hc, mul_nonpos_iff.2 (Or.inl ⟨hsq.le, hs⟩), ?_⟩
    rw [← mul_sub]
    exact mul_pos hsq (by nlinarith)
  · rw [not_le] at hlow
    have hev : ∀ᶠ t in 𝓝 u, 1 / 4 < |DualModel.height j t| :=
      (isOpen_lt continuous_const (DualModel.contDiff_height j).continuous.abs).mem_nhds hlow
    have hline : DualModel.leg j =ᶠ[𝓝 u] fun t => DualModel.height j t •
        (if DualModel.isUpper j then (DualModel.side j, 0, 1) else (0, -DualModel.side j, 1) :
          ℝ × ℝ × ℝ) := by
      filter_upwards [hev, eventually_gt_nhds (show -(3 / 17 : ℝ) < u by linarith [hu.1])]
        with t ht ht'
      have hd : |DualModel.height j t| = 1 / 20 + 17 / 60 * t := by
        rw [DualModel.height, abs_mul, DualModel.abs_outward, one_mul, abs_of_pos (by linarith)]
      rw [DualModel.leg, DualModel.radius_eq_abs ht.le, hd]
      cases hup : DualModel.isUpper j <;>
        simp only [DualModel.turn, DualModel.height, hup, outward]
      · rw [DualModel.angle_eq_zero (by simp; linarith)]
        simp; ring
      · rw [DualModel.angle_eq_quarter (by simp; linarith)]
        simp; ring
    have hd : v = v.2.2 •
        (if DualModel.isUpper j then (DualModel.side j, 0, 1) else (0, -DualModel.side j, 1) :
          ℝ × ℝ × ℝ) := by
      simp only [v]
      rw [hline.deriv_eq, (((DualModel.contDiff_height j).differentiable (by simp)
        u).hasDerivAt.smul_const _).deriv, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
      cases DualModel.isUpper j <;> simp
    have hn : DualModel.legFraming j u = (1 - DualModel.blend z) •
          (if DualModel.isUpper j then (0, -1, 0) else (1, 0, 0) : ℝ × ℝ × ℝ) +
        (DualModel.blend z / 2) • (DualModel.vertex (DualModel.firstVertex j) -
          DualModel.vertex (DualModel.lastVertex j)) := by
      rw [DualModel.legFraming, ← hz, DualModel.front]
      cases hup : DualModel.isUpper j <;> simp only [hz, DualModel.height, hup, outward]
      · rw [DualModel.angle_eq_zero (by simp; linarith)]
        simp
      · rw [DualModel.angle_eq_quarter (by simp; linarith)]
        simp
    simp only [w]
    generalize DualModel.blend z = B at hn hb₀ hb₁
    rw [hn]
    rw [hd]
    fin_cases j <;>
      simp [planeAcross, DualModel.isUpper, DualModel.side, DualModel.vertex,
        DualModel.firstVertex, DualModel.lastVertex] <;>
      and_intros <;> nlinarith [hsq, mul_nonneg hsq.le hb₀,
        mul_nonneg hsq.le (sub_nonneg.2 hb₁)]

/-- **At a coupon**: the forms from left to right of the images of the two axes of the model have
opposite signs or the sign of the orientation of these images. -/
theorem ColumnShape.facesViewer_core (S : ColumnShape) {x v n : ℝ × ℝ × ℝ}
    (o : Equiv.Perm (Fin 5)) (k : Fin 5) {c r : ℝ} (hc : 0 < c) (hr : r ≠ 0) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : (v.1, v.2.1) = c • cellSpread o k (deriv (DualModel.leg j) u) ∧
      v.2.2 = r * (deriv (DualModel.leg j) u).2.2)
    (hn : (n.1, n.2.1) = c • cellSpread o k (DualModel.legFraming j u) ∧
      n.2.2 = r * (DualModel.legFraming j u).2.2)
    (h : let e₁ := cellSpread o k (1, 0, 0)
      let e₂ := cellSpread o k (0, 1, 0)
      planForm (S.across x.2.2) e₁ * planForm (S.across x.2.2) e₂ < 0 ∨
        0 < (e₁.1 * e₂.2 - e₁.2 * e₂.1) *
          (planForm (S.across x.2.2) e₁ + planForm (S.across x.2.2) e₂)) :
    FacesViewer (fderiv ℝ S.read x v) (fderiv ℝ S.read x n) := by
  set a := deriv (DualModel.leg j) u
  set b := DualModel.legFraming j u
  obtain ⟨hp, hq, hpq⟩ := planeAcross_leg j hu
  set p := a.2.2 * (planeAcross a b).1
  set q := a.2.2 * (planeAcross a b).2
  set e₁ := cellSpread o k (1, 0, 0)
  set e₂ := cellSpread o k (0, 1, 0)
  set f := S.front x.2.2
  set y := S.across x.2.2
  have hw : a.2.2 • planeAcross v n = (r * c) • (p • e₁ + q • e₂) := by
    have hneg : ∀ v, cellSpread o k (-v) = -cellSpread o k v := fun v => by
      simpa using cellSpread_smul o k (-1) v
    have e : p • ((1, 0, 0) : ℝ × ℝ × ℝ) + q • ((0, 1, 0) : ℝ × ℝ × ℝ) =
        a.2.2 • (a.2.2 • b + -(b.2.2 • a)) := by
      rw [← sub_eq_add_neg, ← planeAcross_horizontal]
      simp [p, q]
    have e' := congrArg (cellSpread o k) e
    simp only [cellSpread_add, cellSpread_smul, hneg] at e'
    simp only [e₁, e₂, e']
    rw [planeAcross, hv.1, hv.2, hn.1, hn.2]
    module
  refine S.facesViewer_read fun h₀ => ?_
  have hy := congrArg (planForm y) hw
  have hf := congrArg (planForm f) hw
  simp only [planForm_smul, planForm_add] at hy hf
  rw [show planForm y (planeAcross v n) = 0 from h₀, mul_zero] at hy
  have hy₀ : p * planForm y e₁ + q * planForm y e₂ = 0 :=
    (mul_eq_zero.1 hy.symm).resolve_left (mul_ne_zero hr hc.ne')
  have hcase : ¬planForm y e₁ * planForm y e₂ < 0 := fun hneg => by
    have hsum : p * planForm y e₁ ^ 2 + q * (planForm y e₁ * planForm y e₂) = 0 := by
      linear_combination planForm y e₁ * hy₀
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg hp (sq_nonneg _))
      (mul_nonneg_iff.2 (Or.inr ⟨hq, hneg.le⟩))).1 hsum
    linarith [(mul_eq_zero.1 h₁).resolve_right (pow_ne_zero 2 (left_ne_zero_of_mul hneg.ne)),
      (mul_eq_zero.1 h₂).resolve_right hneg.ne]
  have h₁ := h.resolve_left hcase
  have key := planForm_cross f y e₁ e₂
  have hdet : 0 < f.1 * y.2 - f.2 * y.1 := S.det_pos x.2.2
  rw [hv.2, mul_assoc, hf]
  refine (mul_pos_iff_of_pos_right (sq_pos_iff.2 (right_ne_zero_of_mul h₁.ne'))).1 ?_
  calc (0 : ℝ) < r ^ 2 * c * (f.1 * y.2 - f.2 * y.1) * (p - q) *
        ((e₁.1 * e₂.2 - e₁.2 * e₂.1) * (planForm y e₁ + planForm y e₂)) :=
        mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_iff.2 hr) hc) hdet) hpq) h₁
    _ = _ := by
        linear_combination (-(r ^ 2) * c * (p - q) * (planForm y e₁ + planForm y e₂)) * key -
          r ^ 2 * c * (planForm f e₁ + planForm f e₂) * (planForm y e₁ + planForm y e₂) * hy₀

/-! ### The curves of a system -/

variable {K : Set (ℝ × ℝ × ℝ)} {T : TetraSystem K (Subtype.val ⁻¹' frontier K)}
  {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {cut : Fin T.card × Fin 4 → ℝ}

/-- **The curves of a read system obey the rule when its legs and sewn faces do.** -/
theorem front_of_legs (hT : T.IsInnerRegular) (hf : LatticeConjectures.Skein.IsPositiveMap f univ)
    (hcut : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1)
    (hleg : ∀ c, ∀ u ∈ Ico (0 : ℝ) 1, (T.mate c = none → u ≤ cut c) →
      FacesViewer (fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)
          (deriv (DualModel.leg c.2) u))
        (fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u) (DualModel.legFraming c.2 u)))
    (hsew : ∀ a b, T.mate a = some b → T.outgoing a = true →
      FacesViewer (fderiv ℝ (f ∘ T.spaceSew a b) 0 (0, 0, 1))
        (fderiv ℝ (f ∘ T.spaceSew a b) 0 (1, 0, 0)))
    (a : T.Arc) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    FacesViewer (derivWithin (T.readStrand f cut a.1) (Icc 0 1) s)
      (T.readFraming f cut a.1 s) := by
  obtain ⟨c, u, hu, hle, -, harc, rfl⟩ :=
    TetraSystem.exists_readPoint (f := f) hcut a.2 hs
  rcases hu.2.lt_or_eq with hlt | rfl
  · obtain ⟨k, hk, h⟩ := TetraSystem.exists_read_velocity hT hf hcut c
    obtain ⟨-, -, h₁, h₂⟩ := h u ⟨hu.1, hlt⟩ hle
    rw [harc] at h₁ h₂
    rw [h₁, h₂, map_smul]
    simpa using (hleg c u ⟨hu.1, hlt⟩ hle).smul (fun e => by simp [e] at hk : k ≠ 0) one_pos
  · have ha : ∃ b, T.mate a.1 = some b := by
      rcases hm : T.mate c with _ | d
      · linarith [(hcut c hm).2, hle hm]
      · by_cases hc : T.IsArc c
        · exact ⟨d, by rw [← show c = a.1 from congrArg Subtype.val
            ((T.arcOf_of_isArc hc).symm.trans harc), hm]⟩
        · exact ⟨c, by rw [← show d = a.1 from
            (T.arcOf_val_of_not hc hm).symm.trans (congrArg Subtype.val harc),
            T.mate_symm c d hm]⟩
    obtain ⟨b, hb⟩ := ha
    have hp : T.readParam cut c 1 = 1 / 2 := by
      rcases hm : T.mate c with _ | d
      · linarith [(hcut c hm).2, hle hm]
      · cases ho : T.outgoing c <;> norm_num [TetraSystem.readParam, hm, ho]
    obtain ⟨-, h₁, h₂⟩ := TetraSystem.read_crossing (cut := cut) hT hf hb
    rw [hp, h₁, h₂]
    exact (hsew a.1 b hb (a.2.resolve_right (by simp [hb]))).smul (by norm_num) (by norm_num)

end DefectTQFT.MoveBall

end

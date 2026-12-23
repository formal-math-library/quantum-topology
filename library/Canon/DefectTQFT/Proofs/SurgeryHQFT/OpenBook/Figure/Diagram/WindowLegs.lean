/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Branch
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpiderLegs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowMoves
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegRegimes
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedFraming
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedPass

/-!
# The legs of a window on the screen

A leg of the moved spider of a window is seen in three stretches.  In the middle it is the linear
state after all shears, tiny with the factor of the squeeze, so its height is strictly monotone.
On the straight stretch it is the staged line of its ray, at the share after the squeeze, as long
as its height is below the corner of the bend.  Next to its face nothing is sheared, so there the
height is strictly monotone, and the bend does not change heights.  So nowhere is the leg seen
from the front as a point.

## Main definitions

* `Cell.windowLeg`: a leg of the moved spider on the screen.
* `Cell.windowCentre`, `Cell.windowScale`: the middle and the scales of a moved window.
* `Cell.windowPoint`: the squeezed leg in the frame of the window.
* `Cell.IsInner`: the squeezed middle is inside all ranges.

## Main results

* `Cell.windowLeg_inner`, `Cell.windowLeg_ray`: the middle and the straight stretch.
* `Cell.outward_mul_deriv_windowLeg_height_neg`: the height beyond the turns.
* `Cell.deriv_windowLeg_snd_ne_zero`: a leg is immersed from the front.
* `Cell.eventually_isInner`: a small factor brings the middle inside.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (staged stage state gain legHeight)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary leg height isUpper)
open MoveBall (squeezeTo radiusSq squeezeInnerSq squeezeOuterSq solid)
open Coordinates (screen straightScale screenFrame)

/-! ### The share near the middle -/

/-- Near the middle the squeeze multiplies the share by its factor. -/
theorem squeezedShare_of_le (l : ℝ) {t : ℝ} (ht : t ∈ Icc (12 / 17 : ℝ) (15 / 17)) :
    squeezedShare l t = l * legShare t := by
  have h₁ := squeezeTo_slot_leg (1 : Equiv.Perm (Fin 4)) 0 l ht.1
  rw [squeezeTo_slot_leg_inner 1 0 l ⟨by linarith [ht.1], ht.2⟩, slot_leg 1 0 ht.1, smul_smul]
    at h₁
  refine (smul_left_injective ℝ (fun h0 => ?_) h₁).symm
  have h' := MoveBall.radiusSq_leg_one ((1 : Equiv.Perm (Fin 4)).symm 0)
  norm_num [h0, radiusSq] at h'

/-- At the end of the middle the share is three quarters of the factor. -/
theorem squeezedShare_middle (l : ℝ) : squeezedShare l (12 / 17) = l * (3 / 4) := by
  rw [squeezedShare_of_le l ⟨le_rfl, by norm_num⟩]
  norm_num [legShare]

/-- Outside the middle the share after the squeeze is strictly monotone. -/
theorem strictMonoOn_squeezedShare {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) :
    StrictMonoOn (squeezedShare l) (Ici (12 / 17)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t _ => (differentiableAt_squeezedShare l t).continuousAt.continuousWithinAt)
    fun t ht => by
      rw [interior_Ici] at ht
      exact deriv_squeezedShare_pos hl (by simp only [legShare]; linarith [ht.out])

/-! ### A moved leg -/

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- **A leg of the moved spider of a window on the screen.** -/
def windowLeg (k : Fin l.length) (B : Coordinates.SpiderMove) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (ε : ℝ) (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  screen n ε (B.apply 1
    (spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k (leg j t)))

/-- A squeezed leg in the frame of a window. -/
def windowPoint (σ : Equiv.Perm (Fin 4)) (B : Coordinates.SpiderMove)
    (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  B.frame (squeezeTo B.factor 1 (S (slot σ (leg j t))))

/-- The middle of a moved window on the screen. -/
def windowCentre (n : ℕ) (ε : ℝ) (B : Coordinates.SpiderMove) : ℝ × ℝ :=
  ((screen n ε B.origin).2.1 + 4 / 3 * straightScale n * B.shift.2, (screen n ε B.origin).2.2)

/-- The scales across and of the height of a window on the screen. -/
def windowScale (n : ℕ) (ε : ℝ) : ℝ × ℝ :=
  (4 / 3 * straightScale n, 1 / (1 - 2 * ε))

theorem windowScale_pos {ε : ℝ} (hε : ε < 1 / 2) :
    0 < (windowScale n ε).1 ∧ 0 < (windowScale n ε).2 :=
  ⟨mul_pos (by norm_num) (Coordinates.straightScale_pos n),
    one_div_pos.2 (by linarith)⟩

/-- **The middle of the squeeze is inside all ranges**: there every shear is linear, and the
image has size less than `b`. -/
def IsInner (B : Coordinates.SpiderMove) (b : ℝ) : Prop :=
  ∀ w ∈ solid, (∀ i < 4, |B.factor * (B.frame w).1| ≤ (stage B.forms B.ratio B.range i).reach) ∧
    (∀ i < 4, |B.factor * gain B.forms (B.frame w) i| ≤ (stage B.forms B.ratio B.range i).width) ∧
      ‖B.factor • state B.forms (B.frame w) 4‖ < b

/-- The images under the linear shears depend continuously on the point. -/
private theorem continuous_state_gain (g : ℕ → ℝ × ℝ) : ∀ i,
    Continuous (fun v => state g v i) ∧ Continuous fun v => gain g v i := by
  have hs : ∀ i, Continuous fun v => state g v i := by
    intro i
    induction i with
    | zero => exact continuous_id
    | succ i ih =>
      unfold ScreenShear.state ScreenShear.screenPoint ScreenShear.kept ScreenShear.moved
      cases i % 2 == 1 <;> simp only [cond_false, cond_true] <;> fun_prop
  refine fun i => ⟨hs i, ?_⟩
  have := hs i
  unfold ScreenShear.gain ScreenShear.kept
  cases i % 2 == 1 <;> simp only [cond_false, cond_true] <;> fun_prop

/-- **A small factor brings the middle inside.** -/
theorem eventually_isInner (B : Coordinates.SpiderMove) (hP : 0 < B.ratio) (hξ : 0 < B.range)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝 (0 : ℝ), IsInner { B with factor := x } b := by
  have key : ∀ {f : ℝ × ℝ × ℝ → ℝ}, Continuous f → ∀ {c : ℝ}, 0 < c →
      ∀ᶠ x : ℝ in 𝓝 0, ∀ w ∈ solid, |x * f w| < c := fun {f} hf {c} hc => by
    refine isCompact_solid.eventually_forall_of_forall_eventually fun w _ => ?_
    exact ((continuous_fst.mul (hf.comp continuous_snd)).abs.continuousAt
      (x := ((0 : ℝ), w))).eventually_lt continuousAt_const (by simpa using hc)
  have h₁ := fun i : Fin 4 => key (B.frame.continuous.fst)
    (ScreenShear.reach_pos (g := B.forms) hP hξ i)
  have h₂ := fun i : Fin 4 => key ((continuous_state_gain B.forms i).2.comp B.frame.continuous)
    (ScreenShear.width_pos (g := B.forms) hP hξ i)
  have h₃ := key ((continuous_state_gain B.forms 4).1.comp B.frame.continuous).norm hb
  filter_upwards [eventually_all.2 h₁, eventually_all.2 h₂, h₃] with x hx₁ hx₂ hx₃ w hw
  refine ⟨fun i hi => (hx₁ ⟨i, hi⟩ w hw).le, fun i hi => (hx₂ ⟨i, hi⟩ w hw).le, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, ← abs_norm (state B.forms (B.frame w) 4), ← abs_mul]
  exact hx₃ w hw

variable {hr} {k : Fin l.length} {μ : Fin 4 → ℝ} {B : Coordinates.SpiderMove}
  (hB : IsWindowMove hr k μ B) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {η ε : ℝ} {j : Fin 4}

include hB

/-- The frame reads the height of the model backwards. -/
theorem frame_snd_snd (u : ℝ × ℝ × ℝ) :
    (B.frame u).2.2 = -(MoveBall.rate / (4 * l.length)) * u.2.2 := by
  rw [← hB.frame_apply u, hB.origin_eq]
  simp only [screenFrame, toSpace, windowTime, Prod.snd_zero]
  ring

/-- The height at the end of the ray `i`. -/
theorem line_snd_snd (i : Fin 4) :
    (B.frame (leg i 1)).2.2 = -(MoveBall.rate / (4 * l.length)) * (outward (isUpper i) / 3) := by
  rw [frame_snd_snd hB, DualModel.leg_snd_snd, height]
  ring

theorem screenFrame_spider (w : ℝ × ℝ × ℝ) : screenFrame B.origin
    (spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k w) =
      B.frame (S (slot l[k.1].order w)) :=
  hB.frame_apply _

/-- A moved leg is the squeezed leg, sheared and bent. -/
theorem windowLeg_eq (t : ℝ) : windowLeg hr k B S ε j t = screen n ε B.origin +
    (straightScale n * (B.bend 1 (staged B.forms B.ratio B.range 1
        (windowPoint l[k.1].order B S j t))).1,
      4 / 3 * straightScale n * (B.bend 1 (staged B.forms B.ratio B.range 1
        (windowPoint l[k.1].order B S j t))).2.1,
      (B.bend 1 (staged B.forms B.ratio B.range 1
        (windowPoint l[k.1].order B S j t))).2.2 / (1 - 2 * ε)) := by
  rw [windowLeg, B.screen_apply, screenFrame_spider hB]
  simp only [Coordinates.SpiderMove.inFrame, B.frame.symm_apply_apply, windowPoint]

/-- **The bend does not change heights.** -/
theorem windowLeg_height (t : ℝ) : (windowLeg hr k B S ε j t).2.2 = (windowCentre n ε B).2 +
    (windowScale n ε).2 *
      (staged B.forms B.ratio B.range 1 (windowPoint l[k.1].order B S j t)).2.2 := by
  rw [windowLeg_eq hB]
  simp [Coordinates.SpiderMove.bend, Coordinates.SpiderMove.shiftVec, windowCentre, windowScale]
  ring

/-- **Below the corner of the bend** the leg is the sheared point, translated. -/
theorem windowLeg_flat {t : ℝ}
    (h : |(staged B.forms B.ratio B.range 1 (windowPoint l[k.1].order B S j t)).2.2| ≤
      B.corner * B.height) :
    windowLeg hr k B S ε j t =
      ((screen n ε B.origin).1 +
          straightScale n * ((windowPoint l[k.1].order B S j t).1 + B.shift.1),
        (windowCentre n ε B).1 + (windowScale n ε).1 *
          (staged B.forms B.ratio B.range 1 (windowPoint l[k.1].order B S j t)).2.1,
        (windowCentre n ε B).2 + (windowScale n ε).2 *
          (staged B.forms B.ratio B.range 1 (windowPoint l[k.1].order B S j t)).2.2) := by
  rw [windowLeg_eq hB, Coordinates.SpiderMove.bend_of_abs_le hB.toIsFit h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Coordinates.SpiderMove.shiftVec, windowCentre, windowScale, staged,
      ScreenShear.stagedUpTo_fst] <;> ring

omit hB in
theorem contDiff_windowLeg (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (windowLeg hr k B S ε j) := by
  have h : ContDiff ℝ ∞ fun t =>
      spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k (leg j t) :=
    (contDiff_spider (centres W (hr.depth (k.1 + 1))) l[k.1] hS l.length k.1).comp
      (DualModel.contDiff_leg j)
  have h' : ContDiff ℝ ∞ fun t =>
      B.apply 1 (spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k (leg j t)) :=
    B.contDiff_apply.comp
      (f := fun t => ((1 : ℝ), spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k
        (leg j t))) ((contDiff_const (c := (1 : ℝ))).prodMk h)
  exact (Coordinates.contDiff_screen n ε).comp h'

/-! ### The middle -/

section Middle

variable (hid : ∀ w, (∀ i, η ≤ bary w i) → S w = w) (hη : η ≤ 1 / 400) {b : ℝ}
  (hin : IsInner B b) (hb : b ≤ B.corner * B.height)

include hid hη hin hb

/-- **In the middle a leg is seen by the linear state after all shears.** -/
theorem windowLeg_inner {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17)) :
    windowLeg hr k B S ε j t =
      ((screen n ε B.origin).1 + straightScale n *
          (B.factor * (B.frame (slot l[k.1].order (leg j t))).1 + B.shift.1),
        (windowCentre n ε B).1 + (windowScale n ε).1 *
          (B.factor * (state B.forms (B.frame (slot l[k.1].order (leg j t))) 4).2.1),
        (windowCentre n ε B).2 + (windowScale n ε).2 *
          (B.factor * (state B.forms (B.frame (slot l[k.1].order (leg j t))) 4).2.2)) := by
  obtain ⟨hx, hg, hs⟩ := hin _ (slot_mem_solid l[k.1].order
    (MoveBall.leg_mem_solid _ ⟨ht.1, ht.2.trans (by norm_num)⟩))
  have hp : windowPoint l[k.1].order B S j t =
      B.factor • B.frame (slot l[k.1].order (leg j t)) := by
    rw [windowPoint, squeezeTo_straighten_leg_inner _ j hid hη B.factor ht, map_smul]
  have hst := ScreenShear.staged_core (zero_lt_one.trans_le hB.one_le_ratio) hB.range_pos hx hg
  have hle := ((norm_snd_le _).trans (norm_snd_le _)).trans (hs.le.trans hb)
  rw [windowLeg_flat hB (by rw [hp, hst]; simpa [Real.norm_eq_abs] using hle), hp, hst]
  simp

variable {ν : ℝ}
  (hlast : ∀ v, (state B.forms (B.frame (slot l[k.1].order v)) 4).2.2 = ν * v.2.2)

include hlast

/-- In the middle the height is that of the model, scaled. -/
theorem windowLeg_inner_height {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17)) :
    (windowLeg hr k B S ε j t).2.2 =
      (windowCentre n ε B).2 + (windowScale n ε).2 * (B.factor * (ν * height j t)) := by
  rw [windowLeg_inner hB hid hη hin hb ht]
  simp only [hlast, DualModel.leg_snd_snd]

/-- **In the middle the height is strictly monotone.** -/
theorem deriv_windowLeg_inner_height (hS : ContDiff ℝ ∞ S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (15 / 17)) :
    deriv (fun x => (windowLeg hr k B S ε j x).2.2) t =
      (windowScale n ε).2 * (B.factor * (ν * (outward (isUpper j) * (17 / 60)))) := by
  have hf : ContDiff ℝ ∞ fun x => (windowLeg hr k B S ε j x).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_windowLeg hS))
  have h := (((((DualModel.contDiff_height j).differentiable (by simp) t).hasDerivAt.const_mul
    ν).const_mul B.factor).const_mul (windowScale n ε).2).const_add (windowCentre n ε B).2
  rw [← DualModel.deriv_height j t]
  exact ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 15 / 17)) t ht).eq_deriv _
    (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (h.hasDerivWithinAt.congr (fun y hy => windowLeg_inner_height hB hid hη hin hb hlast hy)
      (windowLeg_inner_height hB hid hη hin hb hlast ht))

end Middle

/-! ### The straight stretch -/

section Ray

variable (hid : ∀ w, (∀ i, η ≤ bary w i) → S w = w) (hη : η ≤ 1 / 400)

include hid hη

omit hB hη in
/-- The squeezed leg on the straight stretch. -/
theorem windowPoint_ray {t : ℝ} (ht : 12 / 17 ≤ t) (hc : legShare t ≤ 1 - 4 * η) :
    windowPoint l[k.1].order B S j t =
      squeezedShare B.factor t • B.frame (leg (l[k.1].order.symm j) 1) := by
  rw [windowPoint, hid _ fun a => ?_, squeezeTo_slot_leg _ j B.factor ht, map_smul]
  have h0 : 0 ≤ legShare t := by simp only [legShare]; linarith
  rw [slot_leg _ j ht, MoveBall.bary_smul_leg_one]
  split <;> linarith

omit hη in
/-- The height on the straight stretch. -/
theorem windowLeg_ray_height {t : ℝ} (ht : 12 / 17 ≤ t) (hc : legShare t ≤ 1 - 4 * η) :
    (windowLeg hr k B S ε j t).2.2 = (windowCentre n ε B).2 + (windowScale n ε).2 *
      legHeight B.forms B.ratio B.range (B.frame (leg (l[k.1].order.symm j) 1))
        (squeezedShare B.factor t) := by
  rw [windowLeg_height hB, windowPoint_ray hid ht hc]
  rfl

omit hη in
/-- **The straight stretch below the corner of the bend is a staged line.** -/
theorem windowLeg_ray {t : ℝ} (ht : 12 / 17 ≤ t) (hc : legShare t ≤ 1 - 4 * η)
    (hflat : |squeezedShare B.factor t * (B.frame (leg (l[k.1].order.symm j) 1)).2.2| +
      8 * B.range ≤ B.corner * B.height) :
    windowLeg hr k B S ε j t =
      ((screen n ε B.origin).1 + straightScale n *
          (squeezedShare B.factor t * (B.frame (leg (l[k.1].order.symm j) 1)).1 + B.shift.1),
        (windowCentre n ε B).1 + (windowScale n ε).1 *
          (staged B.forms B.ratio B.range 1
            (squeezedShare B.factor t • B.frame (leg (l[k.1].order.symm j) 1))).2.1,
        (windowCentre n ε B).2 + (windowScale n ε).2 *
          (staged B.forms B.ratio B.range 1
            (squeezedShare B.factor t • B.frame (leg (l[k.1].order.symm j) 1))).2.2) := by
  set x := squeezedShare B.factor t • B.frame (leg (l[k.1].order.symm j) 1)
  have hp := windowPoint_ray (k := k) (B := B) (j := j) hid ht hc
  rw [windowLeg_flat hB ?_, hp]
  · rfl
  rw [hp]
  have h := ((norm_snd_le _).trans (norm_snd_le _)).trans
    (Coordinates.SpiderMove.norm_staged_sub_le hB.toIsFit ⟨zero_le_one, le_rfl⟩ x)
  rw [Real.norm_eq_abs, Prod.snd_sub, Prod.snd_sub] at h
  have := abs_sub_abs_le_abs_sub (staged B.forms B.ratio B.range 1 x).2.2 x.2.2
  have e : x.2.2 = squeezedShare B.factor t * (B.frame (leg (l[k.1].order.symm j) 1)).2.2 := by
    simp [x]
  rw [← e] at hflat
  linarith

end Ray

/-! ### Next to the face -/

section Outer

variable (hnear : ∀ w ∈ solid, ‖S w - w‖ ≤ η) (hη : η ≤ 1 / 400)
  (hfar : ∀ v, ‖v - leg (l[k.1].order.symm j) 1‖ ≤ 3 * η → 2 * B.range < |(B.frame v).1|)

include hnear hη hfar

omit hB in
/-- Next to its face a leg is out of the squeeze and beyond all shears. -/
theorem windowPoint_outer {t : ℝ} (ht : t ∈ Icc (12 / 17 : ℝ) 1) (hc : 1 - 4 * η ≤ legShare t) :
    windowPoint l[k.1].order B S j t = B.frame (S (slot l[k.1].order (leg j t))) ∧
      2 * B.range < |(windowPoint l[k.1].order B S j t).1| := by
  obtain ⟨h₁, h₂⟩ := straighten_leg_near_end l[k.1].order j hnear hη ht hc
  rw [windowPoint, MoveBall.squeezeTo_eq_self _ _ h₂.le]
  exact ⟨rfl, hfar _ h₁⟩

/-- **Next to its face the height of a leg is that of the model**, backwards. -/
theorem windowLeg_height_outer (hS : ContDiff ℝ ∞ S) {t : ℝ} (ht : t ∈ Icc (12 / 17 : ℝ) 1)
    (hc : 1 - 4 * η ≤ legShare t) : ∀ᶠ x in 𝓝 t, (windowLeg hr k B S ε j x).2.2 =
      (windowCentre n ε B).2 + (windowScale n ε).2 * (-(MoveBall.rate / (4 * l.length)) *
        (squeezeTo B.factor 1 (S (slot l[k.1].order (leg j x)))).2.2) := by
  have hP := zero_lt_one.trans_le hB.one_le_ratio
  have hcont : Continuous fun x => |(windowPoint l[k.1].order B S j x).1| :=
    (B.frame.continuous.comp ((MoveBall.contDiff_squeezeTo B.factor).continuous.comp
      (continuous_const.prodMk (hS.continuous.comp ((contDiff_slot _).continuous.comp
        (DualModel.contDiff_leg j).continuous))))).fst.abs
  filter_upwards [hcont.continuousAt.eventually
    (lt_mem_nhds (windowPoint_outer hnear hη hfar ht hc).2)] with x hx
  rw [windowLeg_height hB, ScreenShear.staged_of_reach hP hB.range_pos fun i _ => ?_,
    ← frame_snd_snd hB]
  · rfl
  · exact (mul_le_mul_of_nonneg_left (div_le_self hB.range_pos.le
      (one_le_pow₀ hB.one_le_ratio)) zero_le_two).trans hx.le

end Outer

/-! ### The slopes -/

section Slopes

variable (hS : ContDiff ℝ ∞ S) (hid : ∀ w, (∀ i, η ≤ bary w i) → S w = w)
  (hnear : ∀ w ∈ solid, ‖S w - w‖ ≤ η)
  (hder : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => (S (leg i x)).2.2) t ≠ 0)
  (hη : η ≤ 1 / 400) (hε : ε < 1 / 2)
  (hfar : ∀ v, ‖v - leg (l[k.1].order.symm j) 1‖ ≤ 3 * η → 2 * B.range < |(B.frame v).1|)

include hS hid hη

omit hS hη in
/-- On the straight stretch the height changes as along the staged line. -/
theorem deriv_windowLeg_ray_height {t : ℝ} (ht : 12 / 17 < t) (hc : legShare t < 1 - 4 * η) :
    deriv (fun x => (windowLeg hr k B S ε j x).2.2) t = (windowScale n ε).2 *
      (deriv (legHeight B.forms B.ratio B.range (B.frame (leg (l[k.1].order.symm j) 1)))
          (squeezedShare B.factor t) * deriv (squeezedShare B.factor) t) := by
  set v := B.frame (leg (l[k.1].order.symm j) 1)
  have e : (fun x => (windowLeg hr k B S ε j x).2.2) =ᶠ[𝓝 t] fun x => (windowCentre n ε B).2 +
      (windowScale n ε).2 * legHeight B.forms B.ratio B.range v (squeezedShare B.factor x) := by
    filter_upwards [Ioi_mem_nhds ht,
      (hasDerivAt_legShare t).continuousAt.eventually (gt_mem_nhds hc)] with x hx hx'
    exact windowLeg_ray_height hB hid hx.out.le hx'.le
  have hd : DifferentiableAt ℝ (legHeight B.forms B.ratio B.range v)
      (squeezedShare B.factor t) :=
    (ScreenShear.hasDerivAt_staged_line v (squeezedShare B.factor t)).differentiableAt.snd.snd
  rw [e.deriv_eq, deriv_const_add, deriv_const_mul_field]
  congr 1
  exact deriv_comp t hd (differentiableAt_squeezedShare B.factor t)

include hnear hder hε hfar

/-- **Beyond the turns the height runs from that of the middle towards the face**: against the
vertical coordinate of the model. -/
theorem outward_mul_deriv_windowLeg_height_neg {t : ℝ} (ht : t ∈ Ioc (12 / 17 : ℝ) 1)
    (hafter : legShare t < 1 - 4 * η → 0 < (B.frame (leg (l[k.1].order.symm j) 1)).2.2 *
      deriv (legHeight B.forms B.ratio B.range (B.frame (leg (l[k.1].order.symm j) 1)))
        (squeezedShare B.factor t)) :
    outward (isUpper (l[k.1].order.symm j)) *
      deriv (fun x => (windowLeg hr k B S ε j x).2.2) t < 0 := by
  set i := l[k.1].order.symm j
  set o := outward (isUpper i)
  have hc : 0 < MoveBall.rate / (4 * (l.length : ℝ)) :=
    div_pos (by norm_num [MoveBall.rate]) (mul_pos four_pos (Nat.cast_pos.2 k.pos))
  have hs := (windowScale_pos (n := n) hε).2
  rcases lt_or_ge (legShare t) (1 - 4 * η) with h | h
  · have hd := hafter h
    rw [line_snd_snd hB] at hd
    rw [deriv_windowLeg_ray_height hB hid ht.1 h]
    have hp := deriv_squeezedShare_pos hB.factor_mem (t := t)
      (by simp only [legShare]; linarith [ht.1])
    set d := deriv (legHeight B.forms B.ratio B.range (B.frame (leg i 1)))
      (squeezedShare B.factor t)
    set q := deriv (squeezedShare B.factor) t
    have hod : o * d < 0 := by nlinarith
    have hpos := mul_pos hs hp
    calc o * ((windowScale n ε).2 * (d * q)) = o * d * ((windowScale n ε).2 * q) := by ring
      _ < 0 := mul_neg_of_neg_of_pos hod hpos
  · have hI : t ∈ Icc (12 / 17 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [EventuallyEq.deriv_eq (windowLeg_height_outer hB hnear hη hfar hS hI h)]
    have hp := deriv_squeezeTo_straighten_leg_pos l[k.1].order j hS hid hnear hder hη
      hB.factor_mem ht
    rw [deriv_const_add, deriv_const_mul_field, deriv_const_mul_field]
    have := mul_pos (mul_pos hs hc) hp
    linarith

variable {A c C : ℝ} {τ : ℕ → ℝ}
  (hpass : ScreenShear.IsPass B.forms B.ratio B.range (B.frame (leg (l[k.1].order.symm j) 1))
    A c C τ)
  (hside : ∀ i, ScreenShear.Turns B.forms (B.frame (leg (l[k.1].order.symm j) 1)) i →
    (state B.forms (B.frame (leg (l[k.1].order.symm j) 1)) i).2.1 ≠ 0)
  (hflat : ∀ i, ScreenShear.Turns B.forms (B.frame (leg (l[k.1].order.symm j) 1)) i →
    |τ i * (B.frame (leg (l[k.1].order.symm j) 1)).2.2| + 8 * B.range < B.corner * B.height)
  {b ν : ℝ} (hin : IsInner B b) (hb : b ≤ B.corner * B.height) (hν : ν ≠ 0)
  (hlast : ∀ v, (state B.forms (B.frame (slot l[k.1].order v)) 4).2.2 = ν * v.2.2)

include hpass hside hflat hin hb hν hlast

/-- **A moved leg is seen from the front as an immersed curve.** -/
theorem deriv_windowLeg_snd_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (windowLeg hr k B S ε j) t).2 ≠ 0 := by
  have hW := (contDiff_windowLeg (hr := hr) (k := k) (B := B) (ε := ε) (j := j) hS).differentiable
    (by simp)
  have hd2 : HasDerivAt (fun x => (windowLeg hr k B S ε j x).2)
      (deriv (windowLeg hr k B S ε j) t).2 t :=
    (hasFDerivAt_snd.comp_hasDerivAt t (hW t).hasDerivAt :)
  have eH : deriv (fun x => (windowLeg hr k B S ε j x).2.2) t =
      (deriv (windowLeg hr k B S ε j) t).2.2 :=
    HasDerivAt.deriv (hasFDerivAt_snd.comp_hasDerivAt t hd2 :)
  intro h0
  have hH0 : deriv (fun x => (windowLeg hr k B S ε j x).2.2) t = 0 := by rw [eH, h0]; rfl
  rcases le_or_gt t (15 / 17) with h | h
  · rw [deriv_windowLeg_inner_height hB hid hη hin hb hlast hS ⟨ht.1, h⟩] at hH0
    exact mul_ne_zero (windowScale_pos hε).2.ne' (mul_ne_zero hB.factor_mem.1.ne'
      (mul_ne_zero hν (mul_ne_zero (by cases isUpper j <;> simp [outward]) (by norm_num)))) hH0
  have ht' : t ∈ Ioc (12 / 17 : ℝ) 1 := ⟨lt_trans (by norm_num) h, ht.2⟩
  set v := B.frame (leg (l[k.1].order.symm j) 1)
  set s := squeezedShare B.factor t
  by_cases hafter : legShare t < 1 - 4 * η →
      0 < v.2.2 * deriv (legHeight B.forms B.ratio B.range v) s
  · exact (outward_mul_deriv_windowLeg_height_neg hB hS hid hnear hder hη hε hfar ht' hafter).ne
      (by rw [hH0, mul_zero])
  obtain ⟨hc, hle⟩ := Classical.not_imp.1 hafter
  have hd : deriv (legHeight B.forms B.ratio B.range v) s = 0 := by
    rw [deriv_windowLeg_ray_height hB hid ht'.1 hc] at hH0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hH0).resolve_left (windowScale_pos hε).2.ne')
      ).resolve_right (deriv_squeezedShare_pos hB.factor_mem
        (by simp only [legShare]; linarith [ht'.1])).ne'
  have hs : 0 ≤ s := by
    refine le_trans ?_ ((strictMonoOn_squeezedShare hB.factor_mem).monotoneOn self_mem_Ici
      ht'.1.le ht'.1.le)
    rw [squeezedShare_middle]
    exact mul_nonneg hB.factor_mem.1.le (by norm_num)
  obtain ⟨i, hi, hsi⟩ : ∃ i, ScreenShear.Turns B.forms v i ∧ s = τ i := by
    have hne : ∀ {x : ℝ}, 0 < x * deriv (legHeight B.forms B.ratio B.range v) s → False :=
      fun h => by simp [hd] at h
    rcases lt_trichotomy s (τ 3) with a | a | a
    · exact (hne (hpass.deriv_before s hs a)).elim
    · exact ⟨3, by_contra fun hn =>
        hne (a ▸ hpass.deriv_ne 3 (by norm_num) rfl hn : 0 < (state B.forms v 3).2.2 * _), a⟩
    rcases lt_trichotomy s (τ 1) with b | b | b
    · exact (hne (hpass.deriv_between s a b)).elim
    · exact ⟨1, by_contra fun hn =>
        hne (b ▸ hpass.deriv_ne 1 (by norm_num) rfl hn : 0 < (state B.forms v 1).2.2 * _), b⟩
    · exact (hne (hpass.deriv_after s b)).elim
  -- at the turn the leg moves across, linearly in the share
  have hpre : ∀ᶠ x in 𝓝 t, 12 / 17 ≤ x ∧ legShare x ≤ 1 - 4 * η ∧
      |squeezedShare B.factor x * v.2.2| + 8 * B.range ≤ B.corner * B.height := by
    have hlt : |s * v.2.2| + 8 * B.range < B.corner * B.height := by rw [hsi]; exact hflat i hi
    filter_upwards [Ioi_mem_nhds ht'.1,
      (hasDerivAt_legShare t).continuousAt.eventually (gt_mem_nhds hc),
      ((differentiableAt_squeezedShare B.factor t).continuousAt.mul continuousAt_const).abs.add
        continuousAt_const |>.eventually (gt_mem_nhds hlt)] with x h₁ h₂ h₃
    exact ⟨h₁.out.le, h₂.le, h₃.le⟩
  have hst : HasDerivAt (fun y => (staged B.forms B.ratio B.range 1 (y • v)).2.1)
      (state B.forms v i).2.1 s := by
    have hP := zero_lt_one.trans hpass.one_lt_ratio
    have hmem := hpass.time_mem i hi.2.1 hi.1
    have hd₁ : HasDerivAt (fun y => (staged B.forms B.ratio B.range 1 (y • v)).2.1) _ s :=
      hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
        (ScreenShear.hasDerivAt_staged_line (g := B.forms) (P := B.ratio) (ξ := B.range) v s))
    refine hd₁.congr_deriv (((uniqueDiffOn_Icc (hmem.1.trans_lt hmem.2)) s
      (by rw [hsi]; exact Ico_subset_Icc_self hmem)).eq_deriv _ hd₁.hasDerivWithinAt
      (((hasDerivAt_id s).mul_const (state B.forms v i).2.1).hasDerivWithinAt.congr
        (fun y hy => ?_) ?_) |>.trans (one_mul _))
    · exact (hpass.inZone_window i hi.2.1 hi.1 y hy).across hP hpass.scale_pos hi.2.1 hi.1
    · exact (hpass.inZone_window i hi.2.1 hi.1 s (by rw [hsi]; exact Ico_subset_Icc_self hmem)
        ).across hP hpass.scale_pos hi.2.1 hi.1
  have hY : HasDerivAt (fun x => (windowLeg hr k B S ε j x).2.1)
      ((windowScale n ε).1 * ((state B.forms v i).2.1 * deriv (squeezedShare B.factor) t)) t := by
    refine (((hst.comp t (differentiableAt_squeezedShare B.factor t).hasDerivAt).const_mul
      (windowScale n ε).1).const_add (windowCentre n ε B).1).congr_of_eventuallyEq ?_
    filter_upwards [hpre] with x hx
    rw [windowLeg_ray hB hid hx.1 hx.2.1 hx.2.2]
    rfl
  have eY : _ = (deriv (windowLeg hr k B S ε j) t).2.1 :=
    hY.unique (hasFDerivAt_fst.comp_hasDerivAt t hd2 :)
  rw [h0] at eY
  exact mul_ne_zero (windowScale_pos hε).1.ne' (mul_ne_zero (hside i hi)
    (deriv_squeezedShare_pos hB.factor_mem
      (by simp only [legShare]; linarith [ht'.1])).ne') eY

end Slopes

omit hB

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end

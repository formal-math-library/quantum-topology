/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookWindows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.FlipFraming
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LegTurn
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowLegs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Lens
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.CollarAngle
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PassagePieces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedAngle

/-!
# The framings of the legs of a moved spider

On the screen the framing of a leg of the moved spider of a window has a place across, a complex
number modulo the velocity.  In the middle it is seen by the linear state after all shears, where
it is never turned away from the viewer.  On the straight stretch it is that carried along a
staged line.  Next to the face only the straightening moves, and the velocity passes to the
vertical.  If the leg meets the rules of the table, then with a large ratio and small ranges the
place across either never has a negative real part where it is real, or it passes once through
the back, between a point of the straight stretch and the cut, keeping its side.

## Main definitions

* `Cell.windowMap`: the move in the frame of a window, from the model, before the bend.
* `Cell.windowFraming`, `Cell.windowTurn`: the framing of a moved leg and its place across.
* `Cell.IsTurn`: the alternative of no turn to the back or one passage.

## Main results

* `Cell.exists_turnBounds`: every leg of a window with the rules of the table makes such a turn.
-/

open Set Filter Function RibbonGraphB
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (staged stage state gain kept moved stateCoord alignment carriedCoord
  stageZone)
open DefectTQFT.FRS (depthCoord im_depthCoord re_depthCoord uprightTurn screenMap
  depthCoord_smul_add)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.MoveBall

/-- The derivative of the squeeze. -/
theorem fderiv_squeezeTo (l : ℝ) (w v : ℝ × ℝ × ℝ) :
    fderiv ℝ (squeezeTo l 1) w v = rateTo l 1 (radiusSq w) • v +
      (deriv (rateTo l 1) (radiusSq w) *
        (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2))) • w := by
  have hg : ContDiff ℝ ∞ (rateTo l 1) := by
    unfold rateTo
    exact contDiff_const.sub (contDiff_const.mul (contDiff_const.mul (contDiff_const.sub
      (contDiff_squeezeRate.comp (contDiff_const.mul contDiff_id)))))
  have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have h₁ : HasDerivAt (fun t : ℝ => squeezeTo l 1 (w + t • v))
      (fderiv ℝ (squeezeTo l 1) w v) 0 :=
    ((((contDiff_squeezeTo l).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) w).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
  have hq : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => (a + t * b) ^ 2) (2 * (a * b)) 0 := fun a b => by
    refine (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a |>.fun_pow 2).congr_deriv ?_
    simp
    ring
  have hs : HasDerivAt (fun t : ℝ => radiusSq (w + t • v))
      (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2)) 0 := by
    refine (((hq w.1 v.1).add (hq w.2.1 v.2.1)).add (hq w.2.2 v.2.2)).congr_deriv ?_
    ring
  refine h₁.unique ((((hg.differentiable (by simp) (radiusSq w)).hasDerivAt.comp_of_eq 0 hs
    (by simp)).smul hline).congr_deriv ?_)
  simp

/-- Where the squeeze scales, so does its derivative. -/
theorem fderiv_squeezeTo_of_inner {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) {w : ℝ × ℝ × ℝ}
    (h : radiusSq w ≤ squeezeInnerSq) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (squeezeTo l 1) w v = l • v := by
  have hd : 0 < outerRadiusSq - innerRadiusSq := by norm_num [outerRadiusSq, innerRadiusSq]
  rw [squeezeInnerSq] at h
  have e : rateTo l 1 (radiusSq w) = l := by
    rw [rateTo, squeezeRate, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
    norm_num
  have h0 : deriv (rateTo l 1) (radiusSq w) = 0 := IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun y => e.le.trans (rateTo_mem hl ⟨zero_le_one, le_rfl⟩ y).1)
  rw [fderiv_squeezeTo, e, h0, zero_mul, zero_smul, add_zero]

/-- Outside the squeeze its derivative is the identity. -/
theorem fderiv_squeezeTo_of_outer {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) {w : ℝ × ℝ × ℝ}
    (h : squeezeOuterSq ≤ radiusSq w) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (squeezeTo l 1) w v = v := by
  have hd : 0 < outerRadiusSq - innerRadiusSq := by norm_num [outerRadiusSq, innerRadiusSq]
  rw [squeezeOuterSq] at h
  have e : rateTo l 1 (radiusSq w) = 1 := by
    rw [rateTo, squeezeRate, Real.smoothTransition.one_of_one_le
      ((one_le_div hd).2 (by linarith))]
    norm_num
  have h0 : deriv (rateTo l 1) (radiusSq w) = 0 := IsLocalMax.deriv_eq_zero
    (Eventually.of_forall fun y => (rateTo_mem hl ⟨zero_le_one, le_rfl⟩ y).2.trans e.ge)
  rw [fderiv_squeezeTo, e, h0, zero_mul, zero_smul, add_zero, one_smul]

/-- The squeeze is differentiable. -/
theorem differentiable_squeezeTo (l : ℝ) : Differentiable ℝ (squeezeTo l 1) :=
  ((contDiff_squeezeTo l).comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).differentiable
    (by simp)

end DefectTQFT.MoveBall

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary vertex firstVertex lastVertex leg height legFraming couponView)
open MoveBall (squeezeTo rateTo radiusSq squeezeOuterSq baryRate solid)
open Coordinates (screen straightScale)

/-! ### The reordering -/

section Slot

variable (σ : Equiv.Perm (Fin 4))

/-- The reordering is linear. -/
theorem fderiv_slot_eq (w v : ℝ × ℝ × ℝ) : fderiv ℝ (slot σ) w v = slot σ v := by
  rw [fderiv_slot]
  have h0 : slot σ 0 = 0 := DualModel.bary_injective (funext fun a => by
    simp only [bary_slot]
    generalize σ a = b
    fin_cases a <;> fin_cases b <;> simp [bary])
  have h := slot_add_smul σ 0 v 1
  simpa [h0] using h.symm

/-- The rates of the reordered coordinates. -/
theorem baryRate_slot (v : ℝ × ℝ × ℝ) (i : Fin 4) :
    baryRate i (slot σ v) = baryRate (σ i) v := by
  simp only [baryRate, bary_slot]

/-- A chord of a face is in it. -/
theorem baryRate_faceChord (j : Fin 4) : baryRate j (faceChord j) = 0 := by
  fin_cases j <;> simp [faceChord, baryRate, bary, vertex, firstVertex, lastVertex] <;> norm_num

/-- Next to the middle of a face the framing of a leg is half the chord. -/
theorem legFraming_of_le (j : Fin 4) {t : ℝ} (ht : 15 / 17 ≤ t) :
    legFraming j t = (2 : ℝ)⁻¹ • faceChord j := by
  rw [legFraming, DualModel.blend_eq_one (by rw [DualModel.abs_height (by linarith)]; linarith)]
  simp [faceChord]

/-- Outside the middle a leg runs straight. -/
theorem deriv_leg_of_lt (j : Fin 4) {t : ℝ} (ht : 12 / 17 < t) :
    deriv (leg j) t = (17 / 20 : ℝ) • leg j 1 := by
  have hev : leg j =ᶠ[𝓝 t] fun u => legShare u • leg j 1 :=
    (eventually_gt_nhds ht).mono fun u hu => leg_eq_legShare_smul j hu.le
  rw [hev.deriv_eq]
  exact ((hasDerivAt_legShare t).smul_const _).deriv

end Slot

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- The depth of the corners of a window. -/
abbrev windowDepthForm (k : Fin l.length) : ℝ × ℝ × ℝ :=
  depthForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex)

/-- The place across of the corners of a window. -/
abbrev windowAcrossForm (k : Fin l.length) : ℝ × ℝ × ℝ :=
  acrossForm (position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex)

/-- **The move of a spider in the frame of its window**, from the model and before the bend. -/
def windowMap (σ : Equiv.Perm (Fin 4)) (B : Coordinates.SpiderMove)
    (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  staged B.forms B.ratio B.range 1 (B.frame (squeezeTo B.factor 1 (S (slot σ w))))

/-- **The framing of a leg of the moved spider of a window on the screen.** -/
def windowFraming (k : Fin l.length) (B : Coordinates.SpiderMove) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (ε : ℝ) (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (fun w => screen n ε (B.apply 1
      (spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k w)))
    (leg j t) (legFraming j t)

/-- The place across of that framing. -/
def windowTurn (k : Fin l.length) (B : Coordinates.SpiderMove) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (ε : ℝ) (j : Fin 4) (t : ℝ) : ℂ :=
  depthCoord (deriv (windowLeg hr k B S ε j) t) (windowFraming hr k B S ε j t)

/-- The place across before the bend. -/
def stagedTurn (σ : Equiv.Perm (Fin 4)) (B : Coordinates.SpiderMove)
    (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) (t : ℝ) : ℂ :=
  depthCoord (fderiv ℝ (windowMap σ B S) (leg j t) (deriv (leg j) t))
    (fderiv ℝ (windowMap σ B S) (leg j t) (legFraming j t))

/-- **A turn allowed along a leg cut at `c`**: it ends on one side, and on the way either the real
part is positive wherever the imaginary part vanishes, or it is negative there from some point
before the cut up to the cut, which are on the same side, and positive before. -/
def IsTurn (z : ℝ → ℂ) (c : ℝ) : Prop :=
  (∀ t ∈ Icc c 1, (z t).im ≠ 0) ∧
    ((∀ t ∈ Icc (0 : ℝ) 1, (z t).im = 0 → 0 < (z t).re) ∨
      ∃ a ∈ Ioo 0 c, (∀ t ∈ Icc c 1, 0 < (z a).im * (z t).im) ∧
        (∀ t ∈ Icc a c, (z t).im = 0 → (z t).re < 0) ∧
        ∀ t ∈ Ico 0 a, (z t).im = 0 → 0 < (z t).re)

/-- A turn is read by the signs alone. -/
theorem IsTurn.of_sign {z z' : ℝ → ℂ} {c : ℝ} (h : IsTurn z c) (hc : c ∈ Icc (0 : ℝ) 1)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, SignType.sign (z' t).im = SignType.sign (z t).im ∧
      ((z t).im = 0 → SignType.sign (z' t).re = SignType.sign (z t).re)) : IsTurn z' c := by
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, (z' t).im = 0 ↔ (z t).im = 0 := fun t ht => by
    rw [← sign_eq_zero_iff, (hz t ht).1, sign_eq_zero_iff]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, (z' t).im = 0 →
      (0 < (z t).re → 0 < (z' t).re) ∧ ((z t).re < 0 → (z' t).re < 0) := fun t ht h0 => by
    have e := (hz t ht).2 ((hzero t ht).1 h0)
    exact ⟨fun h => sign_eq_one_iff.1 (e.trans (sign_pos h)),
      fun h => sign_eq_neg_one_iff.1 (e.trans (sign_neg h))⟩
  obtain ⟨hend, h⟩ := h
  have hmem : ∀ t ∈ Icc c 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨hc.1.trans ht.1, ht.2⟩
  refine ⟨fun t ht h0 => hend t ht ((hzero t (hmem t ht)).1 h0),
    h.imp (fun h t ht h0 => (hpos t ht h0).1 (h t ht ((hzero t ht).1 h0))) ?_⟩
  rintro ⟨a, ha, hside, hback, hfront⟩
  have ham : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.le.trans hc.2⟩
  refine ⟨a, ha, fun t ht => ?_, fun t ht h0 => ?_, fun t ht h0 => ?_⟩
  · rw [← sign_eq_one_iff, sign_mul, (hz a ham).1, (hz t (hmem t ht)).1, ← sign_mul,
      sign_eq_one_iff]
    exact hside t ht
  · have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le.trans ht.1, ht.2.trans hc.2⟩
    exact (hpos t htm h0).2 (hback t ht ((hzero t htm).1 h0))
  · have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ham.2⟩
    exact (hpos t htm h0).1 (hfront t ht ((hzero t htm).1 h0))

variable {hr} {k : Fin l.length} {μ : Fin 4 → ℝ} {B : Coordinates.SpiderMove}
  {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ε η : ℝ} {j : Fin 4}

/-- The derivative of the move in the frame. -/
theorem fderiv_windowMap (hS : ContDiff ℝ ∞ S) (σ : Equiv.Perm (Fin 4)) (w v : ℝ × ℝ × ℝ) :
    fderiv ℝ (windowMap σ B S) w v =
      fderiv ℝ (staged B.forms B.ratio B.range 1) (B.frame (squeezeTo B.factor 1 (S (slot σ w))))
        (B.frame (fderiv ℝ (squeezeTo B.factor 1) (S (slot σ w))
          (fderiv ℝ S (slot σ w) (slot σ v)))) := by
  have h₁ := ((contDiff_slot σ).differentiable (by simp) w).hasFDerivAt
  have h₂ := ((hS.differentiable (by simp)) (slot σ w)).hasFDerivAt
  have h₃ := (MoveBall.differentiable_squeezeTo B.factor (S (slot σ w))).hasFDerivAt
  have h₄ := (ScreenShear.differentiable_stagedUpTo (g := B.forms) (P := B.ratio) (ξ := B.range)
    1 4 (B.frame (squeezeTo B.factor 1 (S (slot σ w))))).hasFDerivAt
  have h₂₁ := h₂.comp w h₁
  have h₃₁ := h₃.comp w h₂₁
  have h := h₄.comp w (B.frame.hasFDerivAt.comp w h₃₁)
  refine (congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => A v) h.fderiv).trans ?_
  simp only [ContinuousLinearMap.comp_apply, fderiv_slot_eq]
  rfl

section Screen

variable (hB : IsWindowMove hr k μ B)

include hB

/-- The frame of the move is that of the window. -/
theorem frame_eq (u : ℝ × ℝ × ℝ) : B.frame u = windowFrame hr k u := by
  rw [← hB.frame_apply u, hB.origin_eq, screenFrame_window]

/-- **The slope runs backwards in the height of the window alone.** -/
theorem frame_slope : B.frame ((slope (hr.ratios k)).1, (slope (hr.ratios k)).2, 1) =
    (0, 0, -(MoveBall.rate / (4 * l.length))) := by
  have h := place_add_smul_slope (isCut_quadCorner hr k) 0 1
  simp only [zero_add, one_smul] at h
  rw [← hB.frame_apply _, hB.origin_eq, h]
  simp only [Coordinates.screenFrame, toSpace, windowTime, Prod.snd_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- **The bend and the screen keep the rules.** -/
theorem sign_windowTurn (hS : ContDiff ℝ ∞ S) (hε : ε < 1 / 2) (t : ℝ) :
    SignType.sign (windowTurn hr k B S ε j t).im =
        SignType.sign (stagedTurn l[k.1].order B S j t).im ∧
      ((stagedTurn l[k.1].order B S j t).im = 0 →
        SignType.sign (windowTurn hr k B S ε j t).re =
          SignType.sign (stagedTurn l[k.1].order B S j t).re) := by
  set Φ := windowMap l[k.1].order B S
  set ψ := fun x : ℝ × ℝ × ℝ => Real.bendProfile B.corner (x.2.2 / B.height) with hψ
  set F := fun x : ℝ × ℝ × ℝ => screen n ε B.origin +
    (straightScale n * (x.1 + ψ x * B.shift.1),
      4 / 3 * straightScale n * (x.2.1 + ψ x * B.shift.2), x.2.2 / (1 - 2 * ε)) with hF
  have hmap : (fun w => screen n ε (B.apply 1
      (spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k w))) = F ∘ Φ := by
    funext w
    rw [B.screen_apply, screenFrame_spider hB]
    simp [Coordinates.SpiderMove.inFrame, Coordinates.SpiderMove.bend,
      Coordinates.SpiderMove.shiftVec, B.frame.symm_apply_apply, hF, hψ, Φ, windowMap]
  have hΦ : Differentiable ℝ Φ := fun w => by
    have h₁ := ((contDiff_slot l[k.1].order).differentiable (by simp)) w
    have h₂ := (hS.differentiable (by simp) (slot l[k.1].order w)).comp w h₁
    have h₃ := (MoveBall.differentiable_squeezeTo B.factor _).comp w h₂
    exact (ScreenShear.differentiable_stagedUpTo (g := B.forms) (P := B.ratio) (ξ := B.range)
      1 4 _).comp w (B.frame.differentiable _ |>.comp w h₃)
  have hψd : Differentiable ℝ ψ :=
    ((Real.bendProfile.contDiff _).comp
      ((contDiff_snd.comp contDiff_snd).div_const _)).differentiable
      (by simp)
  have hFd : Differentiable ℝ F := by
    have := hψd
    simp only [hF]
    fun_prop
  set x := Φ (leg j t)
  set β := deriv (Real.bendProfile B.corner) (x.2.2 / B.height) / B.height
  have hder : ∀ h, fderiv ℝ F x h =
      (straightScale n * (screenMap (0, B.shift.1 * β)
          (4 / 3 * straightScale n, 4 / 3 * straightScale n * (B.shift.2 * β))
          (0, 1 / (1 - 2 * ε)) h).1,
        (screenMap (0, B.shift.1 * β)
          (4 / 3 * straightScale n, 4 / 3 * straightScale n * (B.shift.2 * β))
          (0, 1 / (1 - 2 * ε)) h).2) := fun h => by
    have hline : HasDerivAt (fun s : ℝ => x + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
    have h₀ := ((hFd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))
    have hz : HasDerivAt (fun s : ℝ => (x + s • h).2.2) h.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.2.2).const_add x.2.2
    have hp : HasDerivAt (fun s : ℝ => ψ (x + s • h)) (β * h.2.2) 0 := by
      refine ((((Real.bendProfile.contDiff B.corner).differentiable (by simp)
        (x.2.2 / B.height)).hasDerivAt.comp_of_eq 0 (hz.div_const B.height) (by simp))).congr_deriv
          ?_
      simp only [β]
      ring
    have hx : HasDerivAt (fun s : ℝ => (x + s • h).1) h.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.1).const_add x.1
    have hy : HasDerivAt (fun s : ℝ => (x + s • h).2.1) h.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.2.1).const_add x.2.1
    refine h₀.unique (((((hx.add (hp.mul_const B.shift.1)).const_mul (straightScale n)).prodMk
      (((hy.add (hp.mul_const B.shift.2)).const_mul (4 / 3 * straightScale n)).prodMk
        (hz.div_const (1 - 2 * ε)))).const_add (screen n ε B.origin)).congr_deriv ?_)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [screenMap] <;> ring
  have hT : deriv (windowLeg hr k B S ε j) t =
      fderiv ℝ F x (fderiv ℝ Φ (leg j t) (deriv (leg j) t)) := by
    have e : windowLeg hr k B S ε j = (F ∘ Φ) ∘ leg j := by
      rw [← hmap]
      rfl
    rw [e, fderiv_comp_deriv t (hFd.comp hΦ _) ((DualModel.contDiff_leg j).differentiable
      (by simp) t), fderiv_comp _ (hFd _) (hΦ _)]
    rfl
  have hν : windowFraming hr k B S ε j t =
      fderiv ℝ F x (fderiv ℝ Φ (leg j t) (legFraming j t)) := by
    rw [windowFraming, hmap, fderiv_comp _ (hFd _) (hΦ _)]
    rfl
  have h₁ := Coordinates.straightScale_pos n
  have h₂ : 0 < 1 - 2 * ε := by linarith
  rw [windowTurn, hT, hν, hder, hder]
  refine DefectTQFT.FRS.sign_depthCoord_screenMap h₁ _ ?_ _ _
  simp
  positivity

end Screen

/-! ### The three stretches -/

section Stretches

/-- Inside, away from the faces, the straightening has derivative the identity. -/
theorem fderiv_straighten_inside (hid : ∀ w, (∀ i, η ≤ bary w i) → S w = w) {w : ℝ × ℝ × ℝ}
    (hw : ∀ i, η < bary w i) : fderiv ℝ S w = ContinuousLinearMap.id ℝ _ := by
  have h : S =ᶠ[𝓝 w] id := by
    filter_upwards [eventually_all.2 fun i =>
      ((DualModel.contDiff_bary_apply i).continuous.continuousAt (x := w)).eventually
        (lt_mem_nhds (hw i))] with z hz
    exact hid z fun i => (hz i).le
  rw [h.fderiv_eq, fderiv_id]

/-- Within the collar the straightened ray runs along the slope. -/
theorem fderiv_straighten_collar {e : ℝ × ℝ} {δ : ℝ} (h : IsStraightening e δ S) (i : Fin 4)
    {c : ℝ} (hc : c ∈ Icc (1 - δ) 1) :
    fderiv ℝ S (c • leg i 1) (leg i 1) =
      -(MoveBall.rise e i • (e.1, e.2, (1 : ℝ))) := by
  have hd := ((h.contDiff.differentiable (by simp)) (c • leg i 1)).hasFDerivAt.comp_hasDerivAt c
    ((hasDerivAt_id c).smul_const (leg i 1))
  have he : ∀ x ∈ Icc (1 - δ) 1, (S ∘ fun y => id y • leg i 1) x =
      TetraSystem.inward i 0 0 0 + ((1 - x) * MoveBall.rise e i) • (e.1, e.2, (1 : ℝ)) := by
    intro x hx
    rw [comp_apply, id, ← h.ray i 0 0 (1 - x) (by simp [h.pos.le]) (by simp [h.pos.le])
      (by linarith [hx.2]) (by linarith [hx.1]), TetraSystem.inward_zero_zero, sub_sub_cancel]
  have hr' := ((((hasDerivAt_id c).const_sub 1).mul_const (MoveBall.rise e i)).smul_const
    (e.1, e.2, (1 : ℝ))).const_add (TetraSystem.inward i 0 0 0)
  have := (uniqueDiffOn_Icc (by linarith [h.pos] : 1 - δ < 1) c hc).eq_deriv _
    hd.hasDerivWithinAt (hr'.hasDerivWithinAt.congr he (he c hc))
  simpa using this

variable (hB : IsWindowMove hr k μ B) (hS : ContDiff ℝ ∞ S)
  (hid : ∀ w, (∀ i, η ≤ bary w i) → S w = w)

include hB hS hid

/-- **In the middle the rule of the model holds**, seen by the rows of the table at the end. -/
theorem stagedTurn_inner_re_pos {kk : Fin 9} {back : Bool} {ν : ℕ → ℝ}
    (hν : ∀ t ≤ 4, 0 < ν t)
    (hrows : ∀ v, ∀ t < 4, kept t (state B.forms (windowFrame hr k (slot l[k.1].order v)) t) =
        ν t * dot3 (realRow kk back t) v ∧
      moved t (state B.forms (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
        ν (t + 1) * dot3 (realRow kk back (t + 1)) v ∧
      moved (t + 1) (state B.forms (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
        ν t * dot3 (realRow kk back t) v)
    (hn : 0 < dot3 (windowDepthForm hr k) (1, -1, 0)) (hη : η < 1 / 400) {b : ℝ}
    (hin : IsInner B b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (15 / 17))
    (him : (stagedTurn l[k.1].order B S j t).im = 0) :
    0 < (stagedTurn l[k.1].order B S j t).re := by
  set σ := l[k.1].order
  set lam := B.factor
  set p := slot σ (leg j t)
  have hb : ∀ i, η < bary p i := fun i => by
    rw [bary_slot]
    exact hη.trans_le (le_bary_leg j ht _)
  have hP : 0 < B.ratio := zero_lt_one.trans_le hB.one_le_ratio
  obtain ⟨hx, hg, -⟩ := hin p (slot_mem_solid σ fun i =>
    le_trans (by norm_num) (le_bary_leg j ht i))
  set A := fun h => state B.forms (windowFrame hr k (slot σ h)) 4
  have hD : ∀ h, fderiv ℝ (windowMap σ B S) (leg j t) h = lam • A h := fun h => by
    rw [fderiv_windowMap hS, fderiv_straighten_inside hid hb, hid p fun i => (hb i).le,
      MoveBall.squeezeTo_of_inner _ _ (radiusSq_slot_leg_le σ j ht),
      MoveBall.fderiv_squeezeTo_of_inner hB.factor_mem (radiusSq_slot_leg_le σ j ht),
      map_smul, map_smul, map_smul, show (1 : ℝ) - 1 * (1 - lam) = lam by ring,
      ScreenShear.staged, ContinuousLinearMap.id_apply]
    show lam • fderiv ℝ (ScreenShear.stagedUpTo _ _ _ 1 4) _ _ = _
    rw [ScreenShear.fderiv_stagedUpTo_of_small hP hB.range_pos hx hg, frame_eq hB]
  set X := windowDepthForm hr k
  set k₀ := dot3 X (1, -1, 0) / 2
  set s : ℝ := ((flipSign kk back : ℤ) : ℝ)
  have hA : ∀ h, A h = (k₀ * (screenMap (dot3 X (1, 1, 0) / 2 / k₀, X.2.2 / k₀) (ν 3, 0)
      (0, ν 4 * s) (couponView h)).1, (screenMap (dot3 X (1, 1, 0) / 2 / k₀, X.2.2 / k₀) (ν 3, 0)
      (0, ν 4 * s) (couponView h)).2) := fun h => by
    obtain ⟨-, h₁, h₂⟩ := hrows h 3 (by norm_num)
    have h0 : (A h).1 = dot3 X h := by
      simp only [A, σ, ScreenShear.state_fst, windowFrame_slot]
      rfl
    have r₃ : planRow kk back 3 = (1, 1, 0) := rfl
    have r₄ : planRow kk back 4 = (0, 0, flipSign kk back) := rfl
    simp only [moved, show (3 : ℕ) + 1 = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
      show (3 : ℕ) % 2 = 1 from rfl, beq_self_eq_true, show ((0 : ℕ) == 1) = false from rfl,
      cond_true, cond_false, realRow, r₃, r₄] at h₁ h₂
    have hk₀ : k₀ ≠ 0 := (div_pos hn two_pos).ne'
    refine Prod.ext (h0.trans ?_) (Prod.ext (h₂.trans ?_) (h₁.trans ?_))
    · simp only [screenMap, couponView]
      field_simp
      simp [k₀, dot3]
      ring
    · simp [screenMap, couponView, dot3]
    · simp [screenMap, couponView, dot3, s]
      ring
  have hs : s ≠ 0 := by
    simp only [s, Int.cast_ne_zero]
    cases back <;> fin_cases kk <;> decide
  have hdet : (ν 3, (0 : ℝ)).1 * ((0 : ℝ), ν 4 * s).2 - (ν 3, (0 : ℝ)).2 * ((0 : ℝ), ν 4 * s).1
      ≠ 0 := by
    simpa using mul_ne_zero (hν 3 (by norm_num)).ne' (mul_ne_zero (hν 4 le_rfl).ne' hs)
  have hl := hB.factor_mem.1
  obtain ⟨eim, ere⟩ := depthCoord_smul_add (A (deriv (leg j) t)) (A (legFraming j t)) lam lam 0
  rw [zero_smul, add_zero] at eim ere
  rw [stagedTurn, hD, hD] at him ⊢
  rw [eim] at him
  rw [ere]
  refine mul_pos (by positivity) ?_
  have him' := (mul_eq_zero.1 him).resolve_left (mul_pos hl hl).ne'
  rw [hA, hA] at him' ⊢
  set α := (dot3 X (1, 1, 0) / 2 / k₀, X.2.2 / k₀)
  set T₀ := couponView (deriv (leg j) t)
  set N₀ := couponView (legFraming j t)
  have e₀ : ∀ u v : ℝ × ℝ × ℝ, (depthCoord (k₀ * u.1, u.2) (k₀ * v.1, v.2)).im =
      (depthCoord u v).im ∧ (depthCoord (k₀ * u.1, u.2) (k₀ * v.1, v.2)).re =
        k₀ * (depthCoord u v).re := fun u v => by
    constructor <;> simp only [im_depthCoord, re_depthCoord]
    ring
  rw [(e₀ _ _).1, DefectTQFT.FRS.im_depthCoord_screenMap] at him'
  rw [(e₀ _ _).2]
  have him₀ := (mul_eq_zero.1 him').resolve_left hdet
  have hT₀ : 0 < T₀.2.1 ^ 2 + T₀.2.2 ^ 2 := by
    have : T₀.2.2 ≠ 0 := by
      simp only [T₀, couponView, DualModel.deriv_leg_snd_snd]
      cases DualModel.isUpper j <;> simp [outward]
    positivity
  exact mul_pos (div_pos hn two_pos)
    ((DefectTQFT.FRS.re_depthCoord_screenMap_pos_iff α hdet hT₀ him₀).2
      (DualModel.re_depthCoord_couponView_pos j ⟨ht.1, ht.2.trans (by norm_num)⟩ him₀))

/-- **On the straight stretch the place across is that carried along the staged line**, up to
positive factors. -/
theorem stagedTurn_straight (hη₀ : 0 < η) (hη : η < 1 / 400) {t : ℝ} (ht : 15 / 17 ≤ t)
    (hc : legShare t < 1 - 4 * η) :
    ∃ p > 0, ∃ q > 0,
      (stagedTurn l[k.1].order B S j t).im = p * (carriedCoord B.forms B.ratio B.range
        (windowFrame hr k (slot l[k.1].order (leg j 1)))
        (windowFrame hr k (slot l[k.1].order ((2 : ℝ)⁻¹ • faceChord j)))
        (squeezedShare B.factor t)).im ∧
      (stagedTurn l[k.1].order B S j t).re = q * (carriedCoord B.forms B.ratio B.range
        (windowFrame hr k (slot l[k.1].order (leg j 1)))
        (windowFrame hr k (slot l[k.1].order ((2 : ℝ)⁻¹ • faceChord j)))
        (squeezedShare B.factor t)).re := by
  set σ := l[k.1].order
  set u := leg (σ.symm j) 1
  set f₀ := slot σ ((2 : ℝ)⁻¹ • faceChord j)
  set c := legShare t with hcdef
  have hc0 : 0 < c := by simp only [hcdef, legShare]; linarith
  have hp : slot σ (leg j t) = c • u := slot_leg σ j (by linarith)
  have hb : ∀ i, η < bary (c • u) i := fun i => by
    rw [MoveBall.bary_smul_leg_one]
    split_ifs <;> linarith
  have hsq : squeezeTo B.factor 1 (c • u) = squeezedShare B.factor t • u := by
    rw [← hp]
    exact squeezeTo_slot_leg σ j B.factor (by linarith)
  set ρ := rateTo B.factor 1 (radiusSq (c • u))
  have hρ : 0 < ρ :=
    hB.factor_mem.1.trans_le (MoveBall.rateTo_mem hB.factor_mem ⟨zero_le_one, le_rfl⟩ _).1
  set p' := deriv (squeezedShare B.factor) t
  have hp' : 0 < p' := deriv_squeezedShare_pos hB.factor_mem hc0
  have hu : fderiv ℝ (squeezeTo B.factor 1) (c • u) u = (20 / 17 * p') • u := by
    have hd := MoveBall.differentiable_squeezeTo B.factor (c • u)
    have h₁ := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_legShare t).smul_const u)
    have h₂ := ((differentiableAt_squeezedShare B.factor t).hasDerivAt.smul_const u)
    have hev : (fun x => squeezeTo B.factor 1 (legShare x • u)) =ᶠ[𝓝 t]
        fun x => squeezedShare B.factor x • u :=
      (eventually_gt_nhds (show 12 / 17 < t by linarith)).mono fun x hx => by
        show squeezeTo B.factor 1 (legShare x • u) = _
        rw [← slot_leg σ j hx.le]
        exact squeezeTo_slot_leg σ j B.factor hx.le
    have e := h₁.unique (h₂.congr_of_eventuallyEq hev)
    rw [map_smul] at e
    rw [mul_smul, ← e, smul_smul]
    norm_num
  obtain ⟨d, hd⟩ : ∃ d : ℝ, fderiv ℝ (squeezeTo B.factor 1) (c • u) f₀ = ρ • f₀ + d • u :=
    ⟨_, by rw [MoveBall.fderiv_squeezeTo, smul_smul]⟩
  set D := fderiv ℝ (staged B.forms B.ratio B.range 1) (squeezedShare B.factor t • B.frame u)
  have hmap : ∀ h, fderiv ℝ (windowMap σ B S) (leg j t) h =
      D (B.frame (fderiv ℝ (squeezeTo B.factor 1) (c • u) (slot σ h))) := fun h => by
    rw [fderiv_windowMap hS, hp, fderiv_straighten_inside hid hb, hid _ fun i => (hb i).le, hsq,
      map_smul, ContinuousLinearMap.id_apply]
  have hT : fderiv ℝ (windowMap σ B S) (leg j t) (deriv (leg j) t) =
      p' • D (B.frame u) := by
    rw [hmap, deriv_leg_of_lt j (by linarith), slot_smul, slot_leg_one, map_smul, hu, map_smul,
      map_smul, map_smul, map_smul, smul_smul]
    norm_num
    rw [show 17 / 20 * (20 / 17 * p') = p' by ring]
  have hN : fderiv ℝ (windowMap σ B S) (leg j t) (legFraming j t) =
      ρ • D (B.frame f₀) + d • D (B.frame u) := by
    rw [hmap, legFraming_of_le j ht, hd, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  obtain ⟨eim, ere⟩ := depthCoord_smul_add (D (B.frame u)) (D (B.frame f₀)) p' ρ d
  have e : carriedCoord B.forms B.ratio B.range (windowFrame hr k (slot σ (leg j 1)))
      (windowFrame hr k f₀) (squeezedShare B.factor t) =
        depthCoord (D (B.frame u)) (D (B.frame f₀)) := by
    rw [slot_leg_one, carriedCoord, ← frame_eq hB, ← frame_eq hB]
  refine ⟨p' * ρ, by positivity, p' ^ 2 * ρ, by positivity, ?_, ?_⟩ <;>
    rw [e, stagedTurn, hT, hN]
  exacts [eim, ere]

omit hid in
/-- **Next to the face only the straightening moves.** -/
theorem stagedTurn_collar (hnear : ∀ w ∈ solid, ‖S w - w‖ ≤ η) (hη : η ≤ 1 / 400)
    (hfar : 2 * B.range + ‖(B.frame : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)‖ * (3 * η) ≤
      |(B.frame (leg (l[k.1].order.symm j) 1)).1|)
    {t : ℝ} (ht : t ∈ Icc (15 / 17 : ℝ) 1) (hc : 1 - 4 * η ≤ legShare t) {a : ℝ}
    (hface : ∀ v, baryRate (l[k.1].order.symm j) v = 0 →
      fderiv ℝ S (legShare t • leg (l[k.1].order.symm j) 1) v = v)
    (hlong : fderiv ℝ S (legShare t • leg (l[k.1].order.symm j) 1)
        (leg (l[k.1].order.symm j) 1) = (1 - a) • leg (l[k.1].order.symm j) 1 -
      (a * MoveBall.rise (slope (hr.ratios k)) (l[k.1].order.symm j)) •
        ((slope (hr.ratios k)).1, (slope (hr.ratios k)).2, (1 : ℝ))) :
    stagedTurn l[k.1].order B S j t = depthCoord
      ((17 / 20 : ℝ) • uprightTurn (windowFrame hr k (slot l[k.1].order (leg j 1)))
        (MoveBall.rise (slope (hr.ratios k)) (l[k.1].order.symm j) *
          (MoveBall.rate / (4 * l.length))) a)
      (windowFrame hr k (slot l[k.1].order ((2 : ℝ)⁻¹ • faceChord j))) := by
  set σ := l[k.1].order
  set i := σ.symm j
  set u := leg i 1
  have ht' : t ∈ Icc (12 / 17 : ℝ) 1 := ⟨le_trans (by norm_num) ht.1, ht.2⟩
  obtain ⟨hnu, hout⟩ := straighten_leg_near_end σ j hnear hη ht' hc
  set q := S (slot σ (leg j t))
  have hP : 0 < B.ratio := zero_lt_one.trans_le hB.one_le_ratio
  have hreach : ∀ m, 0 ≤ m → m < 4 → 2 * (stage B.forms B.ratio B.range m).reach ≤
      |(1 : ℝ) * (B.frame q).1| := fun m _ _ => by
    have h₁ : (stage B.forms B.ratio B.range m).reach ≤ B.range :=
      div_le_self hB.range_pos.le (one_le_pow₀ hB.one_le_ratio)
    have h₂ : |(B.frame q).1 - (B.frame u).1| ≤
        ‖(B.frame : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)‖ * (3 * η) := by
      rw [← Real.norm_eq_abs, ← Prod.fst_sub, ← map_sub]
      exact (norm_fst_le _).trans (((B.frame : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).le_opNorm
        (q - u)).trans (mul_le_mul_of_nonneg_left hnu (norm_nonneg _)))
    rw [one_mul]
    have := abs_sub_abs_le_abs_sub (B.frame u).1 (B.frame q).1
    rw [abs_sub_comm] at this
    linarith
  have hstg : ∀ h, fderiv ℝ (staged B.forms B.ratio B.range 1) (B.frame q) h = h := fun h => by
    have := ScreenShear.fderiv_staged_of_faded (g := B.forms) (v := B.frame q) (f := h) (s := 1)
      hP hB.range_pos (show 0 < 4 by norm_num) (fun m hm => absurd hm m.not_lt_zero)
      (fun m hm => absurd hm m.not_lt_zero) hreach
    rw [one_smul] at this
    exact this
  have hmap : ∀ h, fderiv ℝ (windowMap σ B S) (leg j t) h =
      B.frame (fderiv ℝ S (legShare t • u) (slot σ h)) := fun h => by
    rw [fderiv_windowMap hS, MoveBall.squeezeTo_eq_self _ _ hout.le,
      MoveBall.fderiv_squeezeTo_of_outer hB.factor_mem hout.le, hstg,
      slot_leg σ j ht'.1]
  have hchord : baryRate i (slot σ ((2 : ℝ)⁻¹ • faceChord j)) = 0 := by
    have := baryRate_faceChord j
    rw [baryRate_slot, Equiv.apply_symm_apply, baryRate, MoveBall.bary_smul]
    simp only [baryRate] at this
    rw [sub_eq_zero.1 this]
    ring
  rw [stagedTurn, hmap, hmap, legFraming_of_le j ht.1,
    hface _ hchord, deriv_leg_of_lt j (by linarith [ht.1]), slot_smul, slot_leg_one, map_smul,
    hlong, ← frame_eq hB, ← frame_eq hB, map_smul, map_sub, map_smul, map_smul, frame_slope hB]
  congr 2
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [uprightTurn, u, i, σ] <;> ring

end Stretches

/-! ### The turn of every leg -/

section Bounds

variable (hr k) {kk : Fin 9} {back : Bool} {g : ℕ → ℝ × ℝ} {ν : ℕ → ℝ}

variable (hν : ∀ t ≤ 4, 0 < ν t)
  (hrows : ∀ v, ∀ t < 4, kept t (state g (windowFrame hr k (slot l[k.1].order v)) t) =
      ν t * dot3 (realRow kk back t) v ∧
    moved t (state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
      ν (t + 1) * dot3 (realRow kk back (t + 1)) v ∧
    moved (t + 1) (state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
      ν t * dot3 (realRow kk back t) v)

include hν hrows

/-- The sides of the states of a leg and its chord are those of the table. -/
theorem stateCoord_table (hheight : heightForm l[k.1].order = realRow kk back 0) (j : Fin 4) :
    let v := windowFrame hr k (slot l[k.1].order (leg j 1))
    let f := windowFrame hr k (slot l[k.1].order ((2 : ℝ)⁻¹ • faceChord j))
    (∃ C > 0, (stateCoord g v f 0).im =
        C * startCross (windowAcrossForm hr k) kk back j) ∧
      (∀ t < 4, ∃ C > 0, (stateCoord g v f (t + 1)).im = C * rowCross kk back (t + 1) j) ∧
      (∀ t < 4, kept t (state g v t) ≠ 0 ∧
        alignment g v f t = rowAlign (windowDepthForm hr k) kk back j t / 2) ∧
      (∀ t < 4, t ≠ 0 → moved t (state g v t) ≠ 0) := by
  intro v f
  set c := MoveBall.rate / (4 * (l.length : ℝ))
  have hc : 0 < c :=
    div_pos (by norm_num [MoveBall.rate]) (mul_pos (by norm_num) (Nat.cast_pos.2 k.pos))
  have hcv : ∀ t, dot3 (realRow kk back t) ((2 : ℝ)⁻¹ • faceChord j) =
      chordValue kk back t j / 2 := fun t => by
    rw [← dot3_realRow_chord]
    simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hne : ∀ t ≤ 4, (planValue kk back t j : ℝ) ≠ 0 := fun t ht =>
    Int.cast_ne_zero.2 (planValue_ne_zero kk back ⟨t, by omega⟩ j)
  refine ⟨⟨c / 6, by positivity, ?_⟩, fun t ht => ⟨ν t * ν (t + 1) / 6,
    div_pos (mul_pos (hν t ht.le) (hν _ (by omega))) (by norm_num), ?_⟩,
    fun t ht => ?_, fun t ht ht₀ => ?_⟩
  · simp only [stateCoord, ScreenShear.state, v, f, windowFrame_slot, ScreenShear.read,
      im_depthCoord, startCross, hheight]
    have e : ∀ w, dot3 (c • realRow kk back 0) w = c * dot3 (realRow kk back 0) w := fun w => by
      simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, e, hcv, dot3_realRow_leg, MoveBall.leg_one_eq]
    simp only [dot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
    ring
  · obtain ⟨-, h₁, h₂⟩ := hrows (leg j 1) t ht
    obtain ⟨-, f₁, f₂⟩ := hrows ((2 : ℝ)⁻¹ • faceChord j) t ht
    rw [dot3_realRow_leg] at h₁ h₂
    rw [hcv] at f₁ f₂
    rw [stateCoord, im_depthCoord]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      simp only [moved, h, h', cond_false, cond_true,
        show ((0 : ℕ) == 1) = false from rfl, show ((1 : ℕ) == 1) = true from rfl] at h₁ h₂ f₁ f₂
      simp only [v, f, h₁, h₂, f₁, f₂, rowCross, h', beq_self_eq_true, cond_true,
        Nat.add_sub_cancel]
      push_cast
      ring
    · have h' : (t + 1) % 2 = 0 := by omega
      simp only [moved, h, h', cond_false, cond_true,
        show ((0 : ℕ) == 1) = false from rfl, show ((1 : ℕ) == 1) = true from rfl] at h₁ h₂ f₁ f₂
      simp only [v, f, h₁, h₂, f₁, f₂, rowCross, h', show ((0 : ℕ) == 1) = false from rfl,
        cond_false, Nat.add_sub_cancel]
      push_cast
      ring
  · have h₀ := (hrows (leg j 1) t ht).1
    have f₀ := (hrows ((2 : ℝ)⁻¹ • faceChord j) t ht).1
    rw [dot3_realRow_leg] at h₀
    rw [hcv] at f₀
    have hx : ∀ w, (windowFrame hr k (slot l[k.1].order w)).1 =
        dot3 (windowDepthForm hr k) w := fun w => by
      rw [windowFrame_slot]
      rfl
    have hp := hne t ht.le
    have hνt := (hν t ht.le).ne'
    refine ⟨by rw [h₀]; exact mul_ne_zero hνt (div_ne_zero hp (by norm_num)), ?_⟩
    rw [alignment, h₀, f₀, hx, hx, rowAlign, MoveBall.leg_one_eq]
    simp only [dot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
    field_simp
  · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [(hrows (leg j 1) t (by omega)).2.2, dot3_realRow_leg]
    exact mul_ne_zero (hν t (by omega)).ne' (div_ne_zero (hne t (by omega)) (by norm_num))

/-- **Every leg of a window turns as the table allows**, with a large ratio, small ranges, a small
squeeze and straightenings near the identity. -/
theorem exists_turnBounds (hheight : heightForm l[k.1].order = realRow kk back 0)
    (hrules : ∀ j, HasFramingRules (windowDepthForm hr k) (windowAcrossForm hr k) kk back j) :
    ∃ η₀ > 0, ∃ ξ₀ > 0, ∀ᶠ P in atTop, ∀ B : Coordinates.SpiderMove, IsWindowMove hr k μ B →
      B.forms = g → B.ratio = P → B.range < ξ₀ → ∀ b, IsInner B b → ∀ S δ η,
        IsStraightening (slope (hr.ratios k)) δ S → 0 < η → η < η₀ →
        (∀ w ∈ solid, ‖S w - w‖ ≤ η) → (∀ w, (∀ i, η ≤ bary w i) → S w = w) →
        (∀ i, ∀ c ∈ Icc (4 / 5 : ℝ) 1, ∃ a ∈ Icc (-η) 1,
          (∀ v, baryRate i v = 0 → fderiv ℝ S (c • leg i 1) v = v) ∧
          fderiv ℝ S (c • leg i 1) (leg i 1) = (1 - a) • leg i 1 -
            (a * MoveBall.rise (slope (hr.ratios k)) i) •
              ((slope (hr.ratios k)).1, (slope (hr.ratios k)).2, (1 : ℝ))) →
        ∀ ε < 1 / 2, ∀ j, IsTurn (windowTurn hr k B S ε j) (legCut δ) ∧
          (HasFrontStart (windowDepthForm hr k) (windowAcrossForm hr k) kk back j →
            IsInFront (windowLeg hr k B S ε j) (windowFraming hr k B S ε j)) := by
  set σ := l[k.1].order
  set M := windowFrame hr k
  set c := MoveBall.rate / (4 * (l.length : ℝ))
  have hc : 0 < c :=
    div_pos (by norm_num [MoveBall.rate]) (mul_pos (by norm_num) (Nat.cast_pos.2 k.pos))
  set X := windowDepthForm hr k
  set Y := windowAcrossForm hr k
  set v := fun j => M (slot σ (leg j 1))
  set f := fun j => M (slot σ ((2 : ℝ)⁻¹ • faceChord j))
  set H := fun j => MoveBall.rise (slope (hr.ratios k)) (σ.symm j) * c
  have hv : ∀ j, v j = (dot3 X (-vertex j) / 3, dot3 Y (-vertex j) / 3,
      c * planValue kk back 0 j / 3) := fun j => by
    simp only [v, M, σ, windowFrame_slot, hheight, ScreenShear.read, MoveBall.leg_one_eq,
      ← dot3_realRow]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [dot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul,
        X, Y, windowDepthForm, windowAcrossForm, c] <;> ring
  have hf : ∀ j, f j = (dot3 X (faceChord j) / 2, dot3 Y (faceChord j) / 2,
      c * chordValue kk back 0 j / 2) := fun j => by
    simp only [f, M, σ, windowFrame_slot, hheight, ScreenShear.read, ← dot3_realRow_chord]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, X, Y, windowDepthForm,
        windowAcrossForm, c] <;> ring
  have hv₁ : ∀ j, (v j).1 ≠ 0 := fun j => by
    rw [hv]
    exact div_ne_zero (hrules j).depth_ne three_ne_zero
  have hv₂ : ∀ j, (v j).2.1 ≠ 0 := fun j => by
    rw [hv]
    exact div_ne_zero (hrules j).across_ne three_ne_zero
  have hf₂ : ∀ j, (f j).2.1 ≠ 0 := fun j => by
    rw [hf]
    exact div_ne_zero (hrules j).chord_ne two_ne_zero
  have hH : ∀ j, 0 < H j * (v j).2.2 := fun j => by
    have e : (v j).2.2 = -c * (leg (σ.symm j) 1).2.2 := by
      rw [← slot_leg_one]
      simp only [v, M, σ, windowFrame_slot, ScreenShear.read, slot_snd_snd]
      simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, c]
      ring
    rw [e]
    simp only [H, rise_slope, DualModel.leg_snd_snd, height]
    have := ((hr.ratios k).pos (σ.symm j))
    have : 0 < 1 / (2 * (hr.ratios k).coeff (σ.symm j)) := by positivity
    cases DualModel.isUpper (σ.symm j) <;> simp only [outward, Bool.cond_true, Bool.cond_false,
      Bool.false_eq_true, if_false, if_true] <;> nlinarith [mul_pos this (mul_pos hc hc)]
  have hplan : ∀ j, (0 : ℝ) < H j * planValue kk back 0 j := fun j => by
    have h := hH j
    rw [hv] at h
    exact pos_of_mul_pos_left (b := c / 3) (by linarith) (by positivity)
  have hmv : ∀ j, ∀ i < 4, moved i (state g (v j) i) ≠ 0 := fun j i hi => by
    rcases eq_or_ne i 0 with rfl | h0
    · exact hv₂ j
    · exact (stateCoord_table hr k hν hrows hheight j).2.2.2 i hi h0
  have h₄ : ∀ j, (stateCoord g (v j) (f j) 4).im ≠ 0 := fun j => by
    obtain ⟨C, hC, e⟩ := (stateCoord_table hr k hν hrows hheight j).2.1 3 (by norm_num)
    rw [show (4 : ℕ) = 3 + 1 from rfl, e]
    exact mul_ne_zero hC.ne' (Int.cast_ne_zero.2 (rowCross_last_ne_zero kk back j))
  have hlater : ∀ j, ∀ i < 4, i ≠ 0 →
      0 < (stateCoord g (v j) (f j) i).im * (stateCoord g (v j) (f j) (i + 1)).im ∨
        kept i (state g (v j) i) ≠ 0 ∧ 0 < alignment g (v j) (f j) i := fun j i hi h0 => by
    obtain ⟨-, ht, ha, -⟩ := stateCoord_table hr k hν hrows hheight j
    obtain ⟨C', hC', e'⟩ := ht i hi
    obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
    obtain ⟨C, hC, e⟩ := ht s (by omega)
    refine ((hrules j).later (s + 1) (by omega) hi).imp (fun h => ?_) (fun h => ?_)
    · rw [e, e']
      have : (0 : ℝ) < (rowCross kk back (s + 1) j : ℝ) * rowCross kk back (s + 1 + 1) j :=
        mod_cast h
      have := mul_pos (mul_pos hC hC') this
      linarith
    · exact ⟨(ha _ hi).1, by rw [(ha _ hi).2]; exact half_pos h⟩
  set Front := fun j => HasFrontStart X Y kk back j
  have hturn : ∀ j, ∃ ν₀ > 0, Front j → ∀ a ∈ Icc (-ν₀) 1,
      (depthCoord (uprightTurn (v j) (H j) a) (f j)).im = 0 →
        0 < (depthCoord (uprightTurn (v j) (H j) a) (f j)).re := fun j => by
    by_cases h : Front j
    · obtain ⟨ν₀, hν₀, h'⟩ := DefectTQFT.FRS.exists_uprightTurn_front (v := v j) (f := f j)
        (hH j) (hv₂ j) (hf₂ j) (by
          rw [hv, hf]
          refine h.2.imp (fun h => ?_) (Or.imp (fun h => ⟨half_pos h.1, ?_⟩) fun h => ?_)
          · have := mul_pos (mul_pos hc (hplan j)) h
            simp only [startCross] at this ⊢
            refine pos_of_mul_pos_left (b := 12 * (planValue kk back 0 j : ℝ) ^ 2) ?_
              (by positivity)
            linarith
          · have := half_pos h.2
            simp only [rowAlign] at this ⊢
            refine this.trans_eq ?_
            have : (planValue kk back 0 j : ℝ) ≠ 0 :=
              Int.cast_ne_zero.2 (planValue_ne_zero kk back 0 j)
            field_simp
          · have := half_pos h
            simp only [faceAlign] at this ⊢
            refine this.trans_eq ?_
            have := (hrules j).across_ne
            field_simp)
      exact ⟨ν₀, hν₀, fun _ => h'⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose ν₀ hν₀ hturn using hturn
  set K := ‖(M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)‖
  set m := fun j => |(M (leg (σ.symm j) 1)).1|
  have hm : ∀ j, 0 < m j := fun j => by
    have := abs_pos.2 (hv₁ j)
    simpa only [v, slot_leg_one] using this
  obtain ⟨η₀, hη₀, hη₀'⟩ : ∃ η₀ > 0, η₀ ≤ 1 / 500 ∧
      ∀ j, η₀ ≤ ν₀ j ∧ η₀ * (6 * (K + 1)) ≤ m j := by
    refine ⟨min (1 / 500) (Finset.univ.inf' Finset.univ_nonempty
      fun j => min (ν₀ j) (m j / (6 * (K + 1)))), lt_min (by norm_num)
        ((Finset.lt_inf'_iff _).2 fun j _ => lt_min (hν₀ j) (div_pos (hm j) (by positivity))),
      min_le_left _ _, fun j => ?_⟩
    have h := le_min_iff.1 ((min_le_right (1 / 500 : ℝ) _).trans
      (Finset.inf'_le (fun j => min (ν₀ j) (m j / (6 * (K + 1)))) (Finset.mem_univ j)))
    exact ⟨h.1, (le_div_iff₀ (by positivity)).1 h.2⟩
  obtain ⟨ξ₀, hξ₀, hξ₀'⟩ : ∃ ξ₀ > 0, ∀ j, ξ₀ * 4 ≤ m j :=
    ⟨Finset.univ.inf' Finset.univ_nonempty fun j => m j / 4,
      (Finset.lt_inf'_iff _).2 fun j _ => div_pos (hm j) four_pos, fun j =>
        (le_div_iff₀ four_pos).1 (Finset.inf'_le (fun j => m j / 4) (Finset.mem_univ j))⟩
  refine ⟨η₀, hη₀, ξ₀, hξ₀, ?_⟩
  have hfront : ∀ᶠ P in atTop, ∀ j, Front j → ∀ ξ : ℝ, 0 < ξ → ∀ s,
      (carriedCoord g P ξ (v j) (f j) s).im = 0 →
        0 < (carriedCoord g P ξ (v j) (f j) s).re := eventually_all.2 fun j => by
    by_cases h : Front j
    · refine (ScreenShear.eventually_carriedCoord_front (v j) (f j) (hv₁ j) (hmv j) (h₄ j)
        fun i hi => ?_).mono fun P hP _ => hP
      rcases eq_or_ne i 0 with rfl | h0
      · obtain ⟨⟨C, hC, e⟩, ht, ha, -⟩ := stateCoord_table hr k hν hrows hheight j
        obtain ⟨C', hC', e'⟩ := ht 0 hi
        refine h.1.imp (fun h' => ?_)
          fun h' => ⟨(ha 0 hi).1, by rw [(ha 0 hi).2]; exact half_pos h'⟩
        rw [e, e']
        have := mul_pos (mul_pos hC hC') h'
        linarith
      · exact hlater j i hi h0
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have hback : ∀ᶠ P in atTop, ∀ j, rowAlign X kk back j 0 < 0 → ∀ ξ : ℝ, 0 < ξ →
      (∀ a, |a * (v j).1| = P * (stage g P ξ 1).reach →
        carriedCoord g P ξ (v j) (f j) a = stateCoord g (v j) (f j) 1) ∧
      ∀ s, (carriedCoord g P ξ (v j) (f j) s).im = 0 →
        (s * (v j).1 ∈ stageZone g P ξ 0 → (carriedCoord g P ξ (v j) (f j) s).re < 0) ∧
        (s * (v j).1 ∉ stageZone g P ξ 0 → 0 < (carriedCoord g P ξ (v j) (f j) s).re) :=
    eventually_all.2 fun j => by
      by_cases h : rowAlign X kk back j 0 < 0
      · obtain ⟨-, -, ha, -⟩ := stateCoord_table hr k hν hrows hheight j
        refine (ScreenShear.eventually_carriedCoord_passage (v j) (f j) (hv₁ j) (hmv j) (h₄ j)
          (show 0 < 4 by norm_num) (ha 0 (by norm_num)).1
          (by rw [(ha 0 (by norm_num)).2]; linarith) fun i hi h0 => hlater j i hi h0).mono
            fun P hP _ ξ hξ => ⟨(hP ξ hξ).1, (hP ξ hξ).2.2.2⟩
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hfront, hback, eventually_gt_atTop 1] with P hfront hback hP₁
  rintro B hB rfl rfl hξ b hin S δ η hS hη₀p hη hnear hid hstraight ε hε j
  obtain ⟨hcut₀, hcut₁⟩ := legCut_mem hS.pos
  have hη' : η < 1 / 400 := by linarith [hη₀'.1]
  suffices h : IsTurn (stagedTurn σ B S j) (legCut δ) ∧ (Front j → ∀ t ∈ Icc (0 : ℝ) 1,
      (stagedTurn σ B S j t).im = 0 → 0 < (stagedTurn σ B S j t).re) by
    refine ⟨h.1.of_sign ⟨by linarith, hcut₁.le⟩ fun t _ => sign_windowTurn hB hS.contDiff hε t,
      fun hF t ht him => ?_⟩
    obtain ⟨e₁, e₂⟩ := sign_windowTurn hB hS.contDiff hε (j := j) t
    change (windowTurn hr k B S ε j t).im = 0 at him
    have him' : (stagedTurn σ B S j t).im = 0 := by
      rw [← sign_eq_zero_iff, ← e₁, sign_eq_zero_iff]
      exact him
    exact sign_eq_one_iff.1 ((e₂ him').trans (sign_pos (h.2 hF t ht him')))
  have hinner : ∀ t ∈ Icc (0 : ℝ) (15 / 17), (stagedTurn σ B S j t).im = 0 →
      0 < (stagedTurn σ B S j t).re := fun t ht => stagedTurn_inner_re_pos hB hS.contDiff hid hν
    hrows (hrules j).normal_pos hη' hin ht
  have hfar : 2 * B.range + ‖(B.frame : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)‖ * (3 * η) ≤
      |(B.frame (leg (σ.symm j) 1)).1| := by
    have hBM : (B.frame : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = (M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :=
      ContinuousLinearMap.ext fun u => frame_eq hB u
    rw [hBM, frame_eq hB]
    have h₁ := (hη₀'.2 j).2
    have h₂ := hξ₀' j
    have h₃ := mul_le_mul_of_nonneg_left hη.le (show 0 ≤ 6 * (K + 1) by positivity)
    show 2 * B.range + K * (3 * η) ≤ m j
    nlinarith
  have hcollar : ∀ t ∈ Icc (15 / 17 : ℝ) 1, 1 - 4 * η ≤ legShare t → ∃ a ∈ Icc (-η) 1,
      (legShare t ∈ Icc (1 - δ) 1 → a = 1) ∧
      (stagedTurn σ B S j t).im = 17 / 20 * (depthCoord (uprightTurn (v j) (H j) a) (f j)).im ∧
      (stagedTurn σ B S j t).re =
        (17 / 20) ^ 2 * (depthCoord (uprightTurn (v j) (H j) a) (f j)).re := by
    intro t ht hsh
    have hmem : legShare t ∈ Icc (4 / 5 : ℝ) 1 :=
      ⟨by linarith, (legShare_mem ⟨by linarith [ht.1], ht.2⟩).2⟩
    obtain ⟨a, ha, hface, hlong⟩ := hstraight (σ.symm j) _ hmem
    refine ⟨a, ha, fun hδ => ?_, ?_⟩
    · have e := fderiv_straighten_collar hS (σ.symm j) hδ
      rw [hlong] at e
      have := congrArg (fun w => (B.frame w).1) e
      simp only [map_sub, map_smul, map_neg, frame_slope hB, Prod.fst_sub, Prod.fst_neg,
        Prod.smul_fst, smul_eq_mul, mul_zero, sub_zero, neg_zero] at this
      have hne : (B.frame (leg (σ.symm j) 1)).1 ≠ 0 := by
        rw [frame_eq hB]
        exact abs_pos.1 (hm j)
      linarith [(mul_eq_zero.1 this).resolve_right hne]
    have e := stagedTurn_collar hB hS.contDiff hnear hη'.le hfar ht hsh hface hlong
    obtain ⟨eim, ere⟩ := depthCoord_smul_add (uprightTurn (v j) (H j) a) (f j) (17 / 20) 1 0
    rw [zero_smul, add_zero, one_smul] at eim ere
    rw [e]
    exact ⟨eim.trans (by rw [mul_one]), ere.trans (by rw [mul_one])⟩
  have hshare : ∀ t ∈ Icc (legCut δ) 1, legShare t ∈ Icc (1 - δ) 1 := fun t ht => by
    refine ⟨?_, (legShare_mem ⟨by linarith [ht.1], ht.2⟩).2⟩
    have := ht.1
    simp only [legShare, legCut] at this ⊢
    linarith [min_le_left δ (17 / 200), hS.pos]
  have hside : ∀ t ∈ Icc (legCut δ) 1, ∃ p > 0,
      (stagedTurn σ B S j t).im = p * (H j * (f j).2.1) := by
    intro t ht
    rcases lt_or_ge (legShare t) (1 - 4 * η) with hlt | hge
    · exfalso
      have hb : ∀ i, η < bary (legShare t • leg (σ.symm j) 1) i := fun i => by
        rw [MoveBall.bary_smul_leg_one]
        split_ifs <;> linarith [(legShare_mem ⟨by linarith [ht.1], ht.2⟩).1]
      have e := fderiv_straighten_collar hS (σ.symm j) (hshare t ht)
      rw [fderiv_straighten_inside hid hb, ContinuousLinearMap.id_apply] at e
      have := congrArg (fun w => (B.frame w).1) e
      simp only [map_smul, map_neg, frame_slope hB, Prod.fst_neg, Prod.smul_fst, smul_eq_mul,
        mul_zero, neg_zero] at this
      rw [frame_eq hB] at this
      exact abs_pos.1 (hm j) this
    obtain ⟨a, -, ha, eim, -⟩ := hcollar t ⟨by linarith [ht.1], ht.2⟩ hge
    rw [ha (hshare t ht)] at eim
    refine ⟨17 / 20, by norm_num, ?_⟩
    rw [eim, im_depthCoord, uprightTurn]
    ring
  have hstr : ∀ t, 15 / 17 ≤ t → legShare t < 1 - 4 * η → ∃ p > 0, ∃ q > 0,
      (stagedTurn σ B S j t).im =
        p * (carriedCoord B.forms B.ratio B.range (v j) (f j) (squeezedShare B.factor t)).im ∧
      (stagedTurn σ B S j t).re =
        q * (carriedCoord B.forms B.ratio B.range (v j) (f j) (squeezedShare B.factor t)).re :=
    fun t ht hlt => stagedTurn_straight hB hS.contDiff hid hη₀p hη' ht hlt
  have hfrontRule : Front j → ∀ t ∈ Icc (0 : ℝ) 1,
      (stagedTurn σ B S j t).im = 0 → 0 < (stagedTurn σ B S j t).re := by
    intro hF t ht him
    rcases le_or_gt t (15 / 17) with h | h
    · exact hinner t ⟨ht.1, h⟩ him
    rcases lt_or_ge (legShare t) (1 - 4 * η) with hlt | hge
    · obtain ⟨p, hp, q, hq, eim, ere⟩ := hstr t h.le hlt
      rw [eim] at him
      rw [ere]
      exact mul_pos hq (hfront j hF B.range hB.range_pos _
        ((mul_eq_zero.1 him).resolve_left hp.ne'))
    · obtain ⟨a, ha, -, eim, ere⟩ := hcollar t ⟨h.le, ht.2⟩ hge
      rw [eim] at him
      rw [ere]
      exact mul_pos (by norm_num) (hturn j hF a
        ⟨by linarith [ha.1, (hη₀'.2 j).1], ha.2⟩
        ((mul_eq_zero.1 him).resolve_left (by norm_num)))
  refine ⟨⟨fun t ht => ?_, ?_⟩, hfrontRule⟩
  · obtain ⟨p, hp, e⟩ := hside t ht
    rw [e]
    exact mul_ne_zero hp.ne' (mul_ne_zero (left_ne_zero_of_mul (hH j).ne') (hf₂ j))
  rcases (hrules j).start with hF | ⟨hal, hcs, hfa⟩
  · exact Or.inl (hfrontRule hF)
  · refine Or.inr ?_
    obtain ⟨hjoint, hzone⟩ := hback j hal B.range hB.range_pos
    set R := B.ratio * (stage B.forms B.ratio B.range 1).reach
    have hP₀ : 0 < B.ratio := by linarith
    have hreach := ScreenShear.reach_pos (g := B.forms) hP₀ hB.range_pos 1
    have hR : R ≤ B.range := by
      have e : R = B.ratio * (B.range / B.ratio ^ 4) := rfl
      rw [e, mul_div_assoc', div_le_iff₀ (pow_pos hP₀ 4)]
      nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hP₁.le (show 4 ≠ 0 by norm_num))
        hB.range_pos.le]
    have hlam := hB.factor_mem
    have hvm : |(v j).1| = m j := by simp only [v, m, slot_leg_one]
    have hsm := strictMonoOn_squeezedShare hlam
    have hpos : ∀ t, 12 / 17 ≤ t → 0 ≤ squeezedShare B.factor t := fun t ht => by
      refine mul_nonneg ?_ (by simp only [legShare]; linarith)
      exact (hlam.1.trans_le (MoveBall.rateTo_mem hlam ⟨zero_le_one, le_rfl⟩ _).1).le
    have hlo : squeezedShare B.factor (15 / 17) * m j < R := by
      obtain ⟨hx, -, -⟩ := hin (slot σ (leg j (15 / 17)))
        (slot_mem_solid σ fun i => le_trans (by norm_num)
          (le_bary_leg j ⟨by norm_num, le_rfl⟩ i))
      have := hx 1 (by norm_num)
      rw [slot_leg σ j (by norm_num), map_smul, Prod.smul_fst, smul_eq_mul, frame_eq hB,
        ← mul_assoc, abs_mul, ← squeezedShare_of_le _ ⟨by norm_num, le_rfl⟩,
        abs_of_nonneg (hpos _ (by norm_num))] at this
      exact this.trans_lt (lt_mul_of_one_lt_left hreach hP₁)
    have hhi : R < squeezedShare B.factor (16 / 17) * m j := by
      rw [squeezedShare_eq_legShare _ (by norm_num [legShare])]
      have : legShare (16 / 17) = 19 / 20 := by norm_num [legShare]
      rw [this]
      linarith [hξ₀' j, hm j]
    obtain ⟨a, ha, hRa⟩ := intermediate_value_Ioo (show (15 / 17 : ℝ) ≤ 16 / 17 by norm_num)
      (f := fun t => squeezedShare B.factor t * m j)
      (fun t _ => ((differentiableAt_squeezedShare B.factor t).continuousAt.mul
        continuousAt_const).continuousWithinAt) ⟨hlo, hhi⟩
    simp only at hRa
    have hd : ∀ t, 15 / 17 ≤ t → |squeezedShare B.factor t * (v j).1| =
        squeezedShare B.factor t * m j := fun t ht => by
      rw [abs_mul, abs_of_nonneg (hpos t (by linarith)), hvm]
    have hmono : ∀ x y, 15 / 17 ≤ x → x ≤ y →
        squeezedShare B.factor x * m j ≤ squeezedShare B.factor y * m j := fun x y hx hxy =>
      mul_le_mul_of_nonneg_right (hsm.monotoneOn (by simp only [mem_Ici]; linarith)
        (by simp only [mem_Ici]; linarith) hxy) (hm j).le
    refine ⟨a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, fun t ht => ?_, fun t ht him => ?_,
      fun t ht him => ?_⟩
    · obtain ⟨p, hp, e⟩ := hside t ht
      obtain ⟨p', hp', -, -, e', -⟩ := hstr a ha.1.le (by
        simp only [legShare]
        linarith [ha.2, hη₀'.1])
      rw [e, e', hjoint _ (by rw [hd a ha.1.le, hRa])]
      obtain ⟨C, hC, e₁⟩ := (stateCoord_table hr k hν hrows hheight j).2.1 0 (by norm_num)
      rw [show (stateCoord B.forms (v j) (f j) 1).im = C * rowCross kk back 1 j from e₁, hf]
      refine pos_of_mul_pos_left (b := (planValue kk back 0 j : ℝ) ^ 2) ?_ (sq_nonneg _)
      have := mul_pos (mul_pos (mul_pos hp' hC) (mul_pos hp (hplan j))) hcs
      linarith
    · rcases lt_or_ge (legShare t) (1 - 4 * η) with hlt | hge
      · obtain ⟨p, hp, q, hq, eim, ere⟩ := hstr t (by linarith [ht.1, ha.1]) hlt
        rw [eim] at him
        rw [ere]
        refine mul_neg_of_pos_of_neg hq
          ((hzone _ ((mul_eq_zero.1 him).resolve_left hp.ne')).1 ⟨?_, Or.inl rfl⟩)
        rw [hd t (by linarith [ht.1, ha.1])]
        exact hRa.symm.le.trans (hmono a t ha.1.le ht.1)
      · obtain ⟨a', -, -, eim, ere⟩ := hcollar t
          ⟨by linarith [ht.1, ha.1], ht.2.trans hcut₁.le⟩ hge
        rw [eim] at him
        rw [ere]
        refine mul_neg_of_pos_of_neg (by norm_num)
          (DefectTQFT.FRS.re_depthCoord_uprightTurn_neg (hv₂ j) (hf₂ j)
            (left_ne_zero_of_mul (hH j).ne') ?_ ((mul_eq_zero.1 him).resolve_left (by norm_num)))
        rw [hv, hf]
        have := (hrules j).across_ne
        simp only [faceAlign] at hfa
        refine lt_of_eq_of_lt ?_ (div_neg_of_neg_of_pos hfa (two_pos (α := ℝ)))
        field_simp
    · rcases le_or_gt t (15 / 17) with h | h
      · exact hinner t ⟨ht.1, h⟩ him
      obtain ⟨p, hp, q, hq, eim, ere⟩ := hstr t h.le (by
        simp only [legShare]
        linarith [ht.2, ha.2, hη₀'.1])
      rw [eim] at him
      rw [ere]
      refine mul_pos hq ((hzone _ ((mul_eq_zero.1 him).resolve_left hp.ne')).2 fun hz => ?_)
      have hlt : squeezedShare B.factor t * m j < squeezedShare B.factor a * m j :=
        mul_lt_mul_of_pos_right (hsm (by simp only [mem_Ici]; linarith)
          (by simp only [mem_Ici]; linarith [ha.1]) ht.2) (hm j)
      have := hz.1
      rw [hd t h.le] at this
      linarith

end Bounds

/-- **A turn along the moved leg is a front or one passage.** -/
theorem IsTurn.isInFront_or_hasPassage {c : ℝ} (h : IsTurn (windowTurn hr k B S ε j) c)
    (hc : c < 1) :
    IsInFront (windowLeg hr k B S ε j) (windowFraming hr k B S ε j) ∨
      HasPassage (windowLeg hr k B S ε j) (windowFraming hr k B S ε j) := by
  refine h.2.imp (fun h => h) ?_
  rintro ⟨a, ha, hside, hback, hfront⟩
  refine ⟨a, c, ha.1, hc, hside c ⟨le_rfl, hc.le⟩, hback, fun t ht hnot him => ?_⟩
  rcases lt_or_ge t a with h' | h'
  · exact hfront t ⟨ht.1, h'⟩ him
  · exact absurd him (h.1 t ⟨(lt_of_not_ge fun hle => hnot ⟨h', hle⟩).le, ht.2⟩)

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end

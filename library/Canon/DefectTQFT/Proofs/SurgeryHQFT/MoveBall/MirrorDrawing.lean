/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Drawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Mirror
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face

/-!
# The drawing of a mirror image

When a reading draws a side of five cells from the front, the reading between the two reflections
draws the side of the mirror image with the opposite signs: the picture is upside down, its bottom
and its top are exchanged, and every ribbon is run the other way.

## Main results

* `DefectTQFT.MoveBall.depthCoord_mirror`: a reflected curve run backwards keeps the turning.
* `DefectTQFT.MoveBall.FiveCells.isDrawnBy_mirror`: the drawing of the mirror image.
-/

open Set Filter RibbonGraphB Function
open DefectTQFT.FRS (depthCoord re_depthCoord im_depthCoord)
open LatticeConjectures.Skein (IsPositiveMap)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

theorem mirror_mirror (x : ℝ × ℝ × ℝ) : mirror (mirror x) = x := by
  simp [mirror_apply]

/-- A reflected curve run the other way turns its reflected framing as the curve did. -/
theorem depthCoord_mirror (v n : ℝ × ℝ × ℝ) :
    depthCoord ((-1 : ℝ) • mirror v) (mirror n) = depthCoord v n := by
  refine Complex.ext ?_ ?_ <;>
    simp only [re_depthCoord, im_depthCoord, mirror_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;>
    ring

theorem upsideDown_mem_openCube {x : ℝ × ℝ × ℝ} : upsideDown x ∈ openCube ↔ x ∈ openCube := by
  simp only [openCube, upsideDown, mem_ofPred_eq, mem_Ioo]
  exact and_congr_right fun _ =>
    ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem fderiv_upsideDown_comp {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (upsideDown ∘ g) p v = mirror (fderiv ℝ g p v) := by
  rw [fderiv_comp _ (contDiff_upsideDown.differentiable (by simp) _) hg,
    ContinuousLinearMap.comp_apply, fderiv_upsideDown]

theorem level_not (top : Bool) : level (!top) = 1 - level top := by
  cases top <;> simp [level]

/-- A reading between the two reflections is positive. -/
theorem isPositiveMap_mirror {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : IsPositiveMap f univ) :
    IsPositiveMap (fun x => upsideDown (f (mirror x))) univ := by
  have hs : ContDiff ℝ ∞ f := contDiffOn_univ.1 hf.contDiffOn
  refine ⟨(contDiff_upsideDown.comp (hs.comp mirror.contDiff)).contDiffOn, fun x _ y _ e => ?_,
    fun p _ => ?_⟩
  · exact mirror.injective (hf.injOn trivial trivial
      (LeftInverse.injective upsideDown_upsideDown e))
  · have e : ∀ v, fderiv ℝ (fun x => upsideDown (f (mirror x))) p v =
        mirror (fderiv ℝ f (mirror p) (mirror v)) := fun v => by
      rw [fderiv_fun_comp (f := fun x => f (mirror x)) p
          (contDiff_upsideDown.differentiable (by simp) _)
          ((hs.comp mirror.contDiff).differentiable (by simp) p)]
      rw [ContinuousLinearMap.comp_apply, fderiv_upsideDown,
        fderiv_fun_comp p (hs.differentiable (by simp) _) mirror.differentiableAt, mirror.fderiv]
      rfl
    rw [e, e, e, det3_mirror_apply, det3_map, det3_mirror_apply]
    have := hf.det_pos (mirror p) trivial
    simp [det3] at this ⊢
    linarith

namespace FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ i : Bool)

theorem spaceChart_mirror (t : Fin (F.mirror.system (!σ) i).card) :
    (F.mirror.system (!σ) i).spaceChart t =
      fun w => MoveBall.mirror ((F.system σ i).spaceChart t w) :=
  F.cellChart_mirror (missed P i t)

theorem spaceSew_mirror (a b : Fin (F.mirror.system (!σ) i).card × Fin 4) (w : ℝ × ℝ × ℝ) :
    (F.mirror.system (!σ) i).spaceSew a b w = MoveBall.mirror ((F.system σ i).spaceSew a b w) := by
  by_cases h : w.2.2 ≤ 0
  · simp only [TetraSystem.spaceSew, TetraSystem.sew, if_pos h]
    exact congrFun (F.spaceChart_mirror σ i a.1) _
  · simp only [TetraSystem.spaceSew, TetraSystem.sew, if_neg h]
    exact congrFun (F.spaceChart_mirror σ i b.1) _

theorem outgoing_mirror (a : Fin (F.mirror.system (!σ) i).card × Fin 4) :
    (F.mirror.system (!σ) i).outgoing a = !(F.system σ i).outgoing a := by
  show (cellSign (!σ) i (missed P i a.1) == _) = !(cellSign σ i (missed P i a.1) == _)
  rw [cellSign_not]
  cases cellSign σ i (missed P i a.1) <;> cases DualModel.isUpper a.2 <;> rfl

theorem read_comp_mirror (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : Fin (F.mirror.system (!σ) i).card) :
    (fun x => upsideDown (f (MoveBall.mirror x))) ∘ (F.mirror.system (!σ) i).spaceChart t =
      upsideDown ∘ (f ∘ (F.system σ i).spaceChart t) := by
  funext w
  simp only [comp_apply, F.spaceChart_mirror σ i t, mirror_mirror]

theorem readSquare_mirror (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : Fin (F.mirror.system (!σ) i).card)
    (q : ℝ × ℝ) :
    (F.mirror.system (!σ) i).readSquare (fun x => upsideDown (f (MoveBall.mirror x))) t q =
      upsideDown ((F.system σ i).readSquare f t (q.1, 1 - q.2)) := by
  have hs : (F.mirror.system (!σ) i).positive t = !(F.system σ i).positive t := cellSign_not σ i _
  simp only [TetraSystem.readSquare, F.spaceChart_mirror σ i t, mirror_mirror, hs]
  cases (F.system σ i).positive t <;> simp

variable {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.MonoidalCategory C]
  {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {cut : Fin (F.system σ i).card × Fin 4 → ℝ}
  {d : (F.system σ i).DualData C} {A B : Boundary C}

variable {F σ i} in
/-- The reading between the two reflections runs the ribbon through a face the other way. -/
theorem readCurves_mirror (h : (F.system σ i).IsDrawnBy f cut d A B)
    (hreg : (F.mirror.system (!σ) i).IsInnerRegular) {a : Fin (F.system σ i).card × Fin 4}
    (ha : (F.mirror.system (!σ) i).IsArc a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (F.mirror.system (!σ) i).readStrand (fun x => upsideDown (f (MoveBall.mirror x))) cut a s =
        upsideDown ((F.system σ i).readStrand f cut ((F.system σ i).arcOf a).1 (1 - s)) ∧
      (F.mirror.system (!σ) i).readFraming (fun x => upsideDown (f (MoveBall.mirror x))) cut a s =
        MoveBall.mirror
          ((F.system σ i).readFraming f cut ((F.system σ i).arcOf a).1 (1 - s)) := by
  have hd : ∀ (c : Fin (F.system σ i).card × Fin 4), ∀ u ∈ Ico (0 : ℝ) 1,
      DifferentiableAt ℝ (f ∘ (F.system σ i).spaceChart c.1) (DualModel.leg c.2 u) := fun c u hu =>
    (TetraSystem.spaceChart_differentiable h.regular h.positive_map
      (TetraSystem.leg_mem_smoothSet c.2 hu)).1.differentiableAt (by simp)
  cases hm : (F.system σ i).mate a with
  | none =>
    rw [TetraSystem.arcOf_of_isArc _ (Or.inr hm)]
    have hm' : (F.mirror.system (!σ) i).mate a = none := hm
    have hp : (F.mirror.system (!σ) i).freeParam cut a s =
        (F.system σ i).freeParam cut a (1 - s) := by
      simp only [TetraSystem.freeParam, F.outgoing_mirror σ i a]
      cases (F.system σ i).outgoing a <;> simp
    have hu : (F.system σ i).freeParam cut a (1 - s) ∈ Ico (0 : ℝ) 1 :=
      (TetraSystem.freeParam_mem (h.cut_mem a hm) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
    simp only [TetraSystem.readStrand, TetraSystem.readFraming, hm, hm', Option.elim, hp]
    refine ⟨by simp only [F.spaceChart_mirror σ i a.1, mirror_mirror], ?_⟩
    rw [F.read_comp_mirror σ i f a.1]
    exact fderiv_upsideDown_comp (hd a _ hu) _
  | some b =>
    have hm' : (F.mirror.system (!σ) i).mate a = some b := hm
    have ho : (F.system σ i).outgoing a = false := by
      have := ha.resolve_right (by simp [hm'])
      simpa [F.outgoing_mirror σ i a] using this
    have hna : ¬ (F.system σ i).IsArc a := by simp [TetraSystem.IsArc, ho, hm]
    have hb : (F.system σ i).mate b = some a := (F.system σ i).mate_symm a b hm
    rw [TetraSystem.arcOf_val_of_not _ hna hm]
    rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
    · simp only [TetraSystem.readStrand, TetraSystem.readFraming, hb, hm', Option.elim,
        if_pos hlt.le, if_pos hlt, if_neg (show ¬ 1 - s ≤ 1 / 2 by linarith),
        if_neg (show ¬ 1 - s < 1 / 2 by linarith), if_neg (show ¬ 1 - s = 1 / 2 by linarith),
        show 2 - 2 * (1 - s) = 2 * s by ring]
      refine ⟨by simp only [F.spaceChart_mirror σ i a.1, mirror_mirror], ?_⟩
      rw [F.read_comp_mirror σ i f a.1]
      exact fderiv_upsideDown_comp (hd a (2 * s) ⟨by linarith [hs.1], by linarith⟩) _
    · obtain ⟨hx', -, hn'⟩ := TetraSystem.read_crossing
        (T := F.mirror.system (!σ) i) (cut := cut) hreg (isPositiveMap_mirror h.positive_map) hm'
      obtain ⟨hx, -, hn⟩ := TetraSystem.read_crossing (cut := cut) h.regular h.positive_map hb
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hx', hn', hx, hn, map_smul]
      have hsymm : ∀ w ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12),
          (F.system σ i).spaceSew b a (MoveBall.mirror w) = (F.system σ i).spaceSew a b w :=
        fun w hw => congrArg Subtype.val (TetraSystem.sew_symm hm hw)
      have h0 := hsymm 0 (Metric.mem_ball_self (by norm_num))
      rw [map_zero] at h0
      refine ⟨by simp only [F.spaceSew_mirror σ i a b, mirror_mirror, h0], congrArg _ ?_⟩
      have hsew : ((fun x => upsideDown (f (MoveBall.mirror x))) ∘
            (F.mirror.system (!σ) i).spaceSew a b) =ᶠ[𝓝 0]
          fun w => (upsideDown ∘ (f ∘ (F.system σ i).spaceSew b a)) (MoveBall.mirror w) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (by norm_num : (0 : ℝ) < 1 / 12)]
          with w hw
        simp only [comp_apply, F.spaceSew_mirror σ i a b w, mirror_mirror, hsymm w hw]
      have hg : DifferentiableAt ℝ (f ∘ (F.system σ i).spaceSew b a) 0 :=
        ((h.positive_map.contDiffOn.contDiffAt univ_mem).comp 0
          (h.regular.smooth_sew b a hb).self_of_nhds).differentiableAt (by simp)
      rw [hsew.fderiv_eq, fderiv_fun_comp 0 (g := upsideDown ∘ (f ∘ (F.system σ i).spaceSew b a))
        (by rw [map_zero]; exact (contDiff_upsideDown.differentiable (by simp) _).comp _ hg)
        MoveBall.mirror.differentiableAt, ContinuousLinearMap.comp_apply,
        MoveBall.mirror.fderiv, map_zero, fderiv_upsideDown_comp hg]
      simp [mirror_apply]
    · simp only [TetraSystem.readStrand, TetraSystem.readFraming, hb, hm', Option.elim,
        if_neg (not_le.2 hgt), if_neg (not_lt.2 hgt.le), if_neg hgt.ne',
        if_pos (show 1 - s ≤ 1 / 2 by linarith), if_pos (show 1 - s < 1 / 2 by linarith),
        show 2 * (1 - s) = 2 - 2 * s by ring]
      refine ⟨by simp only [F.spaceChart_mirror σ i b.1, mirror_mirror], ?_⟩
      rw [F.read_comp_mirror σ i f b.1]
      exact fderiv_upsideDown_comp (hd b (2 - 2 * s) ⟨by linarith [hs.2], by linarith⟩) _

/-- **The drawing of the mirror image**: the reading between the two reflections draws it, from
the top to the bottom of the original drawing. -/
theorem isDrawnBy_mirror (h : (F.system σ i).IsDrawnBy f cut d A B)
    (hreg : (F.mirror.system (!σ) i).IsInnerRegular)
    (d' : (F.mirror.system (!σ) i).DualData C) (hobj : ∀ a, d'.obj a = d.obj a) :
    (F.mirror.system (!σ) i).IsDrawnBy (fun x => upsideDown (f (MoveBall.mirror x)))
      cut d' B A := by
  have hread : ∀ (t : Fin (F.mirror.system (!σ) i).card) (p : ℝ × ℝ × ℝ),
      upsideDown (f (MoveBall.mirror ((F.mirror.system (!σ) i).spaceChart t p))) =
        upsideDown (f ((F.system σ i).spaceChart t p)) := fun t p => by
    rw [F.spaceChart_mirror σ i t, mirror_mirror]
  have hsquare : ∀ q : ℝ × ℝ, q ∈ unitSquare → (q.1, 1 - q.2) ∈ unitSquare := fun q hq =>
    ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hcorner : ∀ t, ((F.system σ i).readSquare f t (0, 1)).2.1 =
      ((F.system σ i).readSquare f t (0, 0)).2.1 ∧ ((F.system σ i).readSquare f t (0, 1)).2.2 =
      ((F.system σ i).readSquare f t (1, 1)).2.2 ∧ ((F.system σ i).readSquare f t (1, 0)).2.1 =
      ((F.system σ i).readSquare f t (1, 1)).2.1 ∧ ((F.system σ i).readSquare f t (1, 0)).2.2 =
      ((F.system σ i).readSquare f t (0, 0)).2.2 := fun t => by
    rw [(h.upright t).2.2 (0, 1) (by simp [unitSquare]),
      (h.upright t).2.2 (1, 0) (by simp [unitSquare])]
    simp [TetraSystem.drawnPlaque]
  refine
    { regular := hreg
      positive_map := isPositiveMap_mirror h.positive_map
      cut_mem := fun a ha => h.cut_mem a ha
      leg_mem := fun c u hu hlt => ?_
      upright := fun t => ?_
      plaque_mem := fun t q hq => ?_
      avoids := fun c u hu hle t q hq e => ?_
      front := fun a s hs => ?_
      free_end := fun a ha => ?_
      covered := fun top p hp => ?_ }
  · simp only [hread]
    exact upsideDown_mem_openCube.2 (h.leg_mem c u hu hlt)
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := hcorner t
    obtain ⟨u₁, u₂, u₃⟩ := h.upright t
    simp only [TetraSystem.drawnPlaque, F.readSquare_mirror σ i f]
    simp only [upsideDown, sub_zero, sub_self, e₁, e₂, e₃, e₄]
    refine ⟨u₁, by linarith, fun q hq => ?_⟩
    rw [u₃ _ (hsquare q hq)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    unfold TetraSystem.drawnPlaque
    simp only
    ring
  · rw [F.readSquare_mirror σ i f, upsideDown_mem_openCube]
    exact h.plaque_mem t _ (hsquare q hq)
  · simp only [hread, F.readSquare_mirror σ i f] at e
    refine h.avoids c u hu hle t _ (hsquare q hq) ?_
    exact Prod.ext (congrArg Prod.fst e :) (sub_right_injective (congrArg Prod.snd e :))
  · obtain ⟨γ, ν, hγ, -, hc⟩ := h.exists_curves ((F.system σ i).arcOf a.1)
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have heq : EqOn ((F.mirror.system (!σ) i).readStrand
          (fun x => upsideDown (f (MoveBall.mirror x))) cut a.1)
        (fun t => upsideDown (γ (1 - t))) (Icc 0 1) := fun t ht =>
      (readCurves_mirror h hreg a.2 ht).1.trans (congrArg _
        (hc _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1.symm)
    have hder : HasDerivAt (fun t => upsideDown (γ (1 - t)))
        (MoveBall.mirror ((-1 : ℝ) • deriv γ (1 - s))) s := by
      have h₁ := ((hγ.differentiable (by simp) (1 - s)).hasDerivAt).scomp s
        ((hasDerivAt_id s).const_sub 1)
      have h₂ := (contDiff_upsideDown.differentiable (by simp) (γ (1 - s))).hasFDerivAt
        |>.comp_hasDerivAt s h₁
      rwa [fderiv_upsideDown] at h₂
    rw [derivWithin_congr heq (heq hs), hder.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs), (readCurves_mirror h hreg a.2 hs).2, map_smul,
      depthCoord_mirror, (hc _ hs').2.2]
    exact h.front ((F.system σ i).arcOf a.1) _ hs'
  · obtain ⟨top, p, hp, hcol, hdir, hpt, hfr, hev⟩ := h.free_end a ha
    refine ⟨!top, p, by cases top <;> simpa using hp, (hcol.trans (hobj a).symm), ?_, ?_, hfr, ?_⟩
    · rw [hdir, F.outgoing_mirror σ i a]
      cases (F.system σ i).outgoing a <;> cases top <;> rfl
    · simp only [hread, hpt, level_not]
      rfl
    · obtain ⟨x₀, hx₀, hev⟩ := hev
      refine ⟨x₀, hx₀, ?_⟩
      filter_upwards [hev, Iio_mem_nhds (h.cut_mem a ha).2, Ioi_mem_nhds (h.cut_mem a ha).1]
        with u hu h₁ h₀
      simp only [hread, F.read_comp_mirror σ i f a.1]
      refine ⟨hu.1, hu.2.1, ?_⟩
      rw [fderiv_upsideDown_comp (g := f ∘ (F.system σ i).spaceChart a.1)
        ((TetraSystem.spaceChart_differentiable h.regular h.positive_map
          (TetraSystem.leg_mem_smoothSet a.2 ⟨h₀.le, h₁⟩)).1.differentiableAt (by simp))]
      simpa [mirror_apply] using hu.2.2
  · obtain ⟨a, ha, hpt⟩ := h.covered (!top) p (by cases top <;> simpa using hp)
    refine ⟨a, ha, ?_⟩
    simp only [hread, hpt, level_not]
    simp [upsideDown]

end FiveCells

end DefectTQFT.MoveBall

end

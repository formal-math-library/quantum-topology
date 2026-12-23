/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanPlumb

/-!
# Rows and slabs of a plan from its numbers

In a drawing of a side of an untilted plan every leg runs from the band of its coupon straight up
or down to the level of its face, or to the floor or the roof when the face is free.  So which legs
cross a height, in which order, where two of them are seen at one place and what happens between
two heights are statements about finitely many numbers of the plan.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.endLevel`: where a leg ends.
* `DefectTQFT.MoveBall.PatternPlan.Passes`: a leg passes a height outside its band.
* `DefectTQFT.MoveBall.PatternPlan.IsApart`: the numbers that keep bands and legs apart.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.isRowOf_plan`: the rows.
* `DefectTQFT.MoveBall.PatternPlan.exists_window_of_same_place`: the double points.
* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_coupon_plan`,
  `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_crossing_plan`: the slabs.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable (plan : PatternPlan) (P : Finset (Fin 5)) (i : Bool) (k : Fin 5) (j : Fin 4)

/-- **Where a leg ends**: at the level of its face, or at the floor or the roof of the column when
the face is free. -/
def endLevel : ℝ :=
  if k.succAbove j ∈ sideSet P i then faceLevel (plan.places.symm k) (faceSlot plan.places k j)
  else bif DualModel.isUpper (faceSlot plan.places k j) then 15 / 4 else 1 / 4

/-- **A leg passes a height**: the height is outside the band of the coupon, on the side of the
face and not beyond the end. -/
def Passes (z : ℝ) : Prop :=
  1 / 50 ≤ plan.slotSign k j * (z - middleLevel (plan.places.symm k)) ∧
    plan.slotSign k j * (z - plan.endLevel P i k j) ≤ 0

/-- **A side keeps bands and legs apart**: no face is at the height of its coupon, and a leg that
enters the band of another cell stays farther out along its direction than the legs of that
cell. -/
structure IsApart : Prop where
  face : ∀ k ∈ sideSet P i, ∀ j, k.succAbove j ∈ sideSet P i →
    1 / 50 < |plan.endLevel P i k j - middleLevel (plan.places.symm k)|
  band : ∀ k ∈ sideSet P i, ∀ k' ∈ sideSet P i, k ≠ k' → ∀ j j',
    -(1 / 25) < plan.slotSign k' j' *
        (middleLevel (plan.places.symm k) - middleLevel (plan.places.symm k')) →
      plan.slotSign k' j' * (middleLevel (plan.places.symm k) - plan.endLevel P i k' j') < 1 / 50 →
        |planForm (plan.across (plan.places.symm k)) (plan.faceShift k j)| <
          |planForm (plan.across (plan.places.symm k))
            (plan.faceSpot k' j' - place (plan.places.symm k) 0)|

variable {plan P i} {k j}

theorem middleLevel_mem_Icc (l : Fin 5) : middleLevel l ∈ Icc (1 / 2 : ℝ) (7 / 2) := by
  fin_cases l <;> norm_num [middleLevel]

theorem columnLevel_floor : columnLevel (1 / 4) = 0 := by
  rw [columnLevel_of_mem ⟨le_rfl, by norm_num⟩]
  norm_num

theorem columnLevel_roof : columnLevel (15 / 4) = 1 := by
  rw [columnLevel_of_mem ⟨by norm_num, le_rfl⟩]
  norm_num

variable (ht : plan.IsTurning) (hc : plan.IsCoreTilt) (hf : plan.IsFanned)
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) (σ : Bool) (E : EndTurns)
  {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}

theorem strictMono_columnLevel : StrictMono columnLevel :=
  strictMono_of_deriv_pos deriv_columnLevel_pos

omit ht E in
/-- The height on a leg, in the column. -/
theorem legHeight_eq (ht : plan.IsTurning) (E : EndTurns)
    (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) (u : ℝ) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight
        ((bands ht).shape.turnedRead E) c u =
      columnLevel (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c u).2.2 :=
  rfl

variable (hout : ∀ t j, outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing
    (t, j)) = plan.slotSign (missed P i t) j)
  (hp : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsPlumbed (bands ht) E cut
    (fun t => bandPos.symm (plan.places.symm (missed P i t)))
    (fun c => plan.faceSpot (missed P i c.1) c.2))
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)
  (hr : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsRising
    ((bands ht).shape.turnedRead E) cut)

include hp in
theorem abs_start_sub (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) :
    |(((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c 0).2.2 -
      middleLevel (plan.places.symm (missed P i c.1))| < 1 / 50 := by
  have := hp.start c
  rwa [bandHeight_symm] at this

include hp h hr hout in
/-- **A leg ends at its end level.** -/
theorem height_legEnd (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) :
    (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c
      (TetraSystem.IsDrawnBy.legEnd (cut := cut) c)).2.2 =
        plan.endLevel P i (missed P i c.1) c.2 := by
  have hup : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c =
      DualModel.isUpper (faceSlot plan.places (missed P i c.1) c.2) := by
    have := hout c.1 c.2
    revert this
    simp only [slotSign, Prod.mk.eta]
    cases ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;>
      cases DualModel.isUpper (faceSlot plan.places (missed P i c.1) c.2) <;>
      simp [outward] <;> norm_num
  cases hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c with
  | some a =>
    have hmem : (missed P i c.1).succAbove c.2 ∈ sideSet P i := by
      by_contra hn
      exact Option.some_ne_none a (hm.symm.trans (dif_neg hn))
    simp only [TetraSystem.IsDrawnBy.legEnd, hm, Option.elim, endLevel, if_pos hmem]
    rw [legSpace_system ho σ i c ⟨zero_le_one, le_rfl⟩]
    exact plan.legZ_one _ _
  | none =>
    have hmem : (missed P i c.1).succAbove c.2 ∉ sideSet P i := fun hn =>
      Option.some_ne_none _ ((dif_pos hn).symm.trans hm)
    simp only [TetraSystem.IsDrawnBy.legEnd, hm, Option.elim, endLevel, if_neg hmem]
    obtain ⟨top, p, -, -, -, hpt, -⟩ := h.free_end c hm
    have hlev : columnLevel
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c (cut c)).2.2 = level top :=
      congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hpt
    have hcut := h.cut_mem c hm
    have hmono := h.strictMonoOn_legHeight hr c
      (a := 0) ⟨⟨le_rfl, zero_le_one⟩, fun _ => hcut.1.le⟩
      (b := cut c) ⟨⟨hcut.1.le, hcut.2.le⟩, fun _ => le_rfl⟩ hcut.1
    simp only [legHeight_eq ho σ ht E] at hmono
    rw [hlev] at hmono
    obtain ⟨h₀, h₁⟩ := abs_lt.1 (abs_start_sub ht ho σ E hp c)
    obtain ⟨m₀, m₁⟩ := middleLevel_mem_Icc (plan.places.symm (missed P i c.1))
    have l₀ : 0 < columnLevel
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c 0).2.2 :=
      columnLevel_floor.symm.trans_lt (strictMono_columnLevel (by linarith))
    have l₁ : columnLevel
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c 0).2.2 < 1 :=
      (strictMono_columnLevel (by linarith)).trans_eq columnLevel_roof
    rw [← hup]
    refine strictMono_columnLevel.injective (hlev.trans ?_)
    cases hs : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;> cases top <;>
      simp only [hs, outward, level, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul,
        cond_false, cond_true, columnLevel_floor, columnLevel_roof] at hmono ⊢ <;>
      linarith

include hp h hr hout in
/-- **The heights of a leg**: from the band of its coupon to its end. -/
theorem legSpace_range {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    {u : ℝ} (hu : u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c) :
    -(1 / 50) < plan.slotSign (missed P i c.1) c.2 *
        ((((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c u).2.2 -
          middleLevel (plan.places.symm (missed P i c.1))) ∧
      plan.slotSign (missed P i c.1) c.2 *
        ((((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c u).2.2 -
          plan.endLevel P i (missed P i c.1) c.2) ≤ 0 := by
  have hmono := (h.strictMonoOn_legHeight hr c).monotoneOn
  have h₀ := (h.mem_legTimes_iff c).2 (left_mem_Icc.2 (h.legEnd_mem c).1.le)
  have h₁ := hmono h₀ hu hu.1.1
  have h₂ := hmono hu (h.legEnd_mem c).2 ((h.mem_legTimes_iff c).1 hu).2
  simp only [legHeight_eq ho σ ht E, height_legEnd ht ho σ E hout hp h hr c] at h₁ h₂
  obtain ⟨a₀, a₁⟩ := abs_lt.1 (abs_start_sub ht ho σ E hp c)
  rw [← hout c.1 c.2]
  cases hs : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;>
    simp only [hs, outward, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul,
      neg_le_neg_iff, neg_sub, strictMono_columnLevel.le_iff_le] at h₁ h₂ ⊢ <;>
    constructor <;> linarith

include hp h hr hout in
/-- Away from the band a leg passes its heights. -/
theorem passes_legSpace {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    {u : ℝ} (hu : u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c)
    (hfar : 1 / 50 ≤ |(((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c u).2.2 -
      middleLevel (plan.places.symm (missed P i c.1))|) :
    plan.Passes P i (missed P i c.1) c.2
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c u).2.2 := by
  obtain ⟨h₁, h₂⟩ := legSpace_range ht ho σ E hout hp h hr hu
  refine ⟨?_, h₂⟩
  rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i c.1) c.2) with e | e <;>
    rw [e] at h₁ ⊢ <;> rcases le_abs.1 hfar with hz | hz <;> linarith

include hp in
/-- Bands and legs apart, as the column asks it. -/
theorem clear_of_isApart (hap : plan.IsApart P i)
    (hout : ∀ t j, outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing
      (t, j)) = plan.slotSign (missed P i t) j)
    (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
      ((bands ht).shape.turnedRead E) cut d A B)
    (hr : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsRising
      ((bands ht).shape.turnedRead E) cut) :
    ∀ c c' : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4, c.1 ≠ c'.1 →
      ∀ u' ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c',
      |(((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c' u').2.2 -
          bandHeight (bandPos.symm (plan.places.symm (missed P i c.1)))| < 1 / 50 →
        |(bands ht).along (bandHeight (bandPos.symm (plan.places.symm (missed P i c.1))))
            (plan.faceSpot (missed P i c.1) c.2 -
              (bands ht).centre (bandPos.symm (plan.places.symm (missed P i c.1))))| <
          |(bands ht).along (bandHeight (bandPos.symm (plan.places.symm (missed P i c.1))))
            (plan.faceSpot (missed P i c'.1) c'.2 -
              (bands ht).centre (bandPos.symm (plan.places.symm (missed P i c.1))))| := by
  intro c c' hne u' hu' hz
  obtain ⟨h₁, h₂⟩ := legSpace_range ht ho σ E hout hp h hr hu'
  rw [bandHeight_symm] at hz ⊢
  obtain ⟨z₀, z₁⟩ := abs_lt.1 hz
  have key := hap.band _ (missed_mem P i c.1) _ (missed_mem P i c'.1)
    ((missed P i).injective.ne hne) c.2 c'.2
  have hc : (bands ht).centre (bandPos.symm (plan.places.symm (missed P i c.1))) =
      place (plan.places.symm (missed P i c.1)) 0 := by simp [bands]
  simp only [Bands.along, dirAt_bands, hc, planForm] at key ⊢
  have e : plan.faceSpot (missed P i c.1) c.2 - place (plan.places.symm (missed P i c.1)) 0 =
      plan.faceShift (missed P i c.1) c.2 := by simp [faceSpot]
  rw [e]
  refine key ?_ ?_ <;>
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i c'.1) c'.2) with e' | e' <;>
      rw [e'] at h₁ h₂ ⊢ <;> linarith

variable [RightRigidCategory C]

include hp hout in
/-- A leg that passes a height crosses it there. -/
theorem crosses_plan {z : ℝ}
    (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    (hz : plan.Passes P i (missed P i c.1) c.2 z)
    (hne : (missed P i c.1).succAbove c.2 ∈ sideSet P i →
      z ≠ plan.endLevel P i (missed P i c.1) c.2) :
    (h.risingBranch hr c).Crosses (columnLevel z) := by
  obtain ⟨a₀, a₁⟩ := abs_lt.1 (abs_start_sub ht ho σ E hp c)
  obtain ⟨hz₀, hz₁⟩ := hz
  have hend := height_legEnd ht ho σ E hout hp h hr c
  have hb := h.bottom_risingBranch hr c
  have htop := h.top_risingBranch hr c
  rw [legHeight_eq ho σ ht E] at hb htop
  rw [← hout c.1 c.2] at hz₀ hz₁
  by_cases he : z = plan.endLevel P i (missed P i c.1) c.2
  · have hmem : (missed P i c.1).succAbove c.2 ∉ sideSet P i := fun hm => hne hm he
    have hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c = none := dif_neg hmem
    have hcut := h.cut_mem c hm
    have hle : TetraSystem.IsDrawnBy.legEnd (cut := cut) c = cut c := by
      simp [TetraSystem.IsDrawnBy.legEnd, hm]
    rw [show columnLevel z = ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight
      ((bands ht).shape.turnedRead E) c (cut c) by rw [legHeight_eq ho σ ht E, ← hle, hend, he]]
    refine h.crosses_legBranch c _ _ _ _ _ _ ?_ hcut.2
      (hr c _ ⟨⟨hcut.1.le, hcut.2.le⟩, fun _ => le_rfl⟩ hcut.2)
    rw [hle]
    exact ⟨hcut.1.le, le_rfl⟩
  · refine Diagram.Branch.crosses_of_mem _ ?_
    rw [hb, htop]
    cases hs : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;>
      simp only [hs, outward, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul,
        hend] at hz₀ hz₁ ⊢ <;>
      refine ⟨strictMono_columnLevel ?_, strictMono_columnLevel ?_⟩ <;>
      first
        | linarith
        | exact lt_of_le_of_ne (by linarith) he
        | exact lt_of_le_of_ne (by linarith) (Ne.symm he)

include hp hout in
/-- **The rows**: the legs that pass a height, ordered along the direction there, when all
others end before it or begin after it. -/
theorem isRowOf_plan {z : ℝ} (hz : z ∈ Icc (1 / 4 : ℝ) (15 / 4)) {n : ℕ}
    (e : Fin n → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    (hpass : ∀ a, plan.Passes P i (missed P i (e a).1) (e a).2 z ∧
      ((missed P i (e a).1).succAbove (e a).2 ∈ sideSet P i →
        z ≠ plan.endLevel P i (missed P i (e a).1) (e a).2))
    (hoff : ∀ c, c ∉ range e →
      plan.slotSign (missed P i c.1) c.2 * (z - middleLevel (plan.places.symm (missed P i c.1))) ≤
          -(1 / 50) ∨
        0 < plan.slotSign (missed P i c.1) c.2 * (z - plan.endLevel P i (missed P i c.1) c.2))
    (hord : ∀ a a', a < a' → (bands ht).along z (plan.faceSpot (missed P i (e a).1) (e a).2 -
      plan.faceSpot (missed P i (e a').1) (e a').2) < 0) :
    h.drawing.IsRowOf (columnLevel z) (h.risingBranch hr ∘ e) := by
  refine TetraSystem.IsDrawnBy.isRowOf_risingBranch hp h hr
    ⟨columnLevel_floor.symm.trans_le (strictMono_columnLevel.monotone hz.1),
      (strictMono_columnLevel.monotone hz.2).trans_eq columnLevel_roof⟩ e
    (fun a => crosses_plan ht ho σ E hout hp h hr _ (hpass a).1 (hpass a).2) (fun c hc hz' => ?_)
    (fun a => ?_) hord
  · rw [h.bottom_risingBranch hr c, h.top_risingBranch hr c, legHeight_eq ho σ ht E,
      legHeight_eq ho σ ht E] at hz'
    obtain ⟨a₀, a₁⟩ := abs_lt.1 (abs_start_sub ht ho σ E hp c)
    have hend := height_legEnd ht ho σ E hout hp h hr c
    have hoff' := hoff c hc
    rw [← hout c.1 c.2] at hoff'
    cases hs : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;>
      simp only [hs, outward, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul, mem_Icc,
        strictMono_columnLevel.le_iff_le, hend] at hoff' hz' <;>
      rcases hoff' with h' | h' <;> linarith [hz'.1, hz'.2]
  · rw [bandHeight_symm]
    have h' := (hpass a).1.1
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i (e a).1) (e a).2) with e' | e' <;>
      rw [e'] at h' <;> rw [le_abs] <;> [left; right] <;> linarith

include hp hr hout in
/-- **Double points**: two verticals, where their pairings with the direction agree. -/
theorem exists_window_of_same_place (hap : plan.IsApart P i) {W : Finset (ℝ × ℝ)}
    (hW : ∀ c c' : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4,
      plan.faceSpot (missed P i c.1) c.2 ≠ plan.faceSpot (missed P i c'.1) c'.2 →
      ∀ z, plan.Passes P i (missed P i c.1) c.2 z → plan.Passes P i (missed P i c'.1) c'.2 z →
      (bands ht).along z (plan.faceSpot (missed P i c.1) c.2 -
        plan.faceSpot (missed P i c'.1) c'.2) = 0 →
      ∃ w ∈ W, columnLevel z ∈ Ioo w.1 w.2)
    (r r' : Fin h.drawing.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (s' : ℝ)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (he : (h.drawing.strand r s).2 = (h.drawing.strand r' s').2)
    (hne : (r, s) ≠ (r', s')) : ∃ w ∈ W, (h.drawing.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  obtain ⟨c, u, hu, hle, hpt, -, -⟩ := h.exists_point r hs
  obtain ⟨c', u', hu', hle', hpt', -, -⟩ := h.exists_point r' hs'
  change h.strand r s = _ at hpt
  change (h.strand r s).2 = (h.strand r' s').2 at he
  rw [hpt, hpt'] at he
  rcases TetraSystem.IsDrawnBy.along_eq_zero_of_same_place hp h hr
    (clear_of_isApart ht ho σ E hp hap hout h hr) (c := c) (c' := c') (u := u) (u' := u')
    ⟨hu, hle⟩ ⟨hu', hle'⟩ he with e | ⟨hspot, hz, hfar, hfar', halong⟩
  · refine absurd ?_ hne
    obtain ⟨hr', hs'' | ⟨hann, -⟩⟩ := h.drawing.strand_injective r r' s s' hs hs'
      (hpt.trans ((congrArg _ e).trans hpt'.symm))
    · exact Prod.ext hr' hs''
    · simp [TetraSystem.IsDrawnBy.drawing, TetraSystem.dualGraph] at hann
  · rw [bandHeight_symm] at hfar hfar'
    have h₁ := passes_legSpace ht ho σ E hout hp h hr (c := c) ⟨hu, hle⟩ hfar
    have h₂ := passes_legSpace ht ho σ E hout hp h hr (c := c') ⟨hu', hle'⟩ hfar'
    rw [← hz] at h₂
    obtain ⟨w, hw, hmem⟩ := hW c c' hspot _ h₁ h₂ halong
    refine ⟨w, hw, ?_⟩
    show (h.strand r s).2.2 ∈ _
    rw [hpt]
    exact hmem

omit [RightRigidCategory C] in
include hc hf in
/-- A coupon is within a hundredth of the middle level of its position. -/
theorem readSquare_height (t : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ z, |z - middleLevel (plan.places.symm (missed P i t))| ≤ 1 / 100 ∧
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
        ((bands ht).shape.turnedRead E) t q).2.2 = columnLevel z := by
  set q' : ℝ × ℝ := (q.1,
    if ((squeezedCells plan.isTilt_tiltMap ho).system σ i).positive t then q.2 else 1 - q.2)
  have hq' : q' ∈ unitSquare := by
    refine ⟨hq.1, ?_⟩
    show (if _ then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
    split
    · exact hq.2
    · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  obtain ⟨h₁, h₂, h₃⟩ := square_core hq'
  refine ⟨(plan.cellSpace (missed P i t) (DualModel.square q')).2.2, ?_, ?_⟩
  · rw [plan.cellSpace_core _ hc hf.isSlow h₁ h₂]
    dsimp only
    rw [add_sub_cancel_left, abs_div, abs_mul, hf.rate, abs_of_pos (show (0 : ℝ) < 50 by norm_num),
      div_le_iff₀ (by norm_num)]
    nlinarith [h₃, abs_nonneg (DualModel.square q').2.2]
  · exact congrArg (fun x : ℝ × ℝ × ℝ => columnLevel x.2.2)
      (plan.cellChart_squeezedCells_eq _ ho h₁)

include hc hf in
/-- A coupon stays out of the slabs that avoid its band. -/
theorem plaque_notMem {a b : ℝ}
    (t : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card)
    (hab : middleLevel (plan.places.symm (missed P i t)) + 1 / 50 ≤ a ∨
      b ≤ middleLevel (plan.places.symm (missed P i t)) - 1 / 50)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (h.drawing.plaque t q).2.2 ∉ Icc (columnLevel a) (columnLevel b) := by
  intro hmem
  obtain ⟨z₀, hz₀, e₀⟩ := readSquare_height ht hc hf ho σ E t (q := (0, 0))
    ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  obtain ⟨z₁, hz₁, e₁⟩ := readSquare_height ht hc hf ho σ E t (q := (1, 1))
    ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩
  obtain ⟨h₀, h₁⟩ := h.plaque_height_mem t hq
  rw [e₀] at h₀
  rw [e₁] at h₁
  have k₀ := strictMono_columnLevel.le_iff_le.1 (h₀.trans hmem.2)
  have k₁ := strictMono_columnLevel.le_iff_le.1 (hmem.1.trans h₁)
  obtain ⟨a₀, a₁⟩ := abs_le.1 hz₀
  obtain ⟨b₀, b₁⟩ := abs_le.1 hz₁
  rcases hab with h' | h' <;> linarith

omit [RightRigidCategory C] in
/-- The middles of the sewn faces are outside the bands. -/
theorem face_far (hap : plan.IsApart P i)
    (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    (hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c ≠ none) :
    1 / 50 < |(((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c 1).2.2 -
      bandHeight (bandPos.symm (plan.places.symm (missed P i c.1)))| := by
  have hmem : (missed P i c.1).succAbove c.2 ∈ sideSet P i := by
    by_contra hn
    exact hm (dif_neg hn)
  have := hap.face _ (missed_mem P i c.1) c.2 hmem
  rw [endLevel, if_pos hmem, ← plan.legZ_one] at this
  rwa [bandHeight_symm, legSpace_system ho σ i c ⟨zero_le_one, le_rfl⟩]

omit hp hout in
include h hr in
/-- The branches of two mated legs, the first incoming, meet at the face. -/
theorem joins_at_face {b c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hk : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate b = some c)
    (hb : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing b = false) :
    (h.risingBranch hr b).ribbon = (h.risingBranch hr c).ribbon ∧
      (h.risingBranch hr b).stop = 1 ∧
      ∃ s, s ∈ Icc (h.risingBranch hr c).start (h.risingBranch hr c).stop ∧
        s ∈ Icc (h.risingBranch hr b).start (h.risingBranch hr b).stop ∧
        (h.risingBranch hr c).height s = columnLevel
          (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legSpace c 1).2.2 := by
  have hm := ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate_symm _ _ hk
  have hend : ∀ {a a'}, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = some a' →
      (1 : ℝ) ∈ Icc 0 (TetraSystem.IsDrawnBy.legEnd (cut := cut) a) := fun he => by
    simp [TetraSystem.IsDrawnBy.legEnd, he]
  refine ⟨congrArg (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcEquiv ·)
      (TetraSystem.arcOf_eq_of_mate hk),
    h.stop_legBranch_of_incoming b _ _ _ _ _ _ hb rfl,
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c 1,
    (h.mem_legBranch_iff c (h.legEnd_mem c).1 le_rfl (h.legEnd_mem c).2.1.2 (h.legEnd_mem c).2.2
      _ _).2 ⟨1, hend hm, rfl⟩,
    (h.mem_legBranch_iff b (h.legEnd_mem b).1 le_rfl (h.legEnd_mem b).2.1.2 (h.legEnd_mem b).2.2
      _ _).2 ⟨1, hend hk, ?_⟩, ?_⟩
  · simp only [TetraSystem.readParam, hk, hm, Option.elim]
    split <;> split <;> norm_num
  · exact (h.height_legBranch c (h.legEnd_mem c).1 le_rfl (h.legEnd_mem c).2.1.2
      (h.legEnd_mem c).2.2 _ _ (hend hm)).trans (legHeight_eq ho σ ht E c 1)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

include hc hf hp hout in
/-- **The slab of a coupon.** -/
theorem hasSlabValue_coupon_plan (hap : plan.IsApart P i) {z z' : ℝ} {n m : ℕ}
    {e : Fin n → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    {e' : Fin m → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hP : h.drawing.IsRowOf (columnLevel z) (h.risingBranch hr ∘ e))
    (hQ : h.drawing.IsRowOf (columnLevel z') (h.risingBranch hr ∘ e'))
    (t : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card)
    (hlow : z ≤ middleLevel (plan.places.symm (missed P i t)) - 1 / 50)
    (hhigh : middleLevel (plan.places.symm (missed P i t)) + 1 / 50 ≤ z')
    (honly : ∀ t', t' ≠ t → middleLevel (plan.places.symm (missed P i t')) + 1 / 50 ≤ z ∨
      z' ≤ middleLevel (plan.places.symm (missed P i t')) - 1 / 50)
    (hW : ∀ w ∈ W, w.2 < columnLevel z ∨ columnLevel z' < w.1)
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : a₀ ⊗ a₁ ⟶ b₀ ⊗ b₁)
    (hg : Arrow.mk g = Arrow.mk (d.coupon t))
    (ha₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 0) = a₀)
    (ha₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 1) = a₁)
    (hb₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 0) = b₀)
    (hb₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 1) = b₁)
    (hwp : hP.row.word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (hwq : hQ.row.word = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ a : Fin n, a.1 = Lc.length ∨ a.1 = Lc.length + 1 → ∃ k,
      e a = (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false k) ∨
        ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate
            (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false k) = some (e a) ∧
          plan.endLevel P i (missed P i (e a).1) (e a).2 ∈ Icc z z') :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hwp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [(a₀, true), (a₁, true)] Rc).hom ≫
        ((tensorListIso signedObj [(a₀, true), (a₁, true)]).inv ≫ g ≫
          (tensorListIso signedObj [(b₀, true), (b₁, true)]).hom) ▷ listObj signedObj Rc ≫
        (appIso signedObj [(b₀, true), (b₁, true)] Rc).inv) ≫
      (castIso signedObj hwq).inv) := by
  have hcorner : ∀ t, ∀ q ∈ unitSquare, ∃ w,
      middleLevel (plan.places.symm (missed P i t)) - 1 / 100 ≤ w ∧
      w ≤ middleLevel (plan.places.symm (missed P i t)) + 1 / 100 ∧
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
        ((bands ht).shape.turnedRead E) t q).2.2 = columnLevel w := fun t q hq => by
    obtain ⟨w, hw, e⟩ := readSquare_height ht hc hf ho σ E t hq
    obtain ⟨h₀, h₁⟩ := abs_le.1 hw
    exact ⟨w, by linarith, by linarith, e⟩
  have hq₀ : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hq₁ : ((1 : ℝ), (1 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩
  refine h.hasSlabValue_coupon_drawing hP hQ (strictMono_columnLevel (by linarith)) ?_
    (fun r s hs _ => TetraSystem.IsDrawnBy.deriv_height_ne_zero hp h hr
      (face_far ho σ hap) r hs) t ?_ ?_ ?_ g hg ha₀ ha₁ hb₀ hb₁ hwp hwq ?_
  · intro x hx w hw hx'
    rcases hW w hw with h' | h' <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  · obtain ⟨w, hw, -, e₀⟩ := hcorner t _ hq₀
    rw [e₀]
    exact strictMono_columnLevel (by linarith)
  · obtain ⟨w, -, hw, e₁⟩ := hcorner t _ hq₁
    rw [e₁]
    exact strictMono_columnLevel (by linarith)
  · intro t' ht'
    rcases honly t' ht' with h' | h'
    · obtain ⟨w, -, hw, e₁⟩ := hcorner t' _ hq₁
      rw [e₁]
      exact Or.inl (strictMono_columnLevel (by linarith))
    · obtain ⟨w, hw, -, e₀⟩ := hcorner t' _ hq₀
      rw [e₀]
      exact Or.inr (strictMono_columnLevel (by linarith))
  · intro a ha
    obtain ⟨k, hk | ⟨hk, hlev⟩⟩ := hend a ha
    · refine ⟨⟨k, by rw [Function.comp_apply, hk]; rfl⟩, Or.inl ?_⟩
      rw [Function.comp_apply, hk]
      exact h.stop_legBranch_of_incoming _ _ _ _ _ _ _
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing_port t false k) rfl
    -- the branch below goes on past the face in the branch of the leg of the coupon
    refine ⟨⟨k, congrArg (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcEquiv ·)
      (TetraSystem.arcOf_eq_of_mate hk).symm⟩, Or.inr ⟨h.risingBranch hr
        (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false k), ?_⟩⟩
    obtain ⟨hβ, hstop, s, hs, hs', hh⟩ := joins_at_face (plan := plan) ht ho σ E h hr hk
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing_port t false k)
    refine ⟨hβ, hstop, s, hs, hs', ?_⟩
    have hend' := height_legEnd ht ho σ E hout hp h hr (e a)
    simp only [TetraSystem.IsDrawnBy.legEnd,
      ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate_symm _ _ hk, Option.elim] at hend'
    show (h.risingBranch hr (e a)).height s ∈ _
    rw [hh, hend']
    exact ⟨strictMono_columnLevel.monotone hlev.1, strictMono_columnLevel.monotone hlev.2⟩

include hc hf hp in
/-- **The slab of a crossing.** -/
theorem hasSlabValue_crossing_plan (hap : plan.IsApart P i) {z z' : ℝ} (hlt : z < z') {n m : ℕ}
    {e : Fin n → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    {e' : Fin m → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hP : h.drawing.IsRowOf (columnLevel z) (h.risingBranch hr ∘ e))
    (hQ : h.drawing.IsRowOf (columnLevel z') (h.risingBranch hr ∘ e'))
    (hbands : ∀ t, middleLevel (plan.places.symm (missed P i t)) + 1 / 50 ≤ z ∨
      z' ≤ middleLevel (plan.places.symm (missed P i t)) - 1 / 50)
    (p : Bool) {Lc Rc : List (C × Bool)} {y t : C × Bool}
    (hyp : hP.row.word = Lc ++ y :: t :: Rc) (hyq : hQ.row.word = Lc ++ t :: y :: Rc)
    (hswap : ∀ (a : Fin n) (b : Fin m),
      b.1 = Equiv.swap Lc.length (Lc.length + 1) a.1 → e' b = e a)
    (hpair : ∀ a a', a ≠ a' → ∀ x ∈ Icc z z',
      (bands ht).along x (plan.faceSpot (missed P i (e a).1) (e a).2 -
        plan.faceSpot (missed P i (e a').1) (e a').2) = 0 →
      x ∈ Icc (17 / 40 : ℝ) (143 / 40) ∧
        ((bands ht).aside x (plan.faceSpot (missed P i (e a).1) (e a).2 -
          plan.faceSpot (missed P i (e a').1) (e a').2) < 0 →
        a.1 = (if p then Lc.length + 1 else Lc.length) ∧
          a'.1 = if p then Lc.length else Lc.length + 1)) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hyp).hom ≫
      listWhiskerLeft signedObj Lc (passMap signedObj p y [t] Rc) ≫
        (castIso signedObj hyq).inv) := by
  refine TetraSystem.IsDrawnBy.hasSlabValue_crossing_risingBranch hp h hr hlt hP hQ
    (face_far ho σ hap) (fun t q hq => plaque_notMem ht hc hf ho σ E h t (hbands t) hq)
    p hyp hyq hswap (fun a x hx => ?_) hpair
  rw [bandHeight_symm, le_abs]
  rcases hbands (e a).1 with h' | h'
  · exact Or.inl (by linarith [hx.1])
  · exact Or.inr (by linarith [hx.2])

end DefectTQFT.MoveBall.PatternPlan

end

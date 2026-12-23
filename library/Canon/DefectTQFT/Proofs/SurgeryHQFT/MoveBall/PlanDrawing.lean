/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanEnds

/-!
# The drawing of a plan in its column

The column of a plan, with its framings turned at the ends, reads either side of the plan from
the front: the coupons as upright rectangles, the framings nowhere away from the viewer, and the
legs to the other side as verticals at the three ports of either end, which leave the cube and
run on to the end of the column.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.IsDrawable`: the conditions on the numbers.
* `DefectTQFT.MoveBall.PatternPlan.planBoundary`: the boundaries of the drawing.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.isDrawnBy`: the reading draws a side.
* `DefectTQFT.MoveBall.PatternPlan.isColumnedBy`: beyond the cuts the legs are ends of the column.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg legFraming)

open TetraSystem (place_succAbove succAbove_place)

namespace PatternPlan

variable (plan : PatternPlan) (P : Finset (Fin 5)) (spotOf : Fin 5 → Fin 5 → Bool × Fin 3)

/-- **The numbers of a plan draw it in the column.** -/
structure IsDrawable (σ : Bool) (ht : plan.IsTurning) (E : EndTurns) : Prop where
  coreTilt : plan.IsCoreTilt
  steep : plan.IsSteep
  signed : ∀ i, ∀ k ∈ sideSet P i,
    0 < plan.couponRate (plan.places.symm k) * (if cellSign σ i k then (1 : ℝ) else -1)
  viewed : plan.IsViewed
  reaching : plan.IsReaching P spotOf
  turned : plan.IsEndTurned P spotOf ht E
  moderate : plan.IsModerate ht

/-- The spot of a face between the sides, by the numbering of these faces. -/
def spotAt (e : Fin (P ×ˢ Pᶜ).card) : Bool × Fin 3 :=
  spotOf (freeEnd P false e) (freeEnd P true e)

/-- The cuts of a side. -/
def cuts (i : Bool) (a : Fin (sideSet P i).card × Fin 4) : ℝ :=
  plan.cutTime spotOf (missed P i a.1) a.2

/-- The ends of a side in the column. -/
def fars (i : Bool) (a : Fin (sideSet P i).card × Fin 4) : ℝ :=
  plan.farTime spotOf (missed P i a.1) a.2

variable {plan} {P} {spotOf}

theorem IsReaching.spotAt_injective (h : plan.IsReaching P spotOf) :
    Function.Injective (spotAt P spotOf) := by
  intro e e' he
  obtain ⟨h₁, h₂⟩ := h.injective _ (freeEnd_mem P false e) _ (freeEnd_not_mem P false e)
    _ (freeEnd_mem P false e') _ (freeEnd_not_mem P false e') he
  refine (P ×ˢ Pᶜ).equivFin.symm.injective (Subtype.ext (Prod.ext ?_ ?_))
  exacts [h₁, h₂]

theorem IsReaching.spotAt_eq (h : plan.IsReaching P spotOf) (i : Bool)
    (e : Fin (P ×ˢ Pᶜ).card) :
    spotOf (missed P i (FiveCells.outer i e).1)
        ((missed P i (FiveCells.outer i e).1).succAbove (FiveCells.outer i e).2) =
      spotAt P spotOf e := by
  simp only [FiveCells.outer, missed_slot, succAbove_place (freeEnd_ne P i e)]
  cases i
  exacts [rfl, h.comm _ _]

section System

variable {ht : plan.IsTurning} {E : EndTurns} {σ : Bool}
  (hd : plan.IsDrawable P spotOf σ ht E)

/-- **The boundaries of the drawing of a plan.** -/
def IsDrawable.planBoundary {C : Type u} (obj : Fin (P ×ˢ Pᶜ).card → C)
    (dir : Fin (P ×ˢ Pᶜ).card → Bool)
    (top : Bool) : Boundary C :=
  endBoundary (bands ht).endPort hd.turned.port_mem hd.turned.port_injective (spotAt P spotOf)
    hd.reaching.spotAt_injective obj dir top

theorem IsDrawable.isCentred_planBoundary {C : Type u} (obj : Fin (P ×ˢ Pᶜ).card → C)
    (dir : Fin (P ×ˢ Pᶜ).card → Bool) (top : Bool) :
    (hd.planBoundary obj dir top).IsCentred :=
  isCentred_endBoundary

variable (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {i : Bool}

theorem outer_of_mate_eq_none {a : Fin (sideSet P i).card × Fin 4}
    (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = none) :
    ¬(missed P i a.1 ∈ P ↔ (missed P i a.1).succAbove a.2 ∈ P) := by
  have hk := missed_mem P i a.1
  have hm : (missed P i a.1).succAbove a.2 ∉ sideSet P i := fun hm =>
    Option.some_ne_none _ ((dif_pos hm).symm.trans h)
  cases i <;> simp [sideSet] at hk hm <;> tauto

theorem inner_of_mate_eq_some {a b : Fin (sideSet P i).card × Fin 4}
    (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = some b) :
    (missed P i a.1 ∈ P ↔ (missed P i a.1).succAbove a.2 ∈ P) := by
  have hk := missed_mem P i a.1
  have hm : (missed P i a.1).succAbove a.2 ∈ sideSet P i :=
    (FiveCells.partner_eq_some_iff.1 h).1 ▸ missed_mem P i b.1
  cases i <;> simp [sideSet] at hk hm <;> tauto

theorem spaceChart_leg (c : Fin (sideSet P i).card × Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart c.1 (leg c.2 u) =
      plan.cellSpace (missed P i c.1) (leg c.2 u) :=
  plan.cellChart_squeezedCells_eq _ ho (leg_mem_solid c.2 hu)

/-- Inside its tetrahedron a system has the derivatives of the cells of the plan. -/
theorem fderiv_comp_spaceChart (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (c : Fin (sideSet P i).card × Fin 4) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    fderiv ℝ (f ∘ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart c.1)
        (leg c.2 u) = fderiv ℝ (f ∘ plan.cellSpace (missed P i c.1)) (leg c.2 u) :=
  ((plan.cellChart_squeezedCells_eventuallyEq (missed P i c.1) ho
    (DualModel.leg_mem_openTetrahedron c.2 hu)).fun_comp f).fderiv_eq

include hd

/-- The height of a leg up to its cut. -/
theorem legZ_mem_cube (c : Fin (sideSet P i).card × Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hlt : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c = none →
      u < plan.cuts P spotOf i c) :
    plan.legZ (missed P i c.1) c.2 u ∈ Ioo (1 / 4 : ℝ) (15 / 4) := by
  set k := missed P i c.1
  have hs := hd.steep.slow
  obtain ⟨h₀, h₁⟩ := slotSign_mul_legZ_mem (k := k) (j := c.2) hd.coreTilt hs hu
  obtain ⟨m₀, m₁⟩ := middleLevel_mem_Icc (plan.places.symm k)
  rcases hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c with _ | b
  · have hout := outer_of_mate_eq_none ho hm
    obtain ⟨-, -, -, hord⟩ := legTime_spec hd.coreTilt hs
      (isReached_cutHeight hd.reaching hout).1
    have hz := (hord u hu).1 (hlt hm)
    rw [slotSign_of_outer hd.reaching hout] at h₀ hz
    generalize (spotOf k (k.succAbove c.2)).1 = top at h₀ hz
    cases top <;> simp only [outward, cutHeight, cond, Bool.false_eq_true, if_false, if_true]
        at h₀ hz <;> constructor <;> linarith
  · obtain ⟨L₀, L₁⟩ := hd.reaching.inner k c.2 (inner_of_mate_eq_some ho hm)
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k c.2) with e | e <;> rw [e] at h₀ h₁ <;>
      rcases le_max_iff.1 h₁ with h₂ | h₂ <;> constructor <;> linarith

/-- A point of a coupon: its height and that it is over the disc. -/
theorem cellSpace_square_mem (k : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (plan.cellSpace k (DualModel.square q)).2.2 ∈ Icc (23 / 50 : ℝ) (177 / 50) ∧
      plan.cellSpace k (DualModel.square q) ∈ core := by
  obtain ⟨h₁, h₂, h₃⟩ := square_core hq
  have hs := hd.steep.slow
  refine ⟨?_, plan.cellSpace_core_mem hd.coreTilt hs h₁ h₂⟩
  rw [plan.cellSpace_core k hd.coreTilt hs h₁ h₂]
  obtain ⟨m₀, m₁⟩ := middleLevel_mem_Icc (plan.places.symm k)
  have h : |plan.couponRate (plan.places.symm k) * (DualModel.square q).2.2 / 50| ≤ 1 / 100 := by
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 50 by norm_num), div_le_iff₀ (by norm_num)]
    exact (mul_le_mul (hs _) h₃ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 h
  constructor <;> linarith

/-- **A coupon in the drawing.** -/
theorem readSquare_eq (t : Fin (sideSet P i).card) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (q.1, if cellSign σ i (missed P i t) then q.2 else 1 - q.2) ∈ unitSquare ∧
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
        ((bands ht).shape.turnedRead E) t q =
      (bands ht).shape.read (plan.cellSpace (missed P i t)
        (DualModel.square (q.1, if cellSign σ i (missed P i t) then q.2 else 1 - q.2))) := by
  have hq' : (q.1, if cellSign σ i (missed P i t) then q.2 else 1 - q.2) ∈ unitSquare := by
    refine ⟨hq.1, ?_⟩
    show (if cellSign σ i (missed P i t) then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
    split
    · exact hq.2
    · constructor <;> linarith [hq.2.1, hq.2.2]
  refine ⟨hq', ?_⟩
  obtain ⟨hz, -⟩ := cellSpace_square_mem hd (missed P i t) hq'
  rw [← (bands ht).turnedRead_middle E ⟨by linarith [hz.1], by linarith [hz.2]⟩,
    ← plan.cellChart_squeezedCells_eq (missed P i t) ho (square_core hq').1]
  rfl

/-- **Beyond the middle heights**: the leg to a face between the sides, read in the system. -/
theorem spaceChart_band {a : Fin (sideSet P i).card × Fin 4}
    (hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = none) {u : ℝ}
    (hu : u < 1) (hb : 1 - band < PatternPlan.shareAt u)
    (hz : bif (spotOf (missed P i a.1) ((missed P i a.1).succAbove a.2)).1 then
        293 / 80 ≤ plan.legZ (missed P i a.1) a.2 u
      else plan.legZ (missed P i a.1) a.2 u ≤ 27 / 80) :
    let k := missed P i a.1
    let T := (squeezedCells plan.isTilt_tiltMap ho).system σ i
    let f := (bands ht).shape.turnedRead E
    let s := spotOf k (k.succAbove a.2)
    f (T.spaceChart a.1 (leg a.2 u)) =
        (1 / 2, (bands ht).endPort s.1 s.2, columnLevel (plan.legZ k a.2 u)) ∧
      (fderiv ℝ (f ∘ T.spaceChart a.1) (leg a.2 u) (legFraming a.2 u)).1 =
        planTurn (plan.endDir s.1) (plan.faceSpread k a.2) / 256 +
          E.ratio s.1 * (planForm (plan.endDir s.1) (plan.faceSpread k a.2) / 32) ∧
      (fderiv ℝ (f ∘ T.spaceChart a.1) (leg a.2 u) (legFraming a.2 u)).2.1 = 0 := by
  intro k T f s
  have hu₀ : 15 / 17 < u := mem_of_band_lt_shareAt hb.le
  have h := turnedRead_band hd.reaching hd.turned (outer_of_mate_eq_none ho hm) hu hb hz
  simp only [f, T, spaceChart_leg (σ := σ) ho a ⟨by linarith, hu.le⟩,
    fderiv_comp_spaceChart (σ := σ) ho _ a ⟨by linarith, hu⟩]
  exact h

/-- Past its cut a leg is beyond the middle heights. -/
theorem past_cut {a : Fin (sideSet P i).card × Fin 4}
    (hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = none) {u : ℝ}
    (hu : plan.cuts P spotOf i a ≤ u) (hu₁ : u ≤ 1) :
    1 - band < PatternPlan.shareAt u ∧
      bif (spotOf (missed P i a.1) ((missed P i a.1).succAbove a.2)).1 then
        293 / 80 ≤ plan.legZ (missed P i a.1) a.2 u
      else plan.legZ (missed P i a.1) a.2 u ≤ 27 / 80 := by
  have hout := outer_of_mate_eq_none ho hm
  obtain ⟨hc₀, -, hb, hord⟩ := legTime_spec hd.coreTilt hd.steep.slow
    (isReached_cutHeight hd.reaching hout).1
  refine ⟨hb.trans_le (strictMono_shareAt.monotone hu), ?_⟩
  have hz := not_lt.1 (mt (hord u ⟨hc₀.1.le.trans hu, hu₁⟩).2 (not_lt.2 hu))
  rw [slotSign_of_outer hd.reaching hout] at hz
  generalize (spotOf (missed P i a.1) ((missed P i a.1).succAbove a.2)).1 = top at hz ⊢
  cases top <;> simp only [outward, cutHeight, cond, Bool.false_eq_true, if_false, if_true]
      at hz ⊢ <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C}
  {obj : Fin (P ×ˢ Pᶜ).card → C} {dir : Fin (P ×ˢ Pᶜ).card → Bool}

/-- **The column of a plan draws each of its sides from the front.**  The only thing left to the
caller is that no leg is seen over the coupon of another cell. -/
theorem isDrawnBy (hreg : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
    (hapart : ∀ k ∈ sideSet P i, ∀ k' ∈ sideSet P i, ∀ (j : Fin 4),
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        ((bands ht).shape.read (plan.cellSpace k (leg j u))).2 =
        ((bands ht).shape.read (plan.cellSpace k' (DualModel.square q))).2 → k = k' ∧ u = 0)
    (hobj : ∀ e, d.obj (FiveCells.outer i e) = obj e)
    (hdir : ∀ e,
      ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (FiveCells.outer i e) = dir e) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
      ((bands ht).shape.turnedRead E) (plan.cuts P spotOf i) d (hd.planBoundary obj dir false)
      (hd.planBoundary obj dir true) := by
  have hc := hd.coreTilt
  have hs := hd.steep.slow
  have hpos := (bands ht).shape.isPositiveMap_turnedRead E
  have cut_mem : ∀ a, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = none →
      plan.cuts P spotOf i a ∈ Ioo (0 : ℝ) 1 :=
    fun a ha =>
    (legTime_spec hc hs (isReached_cutHeight hd.reaching (outer_of_mate_eq_none ho ha)).1).1
  have hendPts : ∀ a, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = none →
      ∃ e, FiveCells.outer i e = a ∧
        ((bands ht).shape.turnedRead E)
            (((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart a.1
              (leg a.2 (plan.cuts P spotOf i a))) =
        (1 / 2, (bands ht).endPort (spotAt P spotOf e).1 (spotAt P spotOf e).2,
          level (spotAt P spotOf e).1) := by
    intro a ha
    obtain ⟨e, rfl⟩ := (FiveCells.mate_eq_none_iff _ σ i a).1 ha
    refine ⟨e, rfl, ?_⟩
    obtain ⟨hb, hz⟩ := past_cut hd ho ha le_rfl (cut_mem _ ha).2.le
    have h := (spaceChart_band hd ho ha (cut_mem _ ha).2 hb hz).1
    rw [h,
      ← hd.reaching.spotAt_eq i e]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show columnLevel _ = _
    rw [cuts, cutTime, (legTime_spec hc hs
      (isReached_cutHeight hd.reaching (outer_of_mate_eq_none ho ha)).1).2.1,
      columnLevel_cutHeight]
  refine
    { regular := hreg
      positive_map := hpos
      cut_mem := cut_mem
      leg_mem := fun c u hu hlt => ?_
      upright := fun t => ?_
      plaque_mem := fun t q hq => ?_
      avoids := fun c u hu hle t q hq e => ?_
      front := fun a s hs' => ?_
      free_end := fun a ha => ?_
      covered := fun top p hp => ?_ }
  · rw [spaceChart_leg ho c hu]
    exact turnedRead_leg_mem_openCube hd.reaching hc hs hd.moderate hd.turned hu
      (legZ_mem_cube hd ho c hu hlt)
  · set k := missed P i t
    have hA : 0 < 3 / 5 * (Real.sqrt 2 / 2) * planForm (plan.across (plan.places.symm k))
        (plan.squareSpread (plan.places.symm k)) / 1600 := by
      have := ht.square_pos (plan.places.symm k)
      positivity
    have hB : 0 < plan.couponRate (plan.places.symm k) *
        (if cellSign σ i k then (1 : ℝ) else -1) := hd.signed i k (missed_mem P i t)
    have key : ∀ q ∈ unitSquare,
        ((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
            ((bands ht).shape.turnedRead E) t q =
        (1 / 2, couponPort (plan := plan) (plan.places.symm k) + 3 / 5 * (Real.sqrt 2 / 2) *
            planForm (plan.across (plan.places.symm k)) (plan.squareSpread (plan.places.symm k)) /
              1600 * (q.1 - 1 / 2),
          2 / 7 * (middleLevel (plan.places.symm k) - 1 / 4) +
            plan.couponRate (plan.places.symm k) * (if cellSign σ i k then (1 : ℝ) else -1) /
              1750 * (q.2 - 1 / 2)) := fun q hq => by
      obtain ⟨hq', e⟩ := readSquare_eq hd ho t hq
      rw [e, read_square ht hc hs k hq']
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only
      split_ifs <;> ring
    have h00 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    have h11 : ((1, 1) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    refine ⟨?_, ?_, fun q hq => ?_⟩
    · rw [key _ h00, key _ h11]
      dsimp only
      linarith
    · rw [key _ h00, key _ h11]
      dsimp only
      linarith
    · rw [key q hq, TetraSystem.drawnPlaque, key _ h00, key _ h11]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · obtain ⟨hq', e⟩ := readSquare_eq hd ho t hq
    obtain ⟨hz, hx⟩ := cellSpace_square_mem hd (missed P i t) hq'
    rw [e, ← (bands ht).turnedRead_middle E ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    exact turnedRead_mem_openCube ht hd.moderate hx hz
  · obtain ⟨hq', e'⟩ := readSquare_eq hd ho t hq
    obtain ⟨hz, -⟩ := cellSpace_square_mem hd (missed P i t) hq'
    rw [e', spaceChart_leg ho c hu] at e
    have hz' : (plan.cellSpace (missed P i c.1) (leg c.2 u)).2.2 =
        (plan.cellSpace (missed P i t)
          (DualModel.square (q.1, if cellSign σ i (missed P i t) then q.2 else 1 - q.2))).2.2 :=
      strictMono_columnLevel.injective (congrArg Prod.snd e :)
    rw [(bands ht).turnedRead_middle E ⟨by linarith [hz.1], by linarith [hz.2]⟩] at e
    obtain ⟨h₁, h₂⟩ := hapart _ (missed_mem P i c.1) _ (missed_mem P i t) c.2 u hu _ hq' e
    exact ⟨(missed P i).injective h₁, h₂⟩
  · refine front_of_legs hreg hpos cut_mem (fun c u hu _ => ?_) (fun a b hab _ => ?_) a hs'
    · rw [fderiv_comp_spaceChart ho _ c hu]
      refine facesViewer_leg ht E hd.viewed hc hs hd.turned.forward hd.turned.port_injective hu
        fun hend => ?_
      obtain ⟨top, n, hspot, hside, -⟩ := exists_spot_of_legZ hd.reaching hc hs
        (Ico_subset_Icc_self hu) (k := missed P i c.1) (j := c.2) fun h => hend
          ⟨by linarith [h.1], by linarith [h.2]⟩
      refine ⟨top, n, hspot, ?_⟩
      simp only [mem_Ioo, not_and_or, not_lt] at hend
      cases top <;> simp only [cond] at hside ⊢ <;> rcases hend with h | h <;> linarith
    · obtain ⟨hne, ha, hb⟩ := FiveCells.partner_places hab
      have hL := hd.reaching.inner _ _ (inner_of_mate_eq_some ho hab)
      rw [ha] at hL
      have hsew : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceSew a b =
          cellSew ((squeezedCells plan.isTilt_tiltMap ho).cell
          (missed P i a.1)) ((squeezedCells plan.isTilt_tiltMap ho).cell (missed P i b.1))
          (TetraSystem.place (missed P i a.1) (missed P i b.1))
          (TetraSystem.place (missed P i b.1) (missed P i a.1)) := by
        rw [← ha, ← hb]
        funext w
        rw [TetraSystem.spaceSew, TetraSystem.sew, cellSew]
        split <;> rfl
      rw [hsew]
      exact facesViewer_sew ht E hd.viewed hd.turned.forward hd.turned.port_injective ho
        (missed_mem P i a.1) (missed_mem P i b.1) hne fun h =>
          absurd ⟨by linarith [hL.1], by linarith [hL.2]⟩ h
  · obtain ⟨e, rfl, hpt⟩ := hendPts a ha
    refine ⟨(spotAt P spotOf e).1,
      ((1 / 2, (bands ht).endPort (spotAt P spotOf e).1 (spotAt P spotOf e).2), (1, 0), obj e,
        dir e == (spotAt P spotOf e).1), ?_, (hobj e).symm, by rw [hdir e], hpt, rfl,
      planTurn (plan.endDir (spotAt P spotOf e).1)
          (plan.faceSpread (missed P i (FiveCells.outer i e).1) (FiveCells.outer i e).2) / 256 +
        E.ratio (spotAt P spotOf e).1 * (planForm (plan.endDir (spotAt P spotOf e).1)
          (plan.faceSpread (missed P i (FiveCells.outer i e).1) (FiveCells.outer i e).2) / 32),
      ?_, ?_⟩
    · cases htop : (spotAt P spotOf e).1 <;> simp only [if_true, if_false,
        Bool.false_eq_true] <;> exact ⟨e, htop, rfl⟩
    · have h := (hd.turned.turned _ _ (outer_of_mate_eq_none ho ha)).1
      rwa [hd.reaching.spotAt_eq i e] at h
    · set k := missed P i (FiveCells.outer i e).1
      set j := (FiveCells.outer i e).2
      obtain ⟨hb, -⟩ := past_cut hd ho ha le_rfl (cut_mem _ ha).2.le
      have hcont : ContinuousAt (plan.legZ k j) (plan.cuts P spotOf i (FiveCells.outer i e)) :=
        (differentiableAt_legZ (plan := plan)
          ⟨(cut_mem _ ha).1.le, (cut_mem _ ha).2⟩).continuousAt
      have hzc : plan.legZ k j (plan.cuts P spotOf i (FiveCells.outer i e)) =
          cutHeight (spotAt P spotOf e).1 := by
        rw [← hd.reaching.spotAt_eq i e]
        exact (legTime_spec hc hs
          (isReached_cutHeight hd.reaching (outer_of_mate_eq_none ho ha)).1).2.1
      have hzev : ∀ᶠ u in 𝓝 (plan.cuts P spotOf i (FiveCells.outer i e)),
          bif (spotAt P spotOf e).1 then
          293 / 80 ≤ plan.legZ k j u else plan.legZ k j u ≤ 27 / 80 := by
        generalize (spotAt P spotOf e).1 = top at hzc ⊢
        cases top <;> simp only [cond, cutHeight] at hzc ⊢
        exacts [hcont.eventually (eventually_le_nhds (by rw [hzc]; norm_num)),
          hcont.eventually (eventually_ge_nhds (by rw [hzc]; norm_num))]
      filter_upwards [hzev, eventually_lt_nhds (cut_mem _ ha).2,
        contDiff_shareAt.continuous.continuousAt.eventually (lt_mem_nhds hb)] with u hzu hu₁ hbu
      rw [← hd.reaching.spotAt_eq i e] at hzu ⊢
      obtain ⟨h₁, h₂, h₃⟩ := spaceChart_band hd ho ha hu₁ hbu hzu
      exact ⟨by rw [h₁], by rw [h₁], h₂, h₃⟩
  · obtain ⟨e, he, rfl⟩ : ∃ e, (spotAt P spotOf e).1 = top ∧
        ((1 / 2, (bands ht).endPort top (spotAt P spotOf e).2), (1, 0), obj e, dir e == top) =
          p := by
      cases top <;> exact hp
    have ha := (FiveCells.mate_eq_none_iff (squeezedCells plan.isTilt_tiltMap ho) σ i
      (FiveCells.outer i e)).2 ⟨e, rfl⟩
    obtain ⟨e', he', hpt⟩ := hendPts _ ha
    obtain rfl := FiveCells.outer_injective i he'
    exact ⟨FiveCells.outer i e', ha, by rw [hpt, he]⟩

omit [Category.{v} C] [MonoidalCategory C] in
/-- **Beyond their cuts the legs of a plan are the ends of its column.** -/
theorem isColumnedBy : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsColumnedBy
    ((bands ht).shape.turnedRead E) (plan.cuts P spotOf i) (plan.fars P spotOf i) := by
  have hc := hd.coreTilt
  have hs := hd.steep.slow
  have times : ∀ a, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = none →
      plan.cuts P spotOf i a ∈ Ioo (0 : ℝ) 1 ∧ plan.fars P spotOf i a ∈ Ioo (0 : ℝ) 1 ∧
      plan.cuts P spotOf i a < plan.fars P spotOf i a := fun a ha => by
    have hout := outer_of_mate_eq_none ho ha
    obtain ⟨h₀, h₁⟩ := isReached_cutHeight hd.reaching hout
    obtain ⟨hc₀, hz₀, -, -⟩ := legTime_spec hc hs h₀
    obtain ⟨hf₀, -, -, hord⟩ := legTime_spec hc hs h₁
    refine ⟨hc₀, hf₀, (hord _ (Ioo_subset_Icc_self hc₀)).2 ?_⟩
    rw [hz₀, slotSign_of_outer hd.reaching hout]
    exact (outward_mul_farHeight_mem _).1
  refine ⟨fun a ha => ⟨(times a ha).2.2, (times a ha).2.1.2⟩, fun a ha u hu => ?_,
    fun a ha top htop => ?_, fun a ha u hu => ?_⟩
  · obtain ⟨hc₀, hf₀, -⟩ := times a ha
    have hu₁ : u < 1 := hu.2.trans_lt hf₀.2
    obtain ⟨hb, hz⟩ := past_cut hd ho ha hu.1 hu₁.le
    obtain ⟨h₁, h₂, h₃⟩ := spaceChart_band hd ho ha hu₁ hb hz
    obtain ⟨hb', hz'⟩ := past_cut hd ho ha le_rfl hc₀.2.le
    obtain ⟨h₁', -, -⟩ := spaceChart_band hd ho ha hc₀.2 hb' hz'
    refine ⟨by rw [h₁, h₁'], by rw [h₁, h₁'], ?_, h₃⟩
    rw [h₂]
    exact (hd.turned.turned _ _ (outer_of_mate_eq_none ho ha)).1
  · obtain ⟨hc₀, hf₀, hlt⟩ := times a ha
    have hout := outer_of_mate_eq_none ho ha
    obtain ⟨r₀, r₁⟩ := isReached_cutHeight hd.reaching hout
    set k := missed P i a.1
    have hlevel : ∀ u ∈ Icc (0 : ℝ) 1, (((bands ht).shape.turnedRead E)
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart a.1
          (leg a.2 u))).2.2 =
        columnLevel (plan.legZ k a.2 u) := fun u hu => by
      rw [spaceChart_leg ho a hu, ColumnShape.turnedRead_height]
      rfl
    have hcut : plan.legZ k a.2 (plan.cuts P spotOf i a) =
        cutHeight (spotOf k (k.succAbove a.2)).1 :=
      (legTime_spec hc hs r₀).2.1
    rw [hlevel _ (Ioo_subset_Icc_self hc₀), hcut, columnLevel_cutHeight] at htop
    obtain rfl : (spotOf k (k.succAbove a.2)).1 = top := by
      generalize (spotOf k (k.succAbove a.2)).1 = b at htop
      cases b <;> cases top <;> simp [level] at htop ⊢
    refine ⟨?_, fun u hu => ?_⟩
    · have hfar : plan.legZ k a.2 (plan.fars P spotOf i a) =
          farHeight (spotOf k (k.succAbove a.2)).1 :=
        (legTime_spec hc hs r₁).2.1
      rw [hlevel _ (Ioo_subset_Icc_self hf₀), hfar]
      exact columnLevel_farHeight _
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hc₀.1.le.trans hu.1, hu.2.trans_lt hf₀.2⟩
    obtain ⟨hb, -⟩ := past_cut hd ho ha hu.1 hu'.2.le
    have hu₀ := mem_of_band_lt_shareAt hb.le
    have hΦ : DifferentiableAt ℝ (((bands ht).shape.turnedRead E) ∘ plan.cellSpace k)
        (leg a.2 u) :=
      (((bands ht).shape.isPositiveMap_turnedRead E).contDiffOn.contDiffAt univ_mem
        |>.differentiableAt (by simp)).comp _
        (differentiableAt_cellSpace (Or.inr (mem_iUnion.2 ⟨a.2, u, hu', rfl⟩)))
    have h₁ := hasFDerivAt_snd.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u
      (TetraSystem.hasDerivAt_leg_image hΦ))
    have h₂ := ((hasDerivAt_columnLevel _).differentiableAt.hasDerivAt).comp u
      (differentiableAt_legZ (plan := plan) (k := k) (j := a.2) hu').hasDerivAt
    rw [fderiv_comp_spaceChart ho _ a hu', show
      (fderiv ℝ (((bands ht).shape.turnedRead E) ∘ plan.cellSpace k) (leg a.2 u)
        (deriv (leg a.2) u)).2.2 = _ from
        h₁.unique h₂, mul_left_comm]
    refine mul_pos (deriv_columnLevel_pos _) ?_
    rw [← slotSign_of_outer hd.reaching hout]
    exact slotSign_mul_deriv_band ⟨by linarith, hu'.2⟩ hb.le
  · obtain ⟨hc₀, hf₀, hlt⟩ := times a ha
    have hout := outer_of_mate_eq_none ho ha
    obtain ⟨-, r₁⟩ := isReached_cutHeight hd.reaching hout
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hf₀.1.le.trans hu.1, hu.2.le⟩
    have hz := not_lt.1 (mt ((legTime_spec hc hs r₁).2.2.2 u hu').2 (not_lt.2 hu.1))
    rw [slotSign_of_outer hd.reaching hout] at hz
    rintro ⟨-, hlow, hhigh⟩
    have e : (((bands ht).shape.turnedRead E)
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart a.1
          (leg a.2 u))).2.2 =
        columnLevel (plan.legZ (missed P i a.1) a.2 u) := by
      rw [spaceChart_leg ho a hu', ColumnShape.turnedRead_height]
      rfl
    rw [e] at hlow hhigh
    have hmono := strictMono_columnLevel.monotone
    have hfar := columnLevel_farHeight (spotOf (missed P i a.1) ((missed P i a.1).succAbove a.2)).1
    generalize (spotOf (missed P i a.1) ((missed P i a.1).succAbove a.2)).1 = b at hz hfar
    cases b <;> simp only [outward, level, Bool.false_eq_true, if_false, if_true] at hz hfar
    · linarith [hmono (show plan.legZ (missed P i a.1) a.2 u ≤ farHeight false by linarith)]
    · linarith [hmono (show farHeight true ≤ plan.legZ (missed P i a.1) a.2 u by linarith)]

end System

end PatternPlan

end DefectTQFT.MoveBall

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltBranches

/-!
# Rows and double points of a drawing with turns

Away from the band of its coupon a branch is vertical over the middle of its face.  In the band
two legs that leave a coupon in one direction keep their order, a turned leg does not meet itself,
and past the middle level a turned leg stands over the middle of its face.  So two points are seen
at one place only where two verticals cross in a gap or where a leg passes the middle of the face
of a turned one.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.tiltEnds`: the plan heights at the ends of a branch.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.isRowOf_tilt`: the rows.
* `DefectTQFT.MoveBall.PatternPlan.legOffset_lt_self`: a turned leg does not meet itself.
* `DefectTQFT.MoveBall.PatternPlan.exists_window_of_same_place_tilt`: the double points.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.MoveBall (Bands EndTurns)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

/-- Two middle levels are half a unit apart. -/
theorem half_le_abs_middleLevel_sub {l l' : Fin 5} (h : l ≠ l') :
    1 / 2 ≤ |middleLevel l - middleLevel l'| := by
  fin_cases l <;> fin_cases l' <;>
    first
      | exact absurd rfl h
      | norm_num [middleLevel]

namespace PatternPlan

open DualModel (leg)

variable {plan : PatternPlan} {k : Fin 5} {j : Fin 4}

/-- Away from the band of its coupon a leg stands over the middle of its face. -/
theorem plane_eq_faceSpot (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (h : 1 / 100 < |plan.legZ k j u - middleLevel (plan.places.symm k)|) :
    ((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) = plan.faceSpot k j :=
  plan.cellSpace_leg_vertical k hc hs j hu h

/-- A leg is no farther along the direction of its band than the farthest middle of a face. -/
theorem abs_legOffset_le (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {M : ℝ}
    (hM : ∀ a, |plan.faceOffset k a| ≤ M) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |plan.legOffset k j u| ≤ M := by
  rcases le_or_gt u (15 / 17) with h | h
  · rw [legOffset_core hc hs ⟨hu.1, h⟩, abs_div, abs_of_pos (show (0 : ℝ) < 50 by norm_num)]
    have := abs_modelOffset_le (plan := plan) (k := k) (leg_mem_solid j hu) hM
    have := (abs_nonneg _).trans (hM j)
    linarith
  · have hu4 : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hu.2⟩
    obtain ⟨c₀, c₁⟩ := shareAt_pos_mem hu4
    obtain ⟨s₀, s₁⟩ := rayShare_mem ⟨c₀.le, c₁⟩
    rw [legOffset_ray hu4, abs_mul, abs_of_nonneg s₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) s₁).trans (hM j)

/-- The turn is short of the last two hundredth of the way. -/
theorem shareAt_turnTime_lt_ray (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (hn : plan.IsTurned k j) : shareAt (plan.turnTime k j) < 199 / 200 := by
  obtain ⟨w, hw, e⟩ := exists_shareAt_eq (c := 199 / 200) ⟨by norm_num, by norm_num⟩
  obtain ⟨v, hv, ev⟩ := exists_shareAt_eq (c := 99 / 100) ⟨by norm_num, by norm_num⟩
  have hA := turnSlope_ge hs hn
  have hfull : ∀ c : ℝ, 99 / 100 ≤ c → plan.turnProfile k c = 1 / 250 - c / 600 := fun c h => by
    rw [turnProfile, Real.smoothSaturation.of_ge (by norm_num [tiltRange])
      (by simp only [tiltRange]; nlinarith)]
    norm_num [tiltRange]
  have hlt : plan.turnTime k j < w := by
    refine turn_lt_of_loopHeight_lt hc hs hn (u := v) (by linarith [hv.1])
      (strictMono_shareAt.le_iff_le.1 (by rw [e, ev]; norm_num)) ?_
    rw [loopHeight_ray hc hn ⟨by linarith [hw.1], hw.2⟩ e.le,
      loopHeight_ray hc hn ⟨by linarith [hv.1], hv.2⟩ (by rw [ev]; norm_num), e, ev,
      hfull _ (by norm_num), hfull _ le_rfl]
    norm_num
  exact e ▸ strictMono_shareAt hlt

/-- **A turned leg does not meet itself**: where its height returns it is farther out. -/
theorem legOffset_lt_self (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hord : plan.IsOrdered)
    (hn : plan.IsTurned k j) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) (plan.turnTime k j))
    (hv : v ∈ Icc (plan.turnTime k j) 1) (hne : u ≠ v)
    (he : plan.legZ k j u = plan.legZ k j v) :
    0 < DualModel.side j * (plan.legOffset k j v - plan.legOffset k j u) := by
  obtain ⟨hτ, -⟩ := turnTime_spec hc hs hn
  have hv4 : v ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith [hτ.1, hv.1], hv.2⟩
  obtain ⟨a, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun a => |plan.faceOffset k a|) Finset.univ_nonempty
  have hout := hord.outside k j hn a
  have hT : 0 < DualModel.side j * plan.faceOffset k j := by
    linarith [abs_nonneg (plan.faceOffset k a)]
  obtain ⟨cv₀, cv₁⟩ := shareAt_pos_mem hv4
  rcases lt_or_ge u (15 / 17) with hu' | hu'
  · have hsh : 3 / 4 ≤ shareAt v := by
      by_contra hlt
      have h := core_height_lt hc hs hn (u := u) ⟨hu.1, hu'⟩
        ⟨by linarith [hτ.1, hv.1], hv.2⟩ (not_le.1 hlt)
      rw [legZ_core hc hs.slow ⟨hu.1, hu'⟩] at he
      rw [legZ_core hc hs.slow ⟨hu.1, hu'⟩, DualModel.height_add_two, ← he] at h
      exact lt_irrefl _ h
    rw [legOffset_ray hv4, legOffset_core hc hs.slow ⟨hu.1, hu'.le⟩]
    have hb := (le_abs_self _).trans (b := |DualModel.side j * plan.modelOffset k (leg j u)|)
      (le_refl _)
    rw [abs_mul, DualModel.abs_side, one_mul] at hb
    have := abs_modelOffset_le (plan := plan) (k := k)
      (leg_mem_solid j ⟨hu.1, hu.2.trans hτ.2.le⟩) fun b => hmax b (Finset.mem_univ b)
    nlinarith [mul_le_mul_of_nonneg_right (hsh.trans (shareAt_le_rayShare cv₁)) hT.le]
  · have hu4 : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hu.2.trans hτ.2.le⟩
    have hlt : u < v := lt_of_le_of_ne (hu.2.trans hv.1) hne
    have hcu : shareAt u < 199 / 200 :=
      (strictMono_shareAt.monotone hu.2).trans_lt (shareAt_turnTime_lt_ray hc hs hn)
    rw [legOffset_ray hv4, legOffset_ray hu4, rayShare_of_le hcu.le]
    have := (strictMono_shareAt hlt).trans_le (shareAt_le_rayShare cv₁)
    nlinarith [mul_pos (sub_pos.2 this) hT]

variable {P : Finset (Fin 5)} (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {σ i : Bool}
  {ht : plan.IsTurning} {E : EndTurns}
  {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}
  (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hrun : IsRunning ho σ i cut)

/-- The plan heights at the first and the last parameter of a branch. -/
def tiltEnds (cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ) :
    TiltIndex ho σ i → ℝ × ℝ :=
  Sum.elim
    (fun c => (plan.legZ (missed P i c.1) c.2 0,
      plan.legZ (missed P i c.1) c.2 (firstEnd ho c cut)))
    fun c => (plan.legZ (missed P i c.1.1) c.1.2 (plan.turnTime (missed P i c.1.1) c.1.2),
      plan.legZ (missed P i c.1.1) c.1.2 (TetraSystem.IsDrawnBy.legEnd (cut := cut) c.1))

include hc hs hrun in
/-- A leg leaves its coupon at the rate of the coupon. -/
theorem legZ_zero (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) :
    plan.legZ (missed P i c.1) c.2 0 = middleLevel (plan.places.symm (missed P i c.1)) +
      outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
        |plan.couponRate (plan.places.symm (missed P i c.1))| / 1000 := by
  rw [legZ_core hc hs.slow ⟨le_rfl, by norm_num⟩, DualModel.height]
  have h := hrun.signed c
  set r := plan.couponRate (plan.places.symm (missed P i c.1))
  set a := outward (DualModel.isUpper c.2)
  set b := outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c)
  have hb : b * b = 1 := by rw [← abs_mul_abs_self, DualModel.abs_outward, one_mul]
  have e : r * a * b = |r| := by
    rw [← abs_of_pos h, abs_mul, abs_mul, DualModel.abs_outward, DualModel.abs_outward]
    ring
  linear_combination b / 1000 * e - r * a / 1000 * hb

include hrun in
/-- The turn of a leg is at its peak, away from its face. -/
theorem legZ_turnTime {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) (u : ℝ) :
    plan.legZ (missed P i c.1) c.2 u = middleLevel (plan.places.symm (missed P i c.1)) +
      outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
        plan.loopHeight (missed P i c.1) c.2 u := by
  rw [loopHeight, (slotSign_eq_outgoing ho hrun c).1 hn, neg_neg, ← mul_assoc,
    ← abs_mul_abs_self, DualModel.abs_outward]
  ring

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)

include hc hs hrun h in
theorem tiltEnds_inl_straight
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : ¬ plan.IsTurned (missed P i c.1) c.2) : tiltEnds ho cut (Sum.inl c) =
      (middleLevel (plan.places.symm (missed P i c.1)) +
        outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
          |plan.couponRate (plan.places.symm (missed P i c.1))| / 1000,
        plan.endLevel P i (missed P i c.1) c.2) := by
  rw [tiltEnds, Sum.elim_inl, legZ_zero ho hc hs hrun, firstEnd_of_straight ho hc hs h hn,
    hrun.reach]

omit h in
include hc hs hrun in
theorem tiltEnds_inl_turned
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) : tiltEnds ho cut (Sum.inl c) =
      (middleLevel (plan.places.symm (missed P i c.1)) +
        outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
          |plan.couponRate (plan.places.symm (missed P i c.1))| / 1000,
        middleLevel (plan.places.symm (missed P i c.1)) +
          outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
            plan.loopHeight (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2)) := by
  rw [tiltEnds, Sum.elim_inl, legZ_zero ho hc hs hrun, firstEnd_of_turned ho hc hs hrun hn,
    legZ_turnTime ho hrun hn]

omit h in
include hrun in
theorem tiltEnds_inr (c : {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4
    // plan.IsTurned (missed P i c.1) c.2}) : tiltEnds ho cut (Sum.inr c) =
      (middleLevel (plan.places.symm (missed P i c.1.1)) +
          outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c.1) *
            plan.loopHeight (missed P i c.1.1) c.1.2 (plan.turnTime (missed P i c.1.1) c.1.2),
        plan.endLevel P i (missed P i c.1.1) c.1.2) := by
  rw [tiltEnds, Sum.elim_inr, legZ_turnTime ho hrun c.2, hrun.reach]

omit h in
include hc hs in
/-- The peak of a loop is next to the middle level. -/
theorem loopHeight_turnTime_le {k : Fin 5} {j : Fin 4} (hn : plan.IsTurned k j) :
    plan.loopHeight k j (plan.turnTime k j) ≤ 1 / 160 := by
  obtain ⟨hτ, -⟩ := turnTime_spec hc hs hn
  refine le_trans ?_ (abs_legZ_sub_le (plan := plan) (k := k) (j := j) hc hs.slow
    (u := plan.turnTime k j) ⟨by linarith [hτ.1], hτ.2⟩
    (by linarith [shareAt_turnTime_lt hc hs hn]))
  refine (le_abs_self _).trans (le_of_eq ?_)
  rw [loopHeight, abs_mul, abs_neg, plan.abs_slotSign, one_mul]

include hc hs hrun h in
/-- Outside the band a leg passes its heights. -/
theorem passes_tilt {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    {u : ℝ} (hu : u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c)
    (hfar : 1 / 50 ≤ |plan.legZ (missed P i c.1) c.2 u -
      middleLevel (plan.places.symm (missed P i c.1))|) :
    plan.Passes P i (missed P i c.1) c.2 (plan.legZ (missed P i c.1) c.2 u) := by
  set k := missed P i c.1
  set j := c.2
  set m := middleLevel (plan.places.symm k)
  obtain ⟨h₀, -⟩ := slotSign_mul_legZ_mem (plan := plan) (k := k) (j := j) hc hs.slow hu.1
  have hfar' : 1 / 50 ≤ |plan.slotSign k j * (plan.legZ k j u - m)| := by
    rw [abs_mul, plan.abs_slotSign, one_mul]
    exact hfar
  refine ⟨(le_abs.1 hfar').resolve_right fun h' => by linarith, ?_⟩
  have hband : 1 - band < shareAt u :=
    (abs_legZ_sub_le_or_band (k := k) (j := j) hc hs.slow hu.1).resolve_left fun h' => by
      linarith
  have hend := hrun.reach c
  rcases (((h.mem_legTimes_iff c).1 hu).2).lt_or_eq with hlt | rfl
  · have := slotSign_mul_legZ_lt (plan := plan) (k := k) (j := j) hband.le hlt
      (h.legEnd_mem c).2.1.2
    rw [hend] at this
    linarith
  · rw [hend]
    simp [k, j]

variable [RightRigidCategory C]

include hc hs hrun h in
/-- The least and greatest height of a branch are those at its ends. -/
theorem bottom_top_tilt (a : TiltIndex ho σ i) :
    (tiltBranch ho hc hs hrun h a).bottom =
        columnLevel (min (tiltEnds ho cut a).1 (tiltEnds ho cut a).2) ∧
      (tiltBranch ho hc hs hrun h a).top =
        columnLevel (max (tiltEnds ho cut a).1 (tiltEnds ho cut a).2) := by
  set β := tiltBranch ho hc hs hrun h a
  have hle : β.bottom ≤ β.top := by
    obtain ⟨h₀, h₁⟩ := β.height_mem (left_mem_Icc.2 β.start_lt_stop.le)
    exact h₀.trans h₁
  have hb := bottom_tiltBranch ho hc hs hrun h a
  have htp := top_tiltBranch ho hc hs hrun h a
  have hu₀ : ∀ c, firstEnd ho c cut ∈ Icc (0 : ℝ) 1 := fun c =>
    ⟨(firstEnd_pos ho hc hs h c).le, (min_le_right _ _).trans (h.legEnd_mem c).2.1.2⟩
  have hu₁ : ∀ c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4,
      TetraSystem.IsDrawnBy.legEnd (cut := cut) c ∈ Icc (0 : ℝ) 1 := fun c => (h.legEnd_mem c).2.1
  have key : (β.bottom = columnLevel (tiltEnds ho cut a).1 ∧
        β.top = columnLevel (tiltEnds ho cut a).2) ∨
      (β.bottom = columnLevel (tiltEnds ho cut a).2 ∧
        β.top = columnLevel (tiltEnds ho cut a).1) := by
    rcases a with c | c
    · simp only [tiltLeg, Sum.elim_inl, id_eq] at hb htp
      cases hb' : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;>
        simp only [hb', Bool.false_eq_true, if_false, if_true,
          legHeight_eq_legZ ho ht E c (hu₀ c),
          legHeight_eq_legZ ho ht E c (left_mem_Icc.2 zero_le_one)] at hb htp
      · exact Or.inr ⟨hb, htp⟩
      · exact Or.inl ⟨hb, htp⟩
    · have hτ : plan.turnTime (missed P i c.1.1) c.1.2 ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨hτ, -⟩ := turnTime_spec hc hs c.2
        exact ⟨by linarith [hτ.1], hτ.2.le⟩
      simp only [tiltLeg, Sum.elim_inr] at hb htp
      cases hb' : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c.1 <;>
        simp only [hb', Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
          legHeight_eq_legZ ho ht E c.1 hτ, legHeight_eq_legZ ho ht E c.1 (hu₁ c.1)] at hb htp
      · exact Or.inl ⟨hb, htp⟩
      · exact Or.inr ⟨hb, htp⟩
  rcases key with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at hle ⊢ <;>
    have hle' := strictMono_columnLevel.le_iff_le.1 hle <;>
    simp [hle']

include hc hs hrun h in
/-- A branch crosses the heights strictly between its ends. -/
theorem crosses_tilt (a : TiltIndex ho σ i) {z : ℝ}
    (hz : z ∈ Ioo (min (tiltEnds ho cut a).1 (tiltEnds ho cut a).2)
      (max (tiltEnds ho cut a).1 (tiltEnds ho cut a).2)) :
    (tiltBranch ho hc hs hrun h a).Crosses (columnLevel z) := by
  obtain ⟨e₁, e₂⟩ := bottom_top_tilt ho hc hs hrun h a
  refine Diagram.Branch.crosses_of_mem _ ?_
  rw [e₁, e₂]
  exact ⟨strictMono_columnLevel hz.1, strictMono_columnLevel hz.2⟩

include hc hs hrun h in
/-- The branch to a face between the sides crosses the height of its cut. -/
theorem crosses_tilt_cut {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c = none) :
    ∃ a : TiltIndex ho σ i, tiltLeg ho a = c ∧
      (a.isLeft ↔ ¬ plan.IsTurned (missed P i c.1) c.2) ∧
      (tiltBranch ho hc hs hrun h a).Crosses
        (columnLevel (plan.endLevel P i (missed P i c.1) c.2)) := by
  have hcut := h.cut_mem c hm
  have hle : TetraSystem.IsDrawnBy.legEnd (cut := cut) c = cut c := by
    simp [TetraSystem.IsDrawnBy.legEnd, hm]
  have e : columnLevel (plan.endLevel P i (missed P i c.1) c.2) =
      ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight
        ((bands ht).shape.turnedRead E) c (cut c) := by
    rw [legHeight_eq_legZ ho ht E c ⟨hcut.1.le, hcut.2.le⟩, ← hle, hrun.reach]
  rw [e]
  by_cases hn : plan.IsTurned (missed P i c.1) c.2
  · have hlt := turnTime_lt_legEnd ho hc hs hrun hn
    refine ⟨Sum.inr ⟨c, hn⟩, rfl, by simp [hn], ?_⟩
    simp only [tiltBranch, Sum.elim_inr]
    unfold secondBranch
    exact h.crosses_legBranch c _ _ _ _ _ _ (by rw [hle] at hlt ⊢; exact ⟨hlt.le, le_rfl⟩) hcut.2
      (outward_mul_deriv_pos_of_turn (ht := ht) (E := E) ho hc hs hrun hn
        ⟨hle ▸ hlt, hcut.2⟩)
  · refine ⟨Sum.inl c, rfl, by simp [hn], ?_⟩
    simp only [tiltBranch, Sum.elim_inl]
    unfold firstBranch
    have hf : firstEnd ho c cut = cut c := (firstEnd_of_straight ho hc hs h hn).trans hle
    exact h.crosses_legBranch c _ _ _ _ _ _ (by rw [hf]; exact ⟨hcut.1.le, le_rfl⟩) hcut.2
      (outward_mul_deriv_pos (ht := ht) (E := E) ho hc hs hrun c ⟨hcut.1.le, hcut.2⟩ hf.ge
        fun e => absurd e hn)

include hc hs hrun h in
/-- A branch stays between the heights of its ends. -/
theorem notMem_tilt (a : TiltIndex ho σ i) {z : ℝ}
    (hz : z < min (tiltEnds ho cut a).1 (tiltEnds ho cut a).2 ∨
      max (tiltEnds ho cut a).1 (tiltEnds ho cut a).2 < z) :
    columnLevel z ∉ Icc (tiltBranch ho hc hs hrun h a).bottom
      (tiltBranch ho hc hs hrun h a).top := by
  obtain ⟨e₁, e₂⟩ := bottom_top_tilt ho hc hs hrun h a
  rw [e₁, e₂]
  rintro ⟨h₀, h₁⟩
  have h₀' := strictMono_columnLevel.le_iff_le.1 h₀
  have h₁' := strictMono_columnLevel.le_iff_le.1 h₁
  rcases hz with hz | hz <;> linarith

variable (hseen : ∀ c, ∀ u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c,
  ((bands ht).shape.turnedRead E (plan.cellSpace (missed P i c.1) (leg c.2 u))).2.1 =
    (bands ht).shape.sidePlace (plan.cellSpace (missed P i c.1) (leg c.2 u)))

omit hc hs hrun h [RightRigidCategory C] in
include hseen in
/-- Two points of legs at one height are seen apart as their pairing with the direction. -/
theorem seen_sub {c c' : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    {u u' : ℝ} (hu : u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c)
    (hu' : u' ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c')
    (hz : plan.legZ (missed P i c.1) c.2 u = plan.legZ (missed P i c'.1) c'.2 u') :
    ((bands ht).shape.turnedRead E (plan.cellSpace (missed P i c.1) (leg c.2 u))).2.1 -
        ((bands ht).shape.turnedRead E (plan.cellSpace (missed P i c'.1) (leg c'.2 u'))).2.1 =
      (bands ht).along (plan.legZ (missed P i c.1) c.2 u)
        (((plan.cellSpace (missed P i c.1) (leg c.2 u)).1,
            (plan.cellSpace (missed P i c.1) (leg c.2 u)).2.1) -
          ((plan.cellSpace (missed P i c'.1) (leg c'.2 u')).1,
            (plan.cellSpace (missed P i c'.1) (leg c'.2 u')).2.1)) / 32 := by
  rw [hseen c u hu, hseen c' u' hu', ← (bands ht).sidePlace_sub]
  simp only [legZ] at hz ⊢
  congr 1
  rw [hz]

include hc hs hrun h hseen in
/-- **The rows**: the branches that reach a height, ordered along the direction there. -/
theorem isRowOf_tilt {z : ℝ} (hz : z ∈ Icc (1 / 4 : ℝ) (15 / 4)) {n : ℕ}
    (e : Fin n → TiltIndex ho σ i)
    (hcross : ∀ a, (tiltBranch ho hc hs hrun h (e a)).Crosses (columnLevel z))
    (hoff : ∀ b, b ∉ range e → columnLevel z ∉ Icc (tiltBranch ho hc hs hrun h b).bottom
      (tiltBranch ho hc hs hrun h b).top)
    (hlr : ∀ a a', a < a' → ∀ u ∈ tiltTimes ho cut (e a), ∀ u' ∈ tiltTimes ho cut (e a'),
      plan.legZ (missed P i (tiltLeg ho (e a)).1) (tiltLeg ho (e a)).2 u = z →
      plan.legZ (missed P i (tiltLeg ho (e a')).1) (tiltLeg ho (e a')).2 u' = z →
      (bands ht).along z
        (((plan.cellSpace (missed P i (tiltLeg ho (e a)).1) (leg (tiltLeg ho (e a)).2 u)).1,
            (plan.cellSpace (missed P i (tiltLeg ho (e a)).1) (leg (tiltLeg ho (e a)).2 u)).2.1) -
          ((plan.cellSpace (missed P i (tiltLeg ho (e a')).1) (leg (tiltLeg ho (e a')).2 u')).1,
            (plan.cellSpace (missed P i (tiltLeg ho (e a')).1)
              (leg (tiltLeg ho (e a')).2 u')).2.1)) < 0) :
    h.drawing.IsRowOf (columnLevel z) (tiltBranch ho hc hs hrun h ∘ e) := by
  refine (isCoveredBy_tiltBranch ho hc hs hrun h).isRowOf
    ⟨columnLevel_floor.symm.trans_le (strictMono_columnLevel.monotone hz.1),
      (strictMono_columnLevel.monotone hz.2).trans_eq columnLevel_roof⟩ e hcross hoff
    fun a a' haa s hs' s' hs'' hzs hzs' => ?_
  obtain ⟨u, hu, -, hpt⟩ := exists_point_tiltBranch ho hc hs hrun h (e a) hs'
  obtain ⟨u', hu', -, hpt'⟩ := exists_point_tiltBranch ho hc hs hrun h (e a') hs''
  simp only [Diagram.Branch.height] at hzs hzs'
  rw [hpt] at hzs ⊢
  rw [hpt'] at hzs' ⊢
  have hz₁ : plan.legZ (missed P i (tiltLeg ho (e a)).1) (tiltLeg ho (e a)).2 u = z :=
    strictMono_columnLevel.injective hzs
  have hz₂ : plan.legZ (missed P i (tiltLeg ho (e a')).1) (tiltLeg ho (e a')).2 u' = z :=
    strictMono_columnLevel.injective hzs'
  have := seen_sub ho hseen (tiltTimes_subset ho hc hs h _ hu) (tiltTimes_subset ho hc hs h _ hu')
    (hz₁.trans hz₂.symm)
  have hneg := hlr a a' haa u hu u' hu' hz₁ hz₂
  rw [← hz₁] at hneg
  linarith

omit h [RightRigidCategory C] in
include hc hs hrun in
/-- **Near its coupon a leg meets only where it passes the middle of a turned face.** -/
theorem eq_or_offset_eq (hord : plan.IsOrdered)
    {c c' : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4} (he : c.1 = c'.1)
    {u u' : ℝ} (hu : u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c)
    (hu' : u' ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c')
    (hz : plan.legZ (missed P i c.1) c.2 u = plan.legZ (missed P i c'.1) c'.2 u')
    (hX : plan.legOffset (missed P i c.1) c.2 u = plan.legOffset (missed P i c'.1) c'.2 u') :
    (c = c' ∧ u = u') ∨
      ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c ≠
          ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c' ∧
        (0 ≤ outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
            (plan.legZ (missed P i c.1) c.2 u - middleLevel (plan.places.symm (missed P i c.1))) →
          plan.IsTurned (missed P i c'.1) c'.2 ∧
            plan.legOffset (missed P i c.1) c.2 u = plan.faceOffset (missed P i c'.1) c'.2) := by
  obtain ⟨t, j⟩ := c
  obtain ⟨t', j'⟩ := c'
  obtain rfl : t = t' := he
  set k := missed P i t with hk
  by_cases hj : j = j'
  · subst hj
    refine Or.inl ⟨rfl, by_contra fun hne => ?_⟩
    by_cases hn : plan.IsTurned k j
    · have key : ∀ u u', u ∈ Icc (0 : ℝ) (plan.turnTime k j) → u' ∈ Icc (plan.turnTime k j) 1 →
          u ≠ u' → plan.legZ k j u = plan.legZ k j u' →
            plan.legOffset k j u ≠ plan.legOffset k j u' := fun u u' h₁ h₂ h₃ h₄ h₅ => by
        have := legOffset_lt_self hc hs hord hn h₁ h₂ h₃ h₄
        rw [h₅, sub_self, mul_zero] at this
        exact lt_irrefl _ this
      have hloop : plan.loopHeight k j u = plan.loopHeight k j u' := by
        simp only [loopHeight, hz]
      rcases le_total u (plan.turnTime k j) with h₁ | h₁ <;>
        rcases le_total u' (plan.turnTime k j) with h₂ | h₂
      · exact hne ((strictMonoOn_loopHeight hc hs hn).injOn ⟨hu.1.1, h₁⟩ ⟨hu'.1.1, h₂⟩ hloop)
      · exact key u u' ⟨hu.1.1, h₁⟩ ⟨h₂, hu'.1.2⟩ hne hz hX
      · exact key u' u ⟨hu'.1.1, h₂⟩ ⟨h₁, hu.1.2⟩ (Ne.symm hne) hz.symm hX.symm
      · exact hne ((strictAntiOn_loopHeight hc hs hn).injOn ⟨h₁, hu.1.2⟩ ⟨h₂, hu'.1.2⟩ hloop)
    · exact hne ((strictMonoOn_legZ hc hs hn).injOn hu.1 hu'.1
        (congrArg (plan.slotSign k j * ·) hz))
  by_cases hout : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j) =
      ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j')
  · exfalso
    have hup : j = j' + 2 := by
      revert hj hout
      simp only [TetraSystem.outgoing]
      cases ((squeezedCells plan.isTilt_tiltMap ho).system σ i).positive t <;>
        fin_cases j <;> fin_cases j' <;> simp [DualModel.isUpper]
    subst hup
    have := legOffset_lt hc hs hord hu.1 hu'.1 hz
    rw [hX, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  refine Or.inr ⟨hout, fun hz0 => ?_⟩
  have hopp : outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j')) =
      -outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j)) := by
    revert hout
    cases ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j) <;>
      cases ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j') <;>
      simp [outward]
  obtain ⟨e₁, e₀⟩ := slotSign_eq_outgoing ho hrun (t, j')
  by_cases hn : plan.IsTurned k j'
  · refine ⟨hn, hX.trans ?_⟩
    have hsl : plan.slotSign k j' =
        outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j)) := by
      rw [show plan.slotSign k j' = _ from e₁ hn, hopp, neg_neg]
    refine legOffset_eq_faceOffset hc hs hn hu'.1 ?_
    rw [hsl]
    exact hz ▸ hz0
  · exfalso
    have hpos := slotSign_mul_legZ_pos hc hs hn hu'.1
    rw [show plan.slotSign k j' = _ from e₀ hn, hopp, ← hz] at hpos
    linarith

include hc hs hrun h hseen in
/-- **The double points**: two verticals where their pairings with the direction agree, or a leg
over the middle of the face of a turned leg of its coupon. -/
theorem exists_window_of_same_place_tilt (hord : plan.IsOrdered) (hap : plan.IsApart P i)
    {W : Finset (ℝ × ℝ)}
    (hgap : ∀ c c' : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4,
      plan.faceSpot (missed P i c.1) c.2 ≠ plan.faceSpot (missed P i c'.1) c'.2 →
      ∀ z, plan.Passes P i (missed P i c.1) c.2 z → plan.Passes P i (missed P i c'.1) c'.2 z →
      (bands ht).along z (plan.faceSpot (missed P i c.1) c.2 -
        plan.faceSpot (missed P i c'.1) c'.2) = 0 →
      ∃ w ∈ W, columnLevel z ∈ Ioo w.1 w.2)
    (hnear : ∀ c c' : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4,
      c.1 = c'.1 → ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c ≠
        ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c' →
      plan.IsTurned (missed P i c'.1) c'.2 →
      ∀ u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c,
        |plan.legZ (missed P i c.1) c.2 u - middleLevel (plan.places.symm (missed P i c.1))| <
          1 / 50 →
        0 ≤ outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
          (plan.legZ (missed P i c.1) c.2 u - middleLevel (plan.places.symm (missed P i c.1))) →
        plan.legOffset (missed P i c.1) c.2 u = plan.faceOffset (missed P i c'.1) c'.2 →
        ∃ w ∈ W, columnLevel (plan.legZ (missed P i c.1) c.2 u) ∈ Ioo w.1 w.2)
    (r r' : Fin h.drawing.graph.ribbons) (s : ℝ) (hs₀ : s ∈ Icc (0 : ℝ) 1) (s' : ℝ)
    (hs₁ : s' ∈ Icc (0 : ℝ) 1) (he : (h.drawing.strand r s).2 = (h.drawing.strand r' s').2)
    (hne : (r, s) ≠ (r', s')) : ∃ w ∈ W, (h.drawing.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  obtain ⟨c, u, hu, hle, hpt, -, -⟩ := h.exists_point r hs₀
  obtain ⟨c', u', hu', hle', hpt', -, -⟩ := h.exists_point r' hs₁
  change h.strand r s = _ at hpt
  change (h.strand r s).2 = (h.strand r' s').2 at he
  have hmu := plan.cellChart_squeezedCells_eq (missed P i c.1) ho (leg_mem_solid c.2 hu)
  have hmu' := plan.cellChart_squeezedCells_eq (missed P i c'.1) ho (leg_mem_solid c'.2 hu')
  have hx : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart c.1 (leg c.2 u) =
      plan.cellSpace (missed P i c.1) (leg c.2 u) := hmu
  have hx' : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart c'.1 (leg c'.2 u') =
      plan.cellSpace (missed P i c'.1) (leg c'.2 u') := hmu'
  rw [hx] at hpt
  rw [hx'] at hpt'
  rw [hpt, hpt'] at he
  have hz : plan.legZ (missed P i c.1) c.2 u = plan.legZ (missed P i c'.1) c'.2 u' :=
    strictMono_columnLevel.injective (congrArg Prod.snd he)
  have hpair := seen_sub ho hseen (c := c) (c' := c') ⟨hu, hle⟩ ⟨hu', hle'⟩ hz
  rw [show (_ : ℝ × ℝ × ℝ).2.1 = _ from congrArg Prod.fst he, sub_self] at hpair
  have halong := (div_eq_zero_iff.1 hpair.symm).resolve_right (by norm_num)
  have hdone : plan.cellSpace (missed P i c.1) (leg c.2 u) =
      plan.cellSpace (missed P i c'.1) (leg c'.2 u') → False := fun e => hne (by
    obtain ⟨hr', hs'' | ⟨hann, -⟩⟩ := h.drawing.strand_injective r r' s s' hs₀ hs₁
      (hpt.trans ((congrArg _ e).trans hpt'.symm))
    · exact Prod.ext hr' hs''
    · simp [TetraSystem.IsDrawnBy.drawing, TetraSystem.dualGraph] at hann)
  suffices hwin : ∃ w ∈ W, columnLevel (plan.legZ (missed P i c.1) c.2 u) ∈ Ioo w.1 w.2 by
    obtain ⟨w, hw, hmem⟩ := hwin
    refine ⟨w, hw, ?_⟩
    show (h.strand r s).2.2 ∈ _
    rw [hpt]
    exact hmem
  -- at a middle level the pairing is that of the offsets
  have hband : ∀ {l}, |plan.legZ (missed P i c.1) c.2 u - middleLevel l| < 1 / 50 →
      planForm (plan.across l) ((plan.cellSpace (missed P i c.1) (leg c.2 u)).1 - (place l 0).1,
        (plan.cellSpace (missed P i c.1) (leg c.2 u)).2.1 - (place l 0).2) =
      planForm (plan.across l) ((plan.cellSpace (missed P i c'.1) (leg c'.2 u')).1 - (place l 0).1,
        (plan.cellSpace (missed P i c'.1) (leg c'.2 u')).2.1 - (place l 0).2) := fun {l} hl => by
    have hd : (bands ht).dirAt (plan.legZ (missed P i c.1) c.2 u) = plan.across l := by
      rw [(bands ht).dirAt_band (k := bandPos.symm l)
        (by rw [bandHeight_symm]; exact hl.le.trans (by norm_num))]
      simp [bands]
    simp only [Bands.along, hd, planForm, Prod.fst_sub, Prod.snd_sub] at halong ⊢
    linarith
  have hmix : ∀ (c c' : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
      (u u' : ℝ), c.1 ≠ c'.1 → u ∈ Icc (0 : ℝ) 1 →
      u' ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c' →
      plan.legZ (missed P i c.1) c.2 u = plan.legZ (missed P i c'.1) c'.2 u' →
      |plan.legZ (missed P i c.1) c.2 u - middleLevel (plan.places.symm (missed P i c.1))| <
        1 / 50 →
      plan.legOffset (missed P i c.1) c.2 u =
        planForm (plan.across (plan.places.symm (missed P i c.1)))
          (((plan.cellSpace (missed P i c'.1) (leg c'.2 u')).1,
              (plan.cellSpace (missed P i c'.1) (leg c'.2 u')).2.1) -
            place (plan.places.symm (missed P i c.1)) 0) → False := by
    intro c c' u u' ht' hu hu' hz hn hX
    have hk : missed P i c.1 ≠ missed P i c'.1 := (missed P i).injective.ne ht'
    have hgap := half_le_abs_middleLevel_sub (plan.places.symm.injective.ne hk)
    have hfar : 1 / 50 ≤ |plan.legZ (missed P i c'.1) c'.2 u' -
        middleLevel (plan.places.symm (missed P i c'.1))| := by
      rw [← hz]
      have h₂ := abs_sub_le (middleLevel (plan.places.symm (missed P i c.1)))
        (plan.legZ (missed P i c.1) c.2 u) (middleLevel (plan.places.symm (missed P i c'.1)))
      rw [abs_sub_comm (middleLevel _) (plan.legZ (missed P i c.1) c.2 u)] at h₂
      linarith
    obtain ⟨p₀, p₁⟩ := passes_tilt ho hc hs hrun h hu' hfar
    rw [plane_eq_faceSpot hc hs.slow hu'.1 (lt_of_lt_of_le (by norm_num) hfar)] at hX
    obtain ⟨a, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun a => |plan.faceOffset (missed P i c.1) a|) Finset.univ_nonempty
    have hb := abs_legOffset_le (plan := plan) (k := missed P i c.1) (j := c.2) hc hs.slow
      (fun b => hmax b (Finset.mem_univ b)) hu
    have key := hap.band _ (missed_mem P i c.1) _ (missed_mem P i c'.1) hk a c'.2
    rw [hz] at hn
    obtain ⟨n₀, n₁⟩ := abs_lt.1 hn
    have hlt := key (by
        rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i c'.1) c'.2) with e | e <;>
          rw [e] at p₀ p₁ ⊢ <;> linarith) (by
        rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i c'.1) c'.2) with e | e <;>
          rw [e] at p₀ p₁ ⊢ <;> linarith)
    rw [← hX] at hlt
    exact absurd hlt (not_lt.2 hb)
  by_cases hn : |plan.legZ (missed P i c.1) c.2 u -
      middleLevel (plan.places.symm (missed P i c.1))| < 1 / 50
  · have hX := hband hn
    by_cases ht' : c.1 = c'.1
    · have hk : missed P i c.1 = missed P i c'.1 := congrArg _ ht'
      have hX' : plan.legOffset (missed P i c.1) c.2 u =
          plan.legOffset (missed P i c'.1) c'.2 u' := by
        rw [legOffset, legOffset, ← hk]
        rw [← hk] at hX
        exact hX
      rcases eq_or_offset_eq ho hc hs hrun hord ht' ⟨hu, hle⟩ ⟨hu', hle'⟩ hz hX' with
        ⟨rfl, rfl⟩ | ⟨hout, hpass⟩
      · exact (hdone rfl).elim
      rcases le_total 0 (outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) *
          (plan.legZ (missed P i c.1) c.2 u -
            middleLevel (plan.places.symm (missed P i c.1)))) with hz0 | hz0
      · exact hnear c c' ht' hout (hpass hz0).1 u ⟨hu, hle⟩ hn hz0 (hpass hz0).2
      rw [hz] at hz0 hn ⊢
      rw [hk] at hn hz0
      have hz1 : 0 ≤ outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c') *
          (plan.legZ (missed P i c'.1) c'.2 u' -
            middleLevel (plan.places.symm (missed P i c'.1))) := by
        revert hout hz0
        cases ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;>
          cases ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c' <;>
          simp [outward]
      rcases eq_or_offset_eq ho hc hs hrun hord ht'.symm ⟨hu', hle'⟩ ⟨hu, hle⟩ hz.symm
          hX'.symm with ⟨rfl, rfl⟩ | ⟨hout', hpass'⟩
      · exact absurd rfl hout
      exact hnear c' c ht'.symm hout' (hpass' hz1).1 u' ⟨hu', hle'⟩ hn hz1 (hpass' hz1).2
    · exact (hmix c c' u u' ht' hu ⟨hu', hle'⟩ hz hn hX).elim
  by_cases hn' : |plan.legZ (missed P i c'.1) c'.2 u' -
      middleLevel (plan.places.symm (missed P i c'.1))| < 1 / 50
  · have ht' : c'.1 ≠ c.1 := fun e => hn (by rw [hz, ← e]; exact hn')
    refine (hmix c' c u' u ht' hu' ⟨hu, hle⟩ hz.symm hn' ?_).elim
    exact (hband (hz ▸ hn')).symm
  have e := plane_eq_faceSpot (plan := plan) (k := missed P i c.1) (j := c.2) hc hs.slow hu
    (lt_of_lt_of_le (by norm_num) (not_lt.1 hn))
  have e' := plane_eq_faceSpot (plan := plan) (k := missed P i c'.1) (j := c'.2) hc hs.slow hu'
    (lt_of_lt_of_le (by norm_num) (not_lt.1 hn'))
  by_cases hspot : plan.faceSpot (missed P i c.1) c.2 = plan.faceSpot (missed P i c'.1) c'.2
  · exact (hdone (Prod.ext (congrArg Prod.fst (e.trans (hspot.trans e'.symm)) :)
      (Prod.ext (congrArg Prod.snd (e.trans (hspot.trans e'.symm)) :) hz))).elim
  rw [e, e'] at halong
  exact hgap c c' hspot _ (passes_tilt ho hc hs hrun h ⟨hu, hle⟩ (not_lt.1 hn))
    (hz ▸ passes_tilt ho hc hs hrun h ⟨hu', hle'⟩ (not_lt.1 hn')) halong

end Drawing

/-- **Up to its cut a leg is seen at its place in the column.** -/
theorem seen_cuts {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}
    (hd : plan.IsDrawable P spotOf σ ht E) :
    ∀ c, ∀ u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes
      (plan.cuts P spotOf i) c,
      ((bands ht).shape.turnedRead E (plan.cellSpace (missed P i c.1) (leg c.2 u))).2.1 =
        (bands ht).shape.sidePlace (plan.cellSpace (missed P i c.1) (leg c.2 u)) := by
  intro c u hu
  set x := plan.cellSpace (missed P i c.1) (leg c.2 u) with hxdef
  by_cases hmid : x.2.2 ∈ Icc (17 / 40 : ℝ) (143 / 40)
  · rw [(bands ht).turnedRead_middle E hmid]
    rfl
  obtain ⟨top, n, -, hside, hplane⟩ := exists_spot_of_legZ hd.reaching hd.coreTilt hd.steep.slow
    hu.1 (k := missed P i c.1) (j := c.2) fun h => hmid
      ⟨le_of_lt (lt_trans (by norm_num) h.1), le_of_lt (lt_trans h.2 (by norm_num))⟩
  have hX : x = (((bands ht).spot top n).1, ((bands ht).spot top n).2, x.2.2) :=
    Prod.ext (congrArg Prod.fst hplane :) (Prod.ext (congrArg Prod.snd hplane :) rfl)
  have hend : bif top then 357 / 100 ≤ x.2.2 else x.2.2 ≤ 43 / 100 := by
    simp only [mem_Icc, not_and_or, not_le] at hmid
    change bif top then _ ≤ x.2.2 else x.2.2 ≤ _ at hside
    cases top <;> simp only [cond] at hside ⊢ <;> rcases hmid with h | h <;> linarith
  rw [hX, (bands ht).sidePlace_end hend n,
    ((bands ht).turnedRead_end E (hd.turned.port_injective top) (hd.turned.root_eq top)
      (hd.turned.ratio_ne top) n hend).1]

end PatternPlan

end DefectTQFT.MoveBall

end

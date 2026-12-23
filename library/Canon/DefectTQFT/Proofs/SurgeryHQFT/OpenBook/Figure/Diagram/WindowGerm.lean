/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowBand

/-!
# The germ of a window

In the band of heights of a window the ribbons of a diagram that shows the pieces of the moved
straight picture are the four legs of the spider and, away from them, spectators.  Each leg is a
tiny core from its coupon and then a staged line, as far as beyond the edge of the stages.  So
they are a germ of staged legs between spectators, and the coupon is seen over no other piece.

## Main definitions

* `Cell.windowGerm`: the germ.

## Main results

* `Cell.windowGerm_couponEnd`: its ends at the coupon.
* `Cell.windowGerm_time_mem`: its branches are on the pieces of the legs.
* `Cell.window_avoids`: the coupon is seen over no other piece.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (staged stage state legHeight IsStagedRatio)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary leg height isUpper square)
open Coordinates (screen straightScale)
open MoveBall (solid squeezeTo)

universe v u

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} {hr : Schedule W T l} {k : Fin l.length} {μ : Fin 4 → ℝ}
  {B : Coordinates.SpiderMove} {up : Fin 4 → Fin 3 → Bool} {right : Fin 4 → Fin 2 → Bool}
  {margin : ℝ} {low high : Fin 4 → ℝ} {small K : ℝ} {turnTime : Fin 4 → ℕ → ℝ} {b : ℝ}
  {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {η δ ε : ℝ} {φ : ℝ × ℝ → ℝ} {L : Fin 4 → ℝ} {j : Fin 4}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A A' : Boundary C} {D : Diagram A A'} {P : Type*} {curve : P → ℝ → ℝ × ℝ × ℝ}
  (Q : D.ShowsPieces curve) {leg : Fin 4 → P}

/-! ### The germ -/

section Germ

variable {place : P → ℝ} (hB : IsWindowMove hr k μ B)
  (hW : IsShownWindow hr k B S η δ ε φ L fun j => curve (leg j))
  (hT : IsWindowStaged l[k.1].order B up right margin low high small K turnTime b)
  (hP : IsBesideWindow n ε B K (windowReach l[k.1].order B K b) curve leg place)

/-- The time along a piece of a share of the straight stretch. -/
def shareTime : ℝ → ℝ :=
  (exists_shareTime hB.factor_mem).choose

theorem shareTime_squeezedShare {t : ℝ} (ht : t ∈ Icc (12 / 17 : ℝ) 1) :
    shareTime hB (squeezedShare B.factor t) = t :=
  (exists_shareTime hB.factor_mem).choose_spec.2.2 t ht

include hT in
theorem shareTime_mem {s : ℝ} (hs : s ∈ Icc (B.factor * (3 / 4)) (windowStop B K)) :
    shareTime hB s ∈ Icc (12 / 17 : ℝ) (16 / 17) ∧
      squeezedShare B.factor (shareTime hB s) = s := by
  obtain ⟨t, ht, rfl⟩ := hT.exists_ray hB hs
  rw [shareTime_squeezedShare hB ⟨ht.1, ht.2.trans (by norm_num)⟩]
  exact ⟨ht, rfl⟩

include hB hW hT in
/-- The straight stretch by its share. -/
theorem strand_ray {s : ℝ} (hs : s ∈ Icc (B.factor * (3 / 4)) (windowStop B K)) :
    D.strand (Q.ribbon (leg j)) (Q.time (leg j) (shareTime hB s)) =
      ((screen n ε B.origin).1 + straightScale n *
          (s * (windowLine l[k.1].order B j).1 + B.shift.1) +
        φ ((windowCentre n ε B).1 + (windowScale n ε).1 *
            (staged B.forms B.ratio B.range 1 (s • windowLine l[k.1].order B j)).2.1,
          (windowCentre n ε B).2 + (windowScale n ε).2 *
            (staged B.forms B.ratio B.range 1 (s • windowLine l[k.1].order B j)).2.2),
      (windowCentre n ε B).1 + (windowScale n ε).1 *
        (staged B.forms B.ratio B.range 1 (s • windowLine l[k.1].order B j)).2.1,
      (windowCentre n ε B).2 + (windowScale n ε).2 *
        (staged B.forms B.ratio B.range 1 (s • windowLine l[k.1].order B j)).2.2) := by
  obtain ⟨ht, he⟩ := shareTime_mem hB hT hs
  refine (Q.strand_eq (leg j) _ ⟨le_trans (by norm_num) ht.1,
    ht.2.trans (by norm_num)⟩).trans ((hW.ray_eq hB hT ht (he.trans_le hs.2)).trans ?_)
  rw [he]

/-- The legs of a window as legs along staged lines. -/
def windowLegs : D.StagedLegs where
  forms := B.forms
  ratio := B.ratio
  range := B.range
  line := windowLine l[k.1].order B
  start := B.factor * (3 / 4)
  stop _ := windowStop B K
  scale := windowScale n ε
  centre := windowCentre n ε B
  leg j :=
    { ribbon := Q.ribbon (leg j)
      time := fun s => Q.time (leg j) (shareTime hB s)
      forward := Q.forward (leg j)
      scale := windowScale n ε
      centre := windowCentre n ε B
      scale_pos := windowScale_pos hW.eps_lt
      contDiff := (Q.contDiff_time (leg j)).comp (exists_shareTime hB.factor_mem).choose_spec.1
      contDiff_curve := ScreenShear.contDiff_legHeight
      time_mem := fun s hs => Q.time_mem (leg j) _
        ⟨le_trans (by norm_num) (shareTime_mem hB hT hs).1.1,
          (shareTime_mem hB hT hs).1.2.trans (by norm_num)⟩
      deriv_time := fun s _ => by
        obtain ⟨hτ, hτ', -⟩ := (exists_shareTime hB.factor_mem).choose_spec
        have h : HasDerivAt (fun s => Q.time (leg j) (shareTime hB s))
            (Q.rate (leg j) * deriv (shareTime hB) s) s :=
          (Q.hasDerivAt_time (leg j) _).comp s (hτ.differentiable (by simp) s).hasDerivAt
        rw [h.deriv, ← mul_assoc]
        exact mul_pos (Q.rate_pos _) (hτ' s)
      strand_time := fun s hs => congrArg Prod.snd (strand_ray Q hB hW hT hs) }
  scale_leg _ := rfl
  centre_leg _ := rfl
  up := up
  up_spec := hT.up_spec
  margin := margin
  low := low
  high := high
  turnTime := turnTime
  pass := hT.ratio.pass
  margin_pos := zero_lt_one.trans_le hT.one_le_margin
  low_pos := hT.low_pos
  start_nonneg := mul_nonneg hB.factor_mem.1.le (by norm_num)
  start_lt j := hT.ratio.start_lt j _ hT.start_le
  lt_stop j := hT.ratio.lt_stop j _ (hT.edge_lt hB j)
  core j := (Q.follows (hW.contDiff j)).branch (show (0 : ℝ) < 12 / 17 by norm_num)
    (Icc_subset_Icc le_rfl (by norm_num)) (up j 0)
    fun _ hu => hW.deriv_core hB hT (Ioo_subset_Icc_self hu)
  core_ribbon _ := rfl
  core_up _ := rfl
  core_end j := by
    have e : shareTime hB (B.factor * (3 / 4)) = 12 / 17 := by
      rw [← squeezedShare_middle, shareTime_squeezedShare hB ⟨le_rfl, by norm_num⟩]
    simp only [Diagram.FollowsCurve.branch, Diagram.ShowsPieces.follows, e]
    rcases Bool.eq_false_or_eq_true (Q.forward (leg j)) with h | h <;> simp [h]

/-- The times of the core of a leg. -/
theorem mem_windowCore {t : ℝ} :
    t ∈ Icc ((windowLegs Q hB hW hT).core j).start ((windowLegs Q hB hW hT).core j).stop ↔
      ∃ u ∈ Icc (0 : ℝ) (12 / 17), Q.time (leg j) u = t := by
  simp only [windowLegs, Diagram.FollowsCurve.mem_branch_iff]
  rfl

/-- The legs of a window with their places. -/
def windowPlaces : D.StagedPlaces where
  toStagedLegs := windowLegs Q hB hW hT
  edge := K * B.range
  right := right
  right_spec := hT.right_spec
  one_le_margin := hT.one_le_margin
  range_le_edge := hT.ratio.range_le_edge
  high_le_edge := hT.ratio.high_le_edge
  edge_lt j := hT.edge_lt hB j
  core_small j t ht := by
    obtain ⟨u, hu, rfl⟩ := (mem_windowCore Q hB hW hT).1 ht
    show |(D.strand (Q.ribbon (leg j)) (Q.time (leg j) u)).2.2 - _| < _
    rw [show D.strand (Q.ribbon (leg j)) (Q.time (leg j) u) = curve (leg j) u from
      Q.strand_eq _ u ⟨hu.1, hu.2.trans (by norm_num)⟩]
    exact (hW.core_near hB hT hu).2.trans_le
      (mul_le_mul_of_nonneg_left hT.inner_le (windowScale_pos hW.eps_lt).2.le)
  apart := hT.ratio.apart
  nested := hT.ratio.nested

theorem windowPlaces_band :
    Icc ((windowPlaces Q hB hW hT).rowHeight false 0) ((windowPlaces Q hB hW hT).rowHeight true 0) =
      windowBand n ε B K := by
  rw [windowBand, sub_eq_add_neg, ← mul_neg]
  simp [Diagram.StagedPlaces.rowHeight, Diagram.StagedPlaces.levelHeight,
    Diagram.StagedPlaces.level, windowPlaces, windowLegs, outward]

variable [Finite P]

include hP in
/-- The spectators of a window. -/
theorem exists_windowSpectators :
    ∃ Ls Rs : List D.Branch,
      (∀ β ∈ Ls ++ Rs, β.bottom < (windowPlaces Q hB hW hT).rowHeight false 0 ∧
        (windowPlaces Q hB hW hT).rowHeight true 0 < β.top) ∧
      (Ls ++ Rs).Pairwise (Diagram.Branch.LeftOn (windowBand n ε B K)) ∧
      (∀ β ∈ Ls, ∀ t ∈ Icc β.start β.stop, β.height t ∈ windowBand n ε B K →
        (D.strand β.ribbon t).2.1 < (windowCentre n ε B).1 -
          (windowScale n ε).1 * windowReach l[k.1].order B K b) ∧
      (∀ β ∈ Rs, ∀ t ∈ Icc β.start β.stop, β.height t ∈ windowBand n ε B K →
        (windowCentre n ε B).1 + (windowScale n ε).1 * windowReach l[k.1].order B K b <
          (D.strand β.ribbon t).2.1) ∧
      ∀ p ∉ range leg, ∀ t ∈ Icc (0 : ℝ) 1, (curve p t).2.2 ∈ windowBand n ε B K →
        ∃ β ∈ Ls ++ Rs, β.ribbon = Q.ribbon p ∧ Q.time p t ∈ Icc β.start β.stop := by
  have hle : (windowPlaces Q hB hW hT).rowHeight false 0 ≤
      (windowPlaces Q hB hW hT).rowHeight true 0 := by
    have h := mul_pos (windowScale_pos (n := n) hW.eps_lt).2
      (mul_pos (zero_lt_one.trans_le (hT.one_le_edge hB.range_pos)) hB.range_pos)
    simp only [Diagram.StagedPlaces.rowHeight, Diagram.StagedPlaces.levelHeight,
      Diagram.StagedPlaces.level, windowPlaces, windowLegs, outward, Bool.false_eq_true,
      if_false, if_true]
    linarith
  rw [← windowPlaces_band Q hB hW hT]
  refine exists_spectators Q hP.contDiff hle place ?_ ?_ <;> rw [windowPlaces_band Q hB hW hT]
  exacts [hP.passes, hP.apart]

/-- **The germ of a window.** -/
def windowGerm : D.StagedGerm where
  toStagedPlaces := windowPlaces Q hB hW hT
  start_pos := mul_pos hB.factor_mem.1 (by norm_num)
  left := (exists_windowSpectators Q hB hW hT hP).choose
  right' := (exists_windowSpectators Q hB hW hT hP).choose_spec.choose
  covered r t ht hz := by
    obtain ⟨p, u, hu, rfl, rfl⟩ := Q.covered r t ht
    rw [windowPlaces_band, Q.strand_eq p u hu] at hz
    by_cases hp : p ∈ range leg
    · obtain ⟨j, rfl⟩ := hp
      refine Or.inr ⟨j, rfl, ?_⟩
      rcases hW.le_of_band hB hT hu hz with h | ⟨h, hle⟩
      · exact Or.inl ((mem_windowCore Q hB hW hT).2 ⟨u, ⟨hu.1, h⟩, rfl⟩)
      · refine Or.inr ⟨squeezedShare B.factor u, ⟨?_, hle⟩, ?_⟩
        · show B.factor * (3 / 4) ≤ _
          rw [← squeezedShare_middle]
          exact (strictMonoOn_squeezedShare hB.factor_mem).monotoneOn self_mem_Ici h.1 h.1
        · exact congrArg (Q.time (leg j)) (shareTime_squeezedShare hB
            ⟨h.1, h.2.trans (by norm_num)⟩)
    · obtain ⟨β, hβ, hr, hm⟩ :=
        (exists_windowSpectators Q hB hW hT hP).choose_spec.choose_spec.2.2.2.2 p hp u hu hz
      exact Or.inl ⟨β, hβ, hr, hm⟩
  through := (exists_windowSpectators Q hB hW hT hP).choose_spec.choose_spec.1
  ordered := by
    rw [windowPlaces_band]
    exact (exists_windowSpectators Q hB hW hT hP).choose_spec.choose_spec.2.1
  left_lt β hβ j := by
    rw [windowPlaces_band]
    have h := (exists_windowSpectators Q hB hW hT hP).choose_spec.choose_spec.2.2.1 β hβ
    have key : ∀ t ∈ Icc β.start β.stop, ∀ u ∈ Icc (0 : ℝ) 1,
        β.height t ∈ windowBand n ε B K → (curve (leg j) u).2.2 = β.height t →
          (D.strand β.ribbon t).2.1 < (curve (leg j) u).2.1 := fun t ht u hu hm e => by
      linarith [h t ht hm, (abs_le.1 (hW.across_le hB hT hu (e ▸ hm))).1]
    refine ⟨fun t ht t' ht' hm e => ?_, fun t ht s hs hm e => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := (mem_windowCore Q hB hW hT).1 ht'
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
      show _ < (D.strand (Q.ribbon (leg j)) (Q.time (leg j) u)).2.1
      change (D.strand (Q.ribbon (leg j)) (Q.time (leg j) u)).2.2 = _ at e
      rw [Q.strand_time _ hu'] at e ⊢
      exact key t ht u hu' hm e
    · have hu' : shareTime hB s ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (by norm_num) (shareTime_mem hB hT hs).1.1,
          (shareTime_mem hB hT hs).1.2.trans (by norm_num)⟩
      change (D.strand (Q.ribbon (leg j)) (Q.time (leg j) (shareTime hB s))).2.2 = _ at e
      show _ < (D.strand (Q.ribbon (leg j)) (Q.time (leg j) (shareTime hB s))).2.1
      rw [Q.strand_time _ hu'] at e ⊢
      exact key t ht _ hu' hm e
  lt_right β hβ j := by
    rw [windowPlaces_band]
    have h := (exists_windowSpectators Q hB hW hT hP).choose_spec.choose_spec.2.2.2.1 β hβ
    have key : ∀ t ∈ Icc β.start β.stop, ∀ u ∈ Icc (0 : ℝ) 1,
        β.height t ∈ windowBand n ε B K → (curve (leg j) u).2.2 = β.height t →
          (curve (leg j) u).2.1 < (D.strand β.ribbon t).2.1 := fun t ht u hu hm e => by
      linarith [h t ht hm, (abs_le.1 (hW.across_le hB hT hu (e ▸ hm))).2]
    refine ⟨fun t' ht' t ht hm e => ?_, fun t ht s hs hm e => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := (mem_windowCore Q hB hW hT).1 ht'
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
      show (D.strand (Q.ribbon (leg j)) (Q.time (leg j) u)).2.1 < _
      change (D.strand (Q.ribbon (leg j)) (Q.time (leg j) u)).2.2 ∈ _ at hm
      change _ = (D.strand (Q.ribbon (leg j)) (Q.time (leg j) u)).2.2 at e
      rw [Q.strand_time _ hu'] at hm e ⊢
      exact key t ht u hu' (e ▸ hm) e.symm
    · have hu' : shareTime hB s ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (by norm_num) (shareTime_mem hB hT hs).1.1,
          (shareTime_mem hB hT hs).1.2.trans (by norm_num)⟩
      change (D.strand (Q.ribbon (leg j)) (Q.time (leg j) (shareTime hB s))).2.2 = _ at e
      show (D.strand (Q.ribbon (leg j)) (Q.time (leg j) (shareTime hB s))).2.1 < _
      rw [Q.strand_time _ hu'] at e ⊢
      exact key t ht _ hu' hm e
  injective j := (hT.ratio.injective j).injOn
  meet j j' hj s hs s' hs' e := by
    obtain ⟨i, hi, h₁, h₂, h₃⟩ := hT.ratio.meet j j' hj s
      ((mul_pos hB.factor_mem.1 (by norm_num)).trans_le hs.1) s'
      ((mul_pos hB.factor_mem.1 (by norm_num)).trans_le hs'.1) e
    refine ⟨i, hi, h₁, h₂, fun hev => ?_⟩
    have := h₃ hev
    cases i <;> exact this
  depth_lt j j' s hs s' hs' e := by
    change (staged B.forms B.ratio B.range 1 (s • windowLine l[k.1].order B j)).2 =
      (staged B.forms B.ratio B.range 1 (s' • windowLine l[k.1].order B j')).2 at e
    show (D.strand (Q.ribbon (leg j)) (Q.time (leg j) (shareTime hB s))).1 <
      (D.strand (Q.ribbon (leg j')) (Q.time (leg j') (shareTime hB s'))).1 ↔
        s * (windowLine l[k.1].order B j).1 < s' * (windowLine l[k.1].order B j').1
    rw [strand_ray Q hB hW hT hs, strand_ray Q hB hW hT hs']
    simp only [e, add_lt_add_iff_right, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ (Coordinates.straightScale_pos n)]
  core_deriv j := by
    have hd := hW.deriv_core hB hT (j := j) (left_mem_Icc.2 (by norm_num))
    have e : (if Q.forward (leg j) then ((windowLegs Q hB hW hT).core j).start
        else ((windowLegs Q hB hW hT).core j).stop) = Q.time (leg j) 0 := by
      simp only [windowLegs, Diagram.FollowsCurve.branch, Diagram.ShowsPieces.follows]
      rcases Bool.eq_false_or_eq_true (Q.forward (leg j)) with h | h <;> simp [h]
    show (deriv (D.strand (Q.ribbon (leg j))) (if Q.forward (leg j) then
      ((windowLegs Q hB hW hT).core j).start else ((windowLegs Q hB hW hT).core j).stop)).2.2 ≠ 0
    rw [e]
    intro h0
    have hz : HasDerivAt (fun x => (curve (leg j) x).2.2)
        (deriv (curve (leg j)) 0).2.2 0 :=
      (hasFDerivAt_snd.comp_hasDerivAt _ (hasFDerivAt_snd.comp_hasDerivAt _
        ((hP.contDiff (leg j)).differentiable (by simp) 0).hasDerivAt) :)
    rw [hz.deriv, Q.deriv_eq ((hP.contDiff (leg j)).differentiable (by simp))
      (left_mem_Icc.2 zero_le_one), Prod.smul_snd, Prod.smul_snd, h0, smul_zero, mul_zero] at hd
    exact hd.false

/-- **The germ ends at the coupon where its pieces begin.** -/
theorem windowGerm_couponEnd (j : Fin 4) :
    (windowGerm Q hB hW hT hP).couponEnd j = Q.time (leg j) 0 := by
  simp only [Diagram.StagedGerm.couponEnd, windowGerm, windowPlaces, windowLegs,
    Diagram.FollowsCurve.branch, Diagram.ShowsPieces.follows]
  rcases Bool.eq_false_or_eq_true (Q.forward (leg j)) with h | h <;> simp [h]

/-- **The branches of the germ are on its pieces.** -/
theorem windowGerm_time_mem (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc ((windowGerm Q hB hW hT hP).core j).start
        ((windowGerm Q hB hW hT hP).core j).stop ∨
      t ∈ ((windowGerm Q hB hW hT hP).leg j).time ''
        Icc (windowGerm Q hB hW hT hP).start ((windowGerm Q hB hW hT hP).stop j)) :
    ∃ u ∈ Icc (0 : ℝ) 1, Q.time (leg j) u = t := by
  rcases ht with ht | ⟨s, hs, rfl⟩
  · obtain ⟨u, hu, e⟩ := (mem_windowCore Q hB hW hT).1 ht
    exact ⟨u, ⟨hu.1, hu.2.trans (by norm_num)⟩, e⟩
  · exact ⟨shareTime hB s, ⟨le_trans (by norm_num) (shareTime_mem hB hT hs).1.1,
      (shareTime_mem hB hT hs).1.2.trans (by norm_num)⟩, rfl⟩

end Germ

/-! ### The coupon -/

section Coupon

variable {place : P → ℝ} (hB : IsWindowMove hr k μ B)
  (hW : IsShownWindow hr k B S η δ ε φ L fun j => curve (leg j))
  (hT : IsWindowStaged l[k.1].order B up right margin low high small K turnTime b)
  (hP : IsBesideWindow n ε B K (windowReach l[k.1].order B K b) curve leg place)

include hB hW hT hP

/-- **The coupon of a window is seen over no other piece**, and over a leg only where this
begins. -/
theorem window_avoids {p : P} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : (curve p t).2 = (screen n ε (B.apply 1
      (spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k (square q)))).2) :
    ∃ j, p = leg j ∧ t = 0 := by
  have hsolid : square q ∈ solid := fun i => (DualModel.square_mem_openTetrahedron hq i).le
  obtain ⟨hx, hg, hb⟩ := hT.inner _ (slot_mem_solid l[k.1].order hsolid)
  have hp : B.frame (squeezeTo B.factor 1 (S (slot l[k.1].order (square q)))) =
      B.factor • B.frame (slot l[k.1].order (square q)) := by
    rw [squeezeTo_straighten_square _ hW.id_inner hW.eta_le B.factor hq, map_smul]
  have hst := ScreenShear.staged_core (zero_lt_one.trans_le hB.one_le_ratio) hB.range_pos hx hg
  have hnorm := ((norm_snd_le _).trans (norm_snd_le _)).trans hb.le
  obtain ⟨ν, hν₀, hν⟩ := hT.last
  have e : (screen n ε (B.apply 1
      (spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k (square q)))).2 =
      ((windowCentre n ε B).1 + (windowScale n ε).1 *
          (B.factor • state B.forms (B.frame (slot l[k.1].order (square q))) 4).2.1,
        (windowCentre n ε B).2 + (windowScale n ε).2 * (B.factor * (ν * (square q).2.2))) := by
    rw [B.screen_apply, screenFrame_spider hB]
    simp only [Coordinates.SpiderMove.inFrame, B.frame.symm_apply_apply]
    rw [hp, hst, Coordinates.SpiderMove.bend_of_abs_le hB.toIsFit
      (le_trans (by simpa [Real.norm_eq_abs] using hnorm) (hT.inner_le_edge hB).1.le)]
    refine Prod.ext ?_ ?_ <;>
      simp [Coordinates.SpiderMove.shiftVec, windowCentre, windowScale, hν] <;> ring
  rw [e] at he
  have hY := congrArg Prod.fst he
  have hH := congrArg Prod.snd he
  dsimp only at hY hH
  have hs := windowScale_pos (n := n) hW.eps_lt
  have hb₁ : |(B.factor • state B.forms (B.frame (slot l[k.1].order (square q))) 4).2.1| < b :=
    (Real.norm_eq_abs _).symm.trans_lt
      (((norm_fst_le _).trans (norm_snd_le _)).trans_lt hb)
  have hb₂ : |B.factor * (ν * (square q).2.2)| < b := by
    rw [← hν, ← smul_eq_mul, ← Prod.smul_snd, ← Prod.smul_snd]
    exact (Real.norm_eq_abs _).symm.trans_lt
      (((norm_snd_le _).trans (norm_snd_le _)).trans_lt hb)
  have hband : (curve p t).2.2 ∈ windowBand n ε B K := by
    have h := mul_le_mul_of_nonneg_left (hb₂.le.trans (hT.inner_le_edge hB).2) hs.2.le
    rw [← abs_of_pos hs.2, ← abs_mul, abs_of_pos hs.2, abs_le] at h
    rw [windowBand, hH]
    constructor <;> linarith [h.1, h.2]
  by_cases hp' : p ∈ range leg
  swap
  · exfalso
    obtain ⟨hpass, hfar⟩ := hP.passes p hp' t ht hband
    obtain ⟨a, b', -, -, -, up, -, -, honce⟩ := hpass
    rw [← (honce t ht hband).2, hY, add_sub_cancel_left, abs_mul, abs_of_pos hs.1] at hfar
    have h0 : 0 ≤ windowStop B K * ∑ i, |(windowLine l[k.1].order B i).2.1| :=
      mul_nonneg (hT.stop_mem hB).1.le (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have := lt_of_mul_lt_mul_left hfar hs.1.le
    simp only [windowReach] at this
    linarith [hB.range_pos]
  obtain ⟨j, rfl⟩ := hp'
  refine ⟨j, rfl, ?_⟩
  have hz : |(square q).2.2| ≤ 1 / 20 := by
    rw [abs_le]
    simp only [square]
    constructor <;> linarith [hq.2.1, hq.2.2]
  rcases hW.le_of_band hB hT ht hband with h | ⟨h, hle⟩
  · rw [hW.snd_eq ⟨ht.1, by linarith [hW.cut_mem.1]⟩, windowLeg_inner_height hB hW.id_inner
      hW.eta_le hT.inner (hT.inner_le_edge hB).1.le hν ⟨ht.1, h.trans (by norm_num)⟩,
      add_right_inj, mul_right_inj' hs.2.ne', mul_right_inj' hB.factor_mem.1.ne',
      mul_right_inj' hν₀] at hH
    rw [← hH, DualModel.abs_height ht.1] at hz
    linarith [ht.1]
  exfalso
  set s := squeezedShare B.factor t with hsdef
  have hs₀ : B.factor * (3 / 4) ≤ s := by
    rw [← squeezedShare_middle]
    exact (strictMonoOn_squeezedShare hB.factor_mem).monotoneOn self_mem_Ici h.1 h.1
  have hspos : 0 < s := (mul_pos hB.factor_mem.1 (by norm_num)).trans_le hs₀
  have e' := congrArg Prod.snd (hW.ray_eq hB hT (j := j) h hle)
  rw [Prod.ext_iff] at e'
  rw [e'.1, add_right_inj, mul_right_inj' hs.1.ne'] at hY
  rw [e'.2, add_right_inj, mul_right_inj' hs.2.ne'] at hH
  set w := windowLine l[k.1].order B j
  have hpass := hT.ratio.pass j
  have hP₀ : 0 < B.ratio := zero_lt_one.trans hpass.one_lt_ratio
  have hlow : |legHeight B.forms B.ratio B.range w s| ≤
      margin * (stage B.forms B.ratio B.range 3).width / B.ratio := by
    rw [legHeight, hH]
    refine (hb₂.le.trans hT.inner_le).trans (div_le_div_of_nonneg_right ?_ hP₀.le)
    exact le_mul_of_one_le_left (ScreenShear.width_pos hP₀ hB.range_pos 3).le hT.one_le_margin
  rcases hpass.slab 4 le_rfl s hspos (fun h => absurd h (lt_irrefl 4)) (fun _ => hlow) with
    hz' | ⟨i, hi, hturn, hsi⟩
  · rw [ScreenShear.staged_core hP₀ hB.range_pos hz'.le_reach hz'.le_width, Prod.smul_snd,
      Prod.smul_snd, smul_eq_mul, state_windowLine _ hν j] at hH
    have h₁ := congrArg abs hH
    simp only [abs_mul, abs_div, abs_of_pos hspos, DualModel.abs_outward,
      abs_of_pos hB.factor_mem.1, abs_of_pos (three_pos : (0 : ℝ) < 3)] at h₁
    have h₂ : s / 3 ≤ B.factor * (1 / 20) := by
      refine le_of_mul_le_mul_right (le_of_eq_of_le (b := |ν| * (B.factor * |(square q).2.2|))
        (by linear_combination h₁) ?_) (abs_pos.2 hν₀)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hB.factor_mem.1.le)
        (abs_nonneg _)
    linarith [hB.factor_mem.1]
  · have hodd := hturn.1
    have hlo := (hpass.time_mem i hi hodd).1.trans_lt hsi.1
    have ha := (hpass.inZone_window i hi hodd s ⟨hlo.le, hsi.2⟩).across hP₀ hB.range_pos hi hodd
    rw [ha] at hY
    have hy : 0 < |(state B.forms w i).2.1| := by
      obtain rfl | rfl : i = 1 ∨ i = 3 := by omega
      exacts [abs_pos.2 (right_ne_zero_of_mul (hT.right_spec j).2.ne'),
        abs_pos.2 (right_ne_zero_of_mul (hT.right_spec j).1.ne')]
    have := (hT.inner_lt j i hi hodd).trans (mul_lt_mul_of_pos_right hlo hy)
    rw [← abs_of_pos hspos, ← abs_mul, hY] at this
    exact this.not_ge hb₁.le

end Coupon

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end

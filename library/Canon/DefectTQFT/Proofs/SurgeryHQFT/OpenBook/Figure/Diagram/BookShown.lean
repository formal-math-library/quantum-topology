/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookGerm

/-!
# The screen shows the picture of a book

The map of the screen of a book shows the straight picture from the front: the moved legs are
immersed and the coupons stand upright in their columns, seen over no other piece when the strands
that pass a window keep off its middle across.  The colours are any that agree at the joins and
with the row at the seam.

## Main definitions

* `Cell.IsClearBook`: what passes a window keeps off its middle across.

## Main results

* `Cell.BookScene.immersed`, `Cell.BookScene.avoids`, `Cell.BookScene.curves_apart`: the curves.
* `Cell.BookScene.isShownBy`: the conditions of a front picture.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (Ordered Flip Schedule after bookFlips bookWord bookSchedule rowTable wordIndex PageStrand)
open RibbonGraphB.ScreenShear (state stage)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary leg isUpper square)
open Coordinates (screen screenTime slant straightPos straightScale seamBoundary)

private theorem outward_decide_mul {x : ℝ} (hx : x ≠ 0) :
    0 < outward (decide (0 < x)) * x := by
  rcases hx.lt_or_gt with h | h
  · simp [decide_eq_false h.not_gt, outward, h]
  · simp [h, outward]

private theorem hasDerivAt_snd {f : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun x => (f x).2) (deriv f t).2 t :=
  (hasFDerivAt_snd.comp_hasDerivAt t hf.hasDerivAt :)

private theorem injective_of_det3_ne {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (h : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) ≠ 0) : Injective L := by
  rcases h.lt_or_gt with h | h
  · have hL := injective_of_det3_pos (-L) (by simp [det3] at h ⊢; linarith)
    exact fun x y e => hL (by simp [e])
  · exact injective_of_det3_pos L h

/-! ### The straight picture -/

section Straight

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l) {δ : Fin l.length → ℝ}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hS : ∀ m, IsStraightening (slope (hr.ratios m)) (δ m) (S m)) {ε : ℝ} (hε : 0 ≤ ε)
  (hε' : ε ≤ 1 / (4 * l.length))

include hr hS hε hε'

/-- **A continued leg beyond its cut is at a triangle that is not degenerate.** -/
theorem cross_legCurve_ne (a : Fin l.length × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := (legCurve (centres W ∘ hr.time) l S δ ε a t).2.2
    cross (position ((centres W ∘ hr.time) z) (faceCorners l[a.1.1] a.2 0))
      (position ((centres W ∘ hr.time) z) (faceCorners l[a.1.1] a.2 1))
      (position ((centres W ∘ hr.time) z) (faceCorners l[a.1.1] a.2 2)) ≠ 0 := by
  intro z
  obtain ⟨m, j⟩ := a
  rcases legCurve_cases hr hS hε' (m, j) ht with ⟨t', ht', e, -⟩ | ⟨-, s, hs, -, e⟩
  · obtain ⟨-, hw⟩ := spider_mem_window hr hS m (MoveBall.leg_mem_solid j (Ico_subset_Icc_self ht'))
    rw [← e] at hw
    change |(l.length : ℝ) * z - _| ≤ _ at hw
    obtain ⟨w₀, w₁⟩ := abs_le.1 hw
    have h := hr.isStage_time m.isLt.le (t := z) ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
    have h' := hr.isStage_time (j := m.1 + 1) m.isLt (t := z)
      ⟨Or.inr (by push_cast; linarith), Or.inr (by push_cast; linarith)⟩
    rw [show after T (l.take (m.1 + 1)) = l[m.1].apply (after T (l.take m.1)) from
      Schedule.after_take_succ m.isLt] at h'
    exact right_ne_zero_of_mul (cross_faceCorners_pos (hr.valid m.isLt) h h' j).ne'
  have hzs : z = s := by
    show (legCurve _ l S δ ε (m, j) t).2.2 = s
    rw [e]
    rfl
  rw [hzs]
  obtain ⟨k, hk, hkdef, hspan, b, -, hside⟩ := exists_table hr hε hs
  have hst : Stages.IsStage ((centres W ∘ hr.time) s) (after T (l.take k)) :=
    hr.isStage_time hk hspan
  have hpos := hst.cross_pos (l[m.1].pair b)
  have hk₁ := Nat.lt_floor_add_one ((l.length : ℝ) * s + 1 / 2)
  rw [← hkdef] at hk₁
  rcases hside with ⟨hkm, rfl⟩ | ⟨hmk, rfl⟩
  · rw [after_lowerLane hr hε hs hkm (by linarith)] at hpos
    intro h0
    cases hb : (l[m.1].lower b).2 <;> simp only [hb, cond_true, cond_false] at hpos
    · exact hpos.ne' h0
    · exact (neg_pos.1 hpos).ne h0
  · obtain ⟨-, h₁, -⟩ := upperLane_facts hr hε hs
    have hk₀ : (k : ℝ) ≤ l.length * s + 1 / 2 :=
      hkdef ▸ Nat.floor_le (by linarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)])
    rw [after_upperLane hr hε hs hmk hk (by linarith)] at hpos
    intro h0
    cases hb : (l[m.1].upper b).2 <;> simp only [hb, cond_true, cond_false] at hpos
    · exact hpos.ne' h0
    · exact (neg_pos.1 hpos).ne h0

end Straight

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}

/-- **What passes a window keeps off its middle across**: the triangles that its flip does not
change and the slots are farther from the column than the squeezed middle reaches. -/
def IsClearBook (C : BookChoices s slack) : Prop :=
  ∀ (k : Fin (bookFlips w).length) (z : ℂ),
    ((∃ i, (∀ b, (bookFlips w)[k.1].pair b ≠ i) ∧
        z = centroid (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)))
          (after (rowTable n) ((bookFlips w).take k.1) i)) ∨
      ∃ i, z = centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)) i) →
    straightScale n * C.inner ≤ |(slant (straightPos n z)).re - (C.point k).re|

namespace BookChoices

variable (C : BookChoices s slack) (k : Fin (bookFlips w).length)

/-- The parameters of a window suit the lines with their own directions and sides. -/
theorem exists_isWindowStaged : ∃ up right turnTime,
    IsWindowStaged (bookFlips w)[k.1].order (C.move k) up right 1 (C.low k) (C.high k) (C.small k)
      (C.edge k) turnTime C.inner := by
  have hh : ∀ j, ∀ m, (state (s.forms k) (s.line k j) (Diagram.segState m)).2.2 ≠ 0 := fun j m => by
    have hrow : ∀ t, t < 4 → t % 2 = 0 → (state (s.forms k) (s.line k j) t).2.2 ≠ 0 :=
      fun t ht hev => by
        have h := (s.rows k (leg j 1) t ht).1
        rw [dot3_realRow_leg] at h
        simp only [ScreenShear.kept, hev] at h
        intro h0
        exact mul_ne_zero (s.rowFactor_pos k t ht.le).ne' (div_ne_zero
          (Int.cast_ne_zero.2 (planValue_ne_zero _ _ ⟨t, by omega⟩ j)) (by norm_num))
          (h.symm.trans h0)
    fin_cases m
    · intro h0
      refine mul_ne_zero (s.rowFactor_pos k 4 le_rfl).ne' (mul_ne_zero ?_ ?_)
        ((congrArg Prod.snd (s.state_four k (leg j 1))).symm.trans h0)
      · cases (bookFlips w)[k.1].positive <;> simp [outward]
      · rw [DualModel.leg_snd_snd, DualModel.height]
        cases isUpper j <;> norm_num [outward]
    · exact hrow 2 (by norm_num) rfl
    · exact hrow 0 (by norm_num) rfl
  obtain ⟨turnTime, h⟩ := C.isWindowStaged k
    (up := fun j m => decide (0 < (state (s.forms k) (s.line k j) (Diagram.segState m)).2.2))
    (right := fun j b => decide (0 < (state (s.forms k) (s.line k j) (![3, 1] b)).2.1))
    (fun j m => outward_decide_mul (hh j m))
    (fun j => ⟨outward_decide_mul (s.state_across_ne k j (by norm_num) rfl),
      outward_decide_mul (s.state_across_ne k j (by norm_num) rfl)⟩)
  exact ⟨_, _, turnTime, h⟩

end BookChoices

namespace BookScene

variable {C : BookChoices s slack} (E : BookScene C)

include E

/-- A continued leg is in the straight picture. -/
theorem legCurve_mem (a : Fin (bookFlips w).length × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    legCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten C.depth
      E.margin a t ∈ straightSupport (bookSchedule w) C.straighten :=
  legCurve_mem_straightSupport C.straightening E.margin_pos.le E.margin_le a ht

/-- The moved legs stay off the slits. -/
theorem moved_mem_straightDomain (a : Fin (bookFlips w).length × Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let q := E.moves (legCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten C.depth E.margin a t)
    straightPoint q ∈ straightDomain (centres (bookWord w) ((bookSchedule w).time q.2.2)) := by
  intro q
  set hr := bookSchedule w
  set p := legCurve (centres (bookWord w) ∘ hr.time) (bookFlips w) C.straighten C.depth E.margin a t
  have hsame : q = p → straightPoint q ∈ straightDomain (centres (bookWord w) (hr.time q.2.2)) :=
    fun e => by
      rw [e]
      exact straightPoint_legCurve_mem hr E.margin_pos.le C.straightening E.margin_le
        (Q := ContinuousMap.const _ PUnit.unit.{1}) (fun _ => rfl) a ht
  rcases E.isShownBook.rest_or_window (E.legCurve_mem a ht) with h | ⟨k, hk, -⟩
  · exact hsame h.self_of_nhds
  have e : q = (C.move k).apply 1 p := (E.isMoved.eventually_move k p hk).self_of_nhds
  rcases C.maps k 1 ⟨zero_le_one, le_rfl⟩ p hk with h | h
  · rw [e]
    exact (windowRoom_mem_straightDomain hr (by norm_num) h).2
  · exact hsame (e.trans (Coordinates.SpiderMove.apply_of_still (C.isWindowMove k).toIsFit h 1))

/-- **The curves are seen from the front as immersed curves.** -/
theorem immersed (p : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (deriv (E.curve p) t).2 ≠ 0 := by
  rcases p with ⟨m, j⟩ | x
  swap
  · intro h0
    have h := E.isShownBook.deriv_slot x ht
    change (deriv (E.slot x) t).2 = 0 at h0
    rw [h0] at h
    exact zero_ne_one h
  have hW := E.isShownWindow m
  have hB := C.isWindowMove m
  obtain ⟨up, right, turnTime, hT⟩ := C.exists_isWindowStaged m
  have hd : DifferentiableAt ℝ (E.curve (.inl (m, j))) t :=
    (hW.contDiff j).differentiable (by simp) t
  obtain ⟨hcut₀, hcut₁⟩ := hW.cut_mem
  rcases le_or_gt t (legCut (C.depth m)) with h | h
  · have hwl : DifferentiableAt ℝ
        (windowLeg (bookSchedule w) m (C.move m) (C.straighten m) E.margin j) t :=
      (contDiff_windowLeg (C.straightening m).contDiff).differentiable (by simp) t
    have e : (deriv (E.curve (.inl (m, j))) t).2 =
        (deriv (windowLeg (bookSchedule w) m (C.move m) (C.straighten m) E.margin j) t).2 :=
      (uniqueDiffOn_Icc (by linarith) t ⟨ht.1, h⟩).eq_deriv _
        (hasDerivAt_snd hd).hasDerivWithinAt
        ((hasDerivAt_snd hwl).hasDerivWithinAt.congr (fun x hx => hW.snd_eq hx)
          (hW.snd_eq ⟨ht.1, h⟩))
    rw [e]
    obtain ⟨ν, hν₀, hν⟩ := hT.last
    have hp := hT.ratio.pass j
    have hK := hT.edge_lt hB j
    refine deriv_windowLeg_snd_ne_zero hB (C.straightening m).contDiff (C.fixed m) (C.near m)
      (C.height_deriv_ne m) (C.tol_le.trans (by norm_num)) E.margin_lt_half (C.far m j) hp
      (fun i hi => ?_) (fun i hi => ?_) hT.inner (hT.inner_le_edge hB).1.le hν₀ hν ht
    · obtain ⟨hodd, hlt, -⟩ := hi
      obtain rfl | rfl : i = 1 ∨ i = 3 := by omega
      exacts [right_ne_zero_of_mul (hT.right_spec j).2.ne',
        right_ne_zero_of_mul (hT.right_spec j).1.ne']
    · obtain ⟨hodd, hlt, -⟩ := hi
      have hstop : turnTime j i ≤ windowStop (C.move m) (C.edge m) := by
        have h1 := (hp.time_mem 1 (by norm_num) rfl).2.le.trans (hT.ratio.lt_stop j _ hK)
        obtain rfl | rfl : i = 1 ∨ i = 3 := by omega
        · exact h1
        · exact ((hp.time_mem 3 (by norm_num) rfl).2.trans hp.window_lt).le.trans h1
      have hnn : 0 ≤ turnTime j i :=
        (mul_nonneg (hT.low_pos j).le (ScreenShear.width_pos (zero_lt_one.trans hp.one_lt_ratio)
          hp.scale_pos i).le).trans (hp.time_mem i hlt hodd).1
      rw [abs_mul, abs_of_nonneg hnn]
      exact lt_of_le_of_lt (add_le_add_left
        ((mul_le_mul_of_nonneg_right hstop (abs_nonneg _)).trans
          (le_of_eq (windowStop_mul hB (C.edge m) j))) _) (by linarith [hT.flat])
  · intro h0
    set θ := branchTime (bookFlips w)[m.1] (C.straighten m) (bookFlips w).length m.1 j (C.depth m)
      (faceLevel (bookFlips w) E.margin (m, j))
    have hθ : HasDerivAt θ (deriv θ t) t :=
      ((contDiff_branchTime (C.straightening m).contDiff).differentiable (by simp) t).hasDerivAt
    have h₁ : HasDerivAt (fun x => (E.curve (.inl (m, j)) x).2.2)
        (deriv (E.curve (.inl (m, j))) t).2.2 t :=
      (hasFDerivAt_snd.comp_hasDerivAt t (hasDerivAt_snd hd) :)
    have e := (uniqueDiffOn_Icc hcut₁ t ⟨h.le, ht.2⟩).eq_deriv _ h₁.hasDerivWithinAt
      (((hθ.const_sub (1 - E.margin)).div_const _).hasDerivWithinAt.congr
        (fun x hx => hW.lane_height j x hx) (hW.lane_height j t ⟨h.le, ht.2⟩))
    rw [h0] at e
    have hne := deriv_branchTime_neg (C.straightening m) m.pos (hW.gap j) ⟨h.le, ht.2⟩
    exact (div_ne_zero (neg_ne_zero.2 (right_ne_zero_of_mul hne.ne))
      E.one_sub_pos.ne') e.symm

/-- **The coupon of a window is seen strictly within the squeezed middle.** -/
theorem plaque_near (k : Fin (bookFlips w).length) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    let z := shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten
      E.map k q
    |z.2.1 - (windowCentre n E.margin (C.move k)).1| < (windowScale n E.margin).1 * C.inner ∧
      |z.2.2 - (windowCentre n E.margin (C.move k)).2| < (windowScale n E.margin).2 * C.inner := by
  intro z
  have e : z = _ := ((E.isColumned.upright E.isMoved
    (q := fun i => Coordinates.seamPoint n (.inl i)) (m := Coordinates.seamSlope n)
    (η := E.saturation) E.seamRoom_pos E.margin_le k).2.2 q hq).symm.trans
      (E.isColumned.shownSquare_eq E.isMoved E.seamRoom_pos E.margin_le k hq)
  rw [e]
  obtain ⟨hq', -⟩ := E.plaque_snd k hq
  set u := square (q.1, if (bookFlips w)[k.1].positive then q.2 else 1 - q.2) with hu
  obtain ⟨-, -, hb⟩ := C.isInner k _ (slot_mem_solid (bookFlips w)[k.1].order
    fun i => (DualModel.square_mem_openTetrahedron hq' i).le)
  have h₁ : u.1 + u.2.1 = 3 / 5 * Real.sqrt 2 * (q.1 - 1 / 2) := by
    simp only [hu, square]
    ring
  have h₂ : outward (bookFlips w)[k.1].positive * u.2.2 = (q.2 - 1 / 2) / 10 := by
    simp only [hu, square]
    cases (bookFlips w)[k.1].positive <;> simp [outward]
    ring
  have h := (norm_snd_le _).trans_lt hb
  change ‖(C.move k).factor • (state (s.forms k) (windowFrame (bookSchedule w) k _) 4).2‖ < _ at h
  rw [s.state_four k u, h₁, h₂, Prod.smul_mk, Prod.norm_def, max_lt_iff] at h
  simp only [smul_eq_mul, Real.norm_eq_abs] at h
  obtain ⟨hw₁, hw₂⟩ := windowScale_pos (n := n) E.margin_lt_half
  constructor <;> simp only [add_sub_cancel_left]
  · rw [abs_mul, abs_of_pos hw₁]
    exact mul_lt_mul_of_pos_left h.1 hw₁
  · rw [abs_mul, abs_of_pos hw₂]
    exact mul_lt_mul_of_pos_left h.2 hw₂

/-- **A point off the middle of a window is not seen over its coupon.** -/
theorem plaque_ne_of_clear (k : Fin (bookFlips w).length) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    {p : ℝ × ℝ × ℝ} (hp : |((bookFlips w).length : ℝ) * p.2.2 - (k.1 + 1 / 2)| ≤ 1 / 20)
    (hclear : straightScale n * C.inner ≤
      |(slant (straightPos n (straightPoint p))).re - (C.point k).re|) :
    (C.correct E.margin E.seamTime E.seamRoom E.saturation (screen n E.margin p)).2 ≠
      (shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten E.map
        k q).2 := by
  intro he
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hε := E.seamTime_le
  rw [le_div_iff₀ (by positivity)] at hε
  obtain ⟨p₀, p₁⟩ := abs_le.1 hp
  have hk : (k.1 : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast k.isLt
  have hstill : screenTime E.margin (screen n E.margin p) ∈
      Icc (2 * E.seamTime) (1 - 2 * E.seamTime) := by
    rw [Coordinates.screenTime_screen n E.one_sub_pos.ne']
    refine ⟨le_of_mul_le_mul_left ?_ hF, le_of_mul_le_mul_left ?_ hF⟩ <;>
      linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
  rw [E.correct_eq_depthShift (Or.inl hstill)] at he
  have hy := (E.plaque_near k hq).1
  rw [← congrArg Prod.fst he] at hy
  have hpage := congrArg Complex.re (Coordinates.screenPage_screen n E.margin p)
  have hpoint := congrArg Complex.re (screenPage_columnPoint n E.margin (C.move k))
  simp only [Coordinates.screenPage] at hpage hpoint
  have hcentre : (screen n E.margin (Coordinates.screenUnframe (C.move k).origin
      (C.move k).shiftVec)).2.1 = (windowCentre n E.margin (C.move k)).1 := by
    rw [Coordinates.screen_eq_add n E.margin (C.move k).origin,
      Coordinates.screenFrame_screenUnframe]
    simp [Coordinates.SpiderMove.shiftVec, windowCentre]
  rw [hcentre] at hpoint
  change |(screen n E.margin p).2.1 - _| < _ at hy
  rw [show (screen n E.margin p).2.1 - (windowCentre n E.margin (C.move k)).1 =
      4 / 3 * ((slant (straightPos n (straightPoint p))).re - (C.point k).re) by
    simp only [BookChoices.point]
    linarith, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), windowScale] at hy
  linarith

/-- **The coupons are seen over nothing else.** -/
theorem avoids (hclear : IsClearBook C) (p : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin (bookFlips w).length) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : (E.curve p t).2 = (shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time)
      (bookFlips w) C.straighten E.map k q).2) : ∃ j, p = .inl (k, j) ∧ t = 0 := by
  set hr := bookSchedule w
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  -- the time of a point seen over the coupon
  have htime : ∀ x : ℝ × ℝ × ℝ, (C.correct E.margin E.seamTime E.seamRoom E.saturation
      (screen n E.margin x)).2 = (E.curve p t).2 →
      |((bookFlips w).length : ℝ) * x.2.2 - (k.1 + 1 / 2)| ≤ 1 / 40 := fun x hx => by
    have h := (E.plaque_near k hq).2
    rw [← congrArg Prod.snd (hx.trans he)] at h
    change |(screen n E.margin x).2.2 - (screen n E.margin (C.move k).origin).2.2| < _ at h
    rw [(C.isWindowMove k).origin_eq] at h
    simp only [screen, toSpace, windowScale, ← sub_div, one_div, inv_mul_eq_div,
      abs_div, abs_of_pos E.one_sub_pos, div_lt_div_iff_of_pos_right E.one_sub_pos] at h
    rw [show 1 - E.margin - x.2.2 - (1 - E.margin - windowTime (bookFlips w).length k.1 0) =
      -(x.2.2 - windowTime (bookFlips w).length k.1 0) by ring, abs_neg] at h
    have hb := h.le.trans (C.le_duration.trans C.duration_le)
    rw [le_div_iff₀ (by positivity)] at hb
    rw [show ((bookFlips w).length : ℝ) * x.2.2 - (k.1 + 1 / 2) =
      (bookFlips w).length * (x.2.2 - windowTime (bookFlips w).length k.1 0) by
      simp only [windowTime, Prod.snd_zero]
      field_simp
      ring, abs_mul, abs_of_pos hF]
    linarith
  rcases p with ⟨m, j⟩ | x
  swap
  · exfalso
    set τ := screenTime E.margin (axisPoint t)
    have hx : E.slot x t = C.correct E.margin E.seamTime E.seamRoom E.saturation
        (screen n E.margin (toSpace ((centres (bookWord w) ∘ hr.time) τ x) τ)) :=
      E.slot_eq_stagePath x t
    have hτ := htime _ (congrArg Prod.snd hx).symm
    refine E.plaque_ne_of_clear k hq (hτ.trans (by norm_num)) (hclear k _ (Or.inr ⟨x, ?_⟩))
      ((congrArg Prod.snd hx).symm.trans he)
    exact congrFun (centres_time_of_window hr k (hτ.trans (by norm_num))) x
  by_cases hm : m = k
  · subst hm
    obtain ⟨up, right, turnTime, hT⟩ := C.exists_isWindowStaged m
    obtain ⟨hq', hsq⟩ := E.plaque_snd m hq
    have hP : IsBesideWindow n E.margin (C.move m) (C.edge m)
        (windowReach (bookFlips w)[m.1].order (C.move m) (C.edge m) C.inner)
        (fun i : Fin 4 => E.curve (.inl (m, i))) id (fun _ => 0) :=
      ⟨(E.isShownWindow m).contDiff, fun i hi => absurd (mem_range_self i) hi,
        fun i hi => absurd (mem_range_self i) hi⟩
    obtain ⟨i, -, h0⟩ := Cell.window_avoids (curve := fun i : Fin 4 => E.curve (.inl (m, i)))
      (leg := id) (C.isWindowMove m) (E.isShownWindow m) hT hP (p := j) ht hq' (he.trans hsq)
    exact ⟨j, rfl, h0⟩
  exfalso
  set p := legCurve (centres (bookWord w) ∘ hr.time) (bookFlips w) C.straighten C.depth E.margin
    (m, j) t with hpdef
  have hx : (C.correct E.margin E.seamTime E.seamRoom E.saturation
      (screen n E.margin (E.moves p))).2 = (E.curve (.inl (m, j)) t).2 := rfl
  have hτ := htime _ hx
  have hkk := hτ.trans (show (1 / 40 : ℝ) ≤ 1 / 20 by norm_num)
  rcases legCurve_cases hr C.straightening E.margin_le (m, j) ht with
    ⟨t', ht', e, -⟩ | ⟨-, u, hu, -, e⟩
  · obtain ⟨-, hw⟩ := spider_mem_window hr C.straightening m
      (MoveBall.leg_mem_solid j (Ico_subset_Icc_self ht'))
    rw [← e] at hw
    rcases E.isShownBook.rest_or_window (E.legCurve_mem (m, j) ht) with h | ⟨i, -, hi, hi'⟩
    · rw [show E.moves p = p from h.self_of_nhds] at hkk
      exact hm (Fin.ext (window_unique (by norm_num) hkk hw))
    · exact hm (Fin.ext ((window_unique (by norm_num) hi.le hw).trans
        (window_unique (by norm_num) hkk hi'.le)))
  have hrest : E.moves p = p := by
    rcases E.isShownBook.rest_or_window (E.legCurve_mem (m, j) ht) with h | ⟨i, hin, hi, hi'⟩
    · exact h.self_of_nhds
    exfalso
    obtain rfl : i = k := Fin.ext (window_unique (by norm_num) hkk hi'.le)
    have h2 := hin.2
    rw [show legCurve _ _ _ _ _ _ _ = _ from e] at h2 hi
    exact lane_notMem_window hr E.margin_pos.le hu (Ne.symm hm) h2.2 h2.1
  rw [hrest] at hkk hτ hx
  have hpu : p = toSpace (centroid ((centres (bookWord w) ∘ hr.time) u)
      ((bookFlips w)[m.1].vertex ∘ j.succAbove, true)) u := e
  rw [hpu] at hkk hτ hx
  have h10 : |((bookFlips w).length : ℝ) * u - (k.1 + 1 / 2)| ≤ 1 / 10 := hkk.trans (by norm_num)
  obtain ⟨i, hne, hface⟩ := exists_spectator_of_mem hr E.margin_pos.le hu h10 hm
  refine E.plaque_ne_of_clear k hq hkk (hclear k _ (Or.inl ⟨i, hne, ?_⟩)) (hx.trans he)
  show centroid ((centres (bookWord w) ∘ hr.time) u) _ = _
  rw [← hface.centroid_eq hr k.isLt.le, centres_time_of_window hr k h10]

/-- **The curves meet only at the joins.** -/
theorem curves_apart (p p' : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (he : E.curve p t = E.curve p' t') :
    (p = p' ∧ t = t') ∨ ∃ a a', partner (bookFlips w) a = some a' ∧ p = .inl a ∧ p' = .inl a' ∧
      t = 1 ∧ t' = 1 := by
  set hr := bookSchedule w
  have hψ : Function.Injective fun x =>
      C.correct E.margin E.seamTime E.seamRoom E.saturation (screen n E.margin x) :=
    E.injective_correct.comp (Coordinates.screen_injective n E.one_sub_pos.ne')
  have hslot : ∀ x z, E.slot x z = C.correct E.margin E.seamTime E.seamRoom E.saturation
      (screen n E.margin (toSpace ((centres (bookWord w) ∘ hr.time)
        (screenTime E.margin (axisPoint z)) x) (screenTime E.margin (axisPoint z)))) :=
    fun x z => E.slot_eq_stagePath x z
  have hmixed : ∀ a x, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, E.curve (.inl a) u ≠ E.slot x z :=
    fun a x u hu z e => by
      rw [hslot] at e
      have hd := E.moved_mem_straightDomain a hu
      rw [show E.moves _ = _ from hψ e] at hd
      refine hd.2 x ((mem_slit_iff _ _ _).2 ?_)
      have h0 : straightPoint (toSpace ((centres (bookWord w) ∘ hr.time)
          (screenTime E.margin (axisPoint z)) x) (screenTime E.margin (axisPoint z))) =
          centres (bookWord w) (hr.time (screenTime E.margin (axisPoint z))) x := rfl
      rw [h0]
      simp [hr, Model.frame, toSpace]
  rcases p with a | x <;> rcases p' with a' | x'
  · have h := E.injOn_map (E.legCurve_mem a ht) (E.legCurve_mem a' ht') he
    rcases legCurve_eq_legCurve hr E.margin_pos.le C.straightening E.margin_le ht ht' h with
      ⟨rfl, rfl⟩ | ⟨hp, h₁, h₂⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨a, a', hp, rfl, rfl, h₁, h₂⟩
  · exact absurd he (hmixed a x' t ht t')
  · exact absurd he.symm (hmixed a' x t' ht' t)
  · change E.slot x t = E.slot x' t' at he
    rw [hslot, hslot] at he
    have h := hψ he
    have hτ : screenTime E.margin (axisPoint t) = screenTime E.margin (axisPoint t') :=
      congrArg (fun y : ℝ × ℝ × ℝ => y.2.2) h
    have htt : t = t' := by
      simp only [screenTime, axisPoint, sub_right_inj] at hτ
      exact mul_left_cancel₀ E.one_sub_pos.ne' hτ
    subst htt
    refine Or.inl ⟨congrArg Sum.inr (by_contra fun hx => ?_), rfl⟩
    have hz : (centres (bookWord w) ∘ hr.time) (screenTime E.margin (axisPoint t)) x =
        (centres (bookWord w) ∘ hr.time) (screenTime E.margin (axisPoint t)) x' :=
      congrArg straightPoint h
    have hap := (Model.isCentres_strand (bookWord w)
      (hr.time (screenTime E.margin (axisPoint t)))).apart x x' hx
    change centres (bookWord w) _ x = centres (bookWord w) _ x' at hz
    simp [hz] at hap
    linarith

variable {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {obj : Fin (bookFlips w).length → Fin 4 → X} {coupon : Fin (bookFlips w).length → Arrow X}
  {col : PageStrand n → X}

/-- **The screen shows the picture of the book from the front.** -/
theorem isShownBy (hclear : IsClearBook C)
    (hobj : ∀ a a', partner (bookFlips w) a = some a' → obj a'.1 a'.2 = obj a.1 a.2)
    (hleft : ∀ m : Fin (bookFlips w).length, (coupon m).left =
      RibbonGraphB.tensorList ((facePorts (bookFlips w)[m.1].positive false).map (obj m)))
    (hright : ∀ m : Fin (bookFlips w).length, (coupon m).right =
      RibbonGraphB.tensorList ((facePorts (bookFlips w)[m.1].positive true).map (obj m)))
    (hfirst : ∀ (m : Fin (bookFlips w).length) b,
      (∀ p (hp : p < (bookFlips w).length) b', p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (lowerFace (bookFlips w)[m.1].order b) = col (.inl ((bookFlips w)[m.1].pair b)))
    (hlast : ∀ (m : Fin (bookFlips w).length) b,
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (upperFace (bookFlips w)[m.1].order b) =
        col (.inl (wordIndex (bookWord w) ((bookFlips w)[m.1].pair b))))
    (hslot : ∀ k, col (.inr (Braid.strandPerm (bookWord w) k)) = col (.inr k)) :
    IsShownBy (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten C.depth
      E.margin E.scale E.map E.slot obj coupon false (fun k => col (.inr k)) (seamBoundary col)
      (seamBoundary col) where
  contDiff_path := contDiff_centres_time (bookSchedule w)
  valid := ⟨rowTable n, fun m => (bookSchedule w).valid m.isLt⟩
  straightening m := ⟨(bookSchedule w).ratios m, C.straightening m, by
    rw [spiderCorner_eq]
    exact isCut_quadCorner (bookSchedule w) m⟩
  window m t h := by
    rw [centres_time_of_window (bookSchedule w) m h, centres_time_middle (bookSchedule w) m]
  margin := E.margin_le
  obj_eq := hobj
  coupon_left := hleft
  coupon_right := hright
  scale_pos a := by
    rw [scale, endScale]
    split_ifs with ha
    · obtain ⟨top, i, h, -⟩ := exists_endsAt (bookSchedule w) E.seam_still C.straighten E.closes
        E.margin_pos.le E.margin_le (fun _ => PUnit.unit.{1}) (fun _ _ => PUnit.unit.{1})
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) ha
      rw [(h.shape_eq _ ?_).2]
      · exact Coordinates.viewerScale_pos i
      · rw [h.level_eq]
        cases top <;> simp <;> linarith [E.margin_lt, E.seamTime_pos]
    · exact one_pos
  scale_eq a a' h := by
    simp [scale, endScale, h, partner_symm (valid_flip (bookSchedule w)) h]
  smooth := E.contDiff_map
  sign m j t ht := E.sign m j ht
  regular a t ht := by
    have ht' : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_trans (by norm_num) (legCut_mem (C.straightening a.1).pos).1) ht.1, ht.2⟩
    have hev := (E.isShownBook.eventually_legCurve_lane a ht.1).self_of_nhds
    have hp := E.legCurve_mem a ht'
    have hcross := cross_legCurve_ne (bookSchedule w) C.straightening E.margin_pos.le E.margin_le
      a ht'
    rw [hev] at hp hcross
    have hc := contDiff_centres_time (bookSchedule w)
    have hΛ := (contDiff_laneMap hc (faceCorners (bookFlips w)[a.1.1] a.2)).differentiable
      (by simp)
    rw [fderiv_comp _ (E.contDiff_map.differentiable (by simp) _) (hΛ _),
      ContinuousLinearMap.coe_comp]
    refine Injective.comp ?_ ?_
    · have hneg := E.isMoved.det3_screen_neg (E.contDiff_correct.differentiable (by simp))
        E.det_correct E.one_sub_pos hp
      exact injective_of_det3_ne hneg.ne
    · refine injective_of_det3_ne ?_
      rw [det3_laneMap _ (hc.differentiable (by simp) _)]
      exact hcross
  upright m := E.isColumned.upright E.isMoved E.seamRoom_pos E.margin_le m
  plaque_mem m q hq := E.isColumned.plaque_mem E.isMoved E.seamRoom_pos E.margin_le m hq
  plaque_apart m m' q hq q' hq' :=
    E.isColumned.plaque_apart E.isMoved E.seamRoom_pos E.margin_le m m' hq hq'
  slot_contDiff k := contDiff_seamSlot (bookSchedule w) C.duration_pos C.duration_lt k
  slot_mem k z hz := seamSlot_mem (bookSchedule w) E.margin_pos.le E.margin_lt
    E.seamTime_le_quarter E.depth_le k hz
  slot_end k top := exists_slot_end (bookSchedule w) E.seam_still E.margin_pos.le col
    E.seamTime_pos le_rfl E.margin_lt E.seamTime_le_quarter E.depth_le hslot k top
  leg_mem a t ht hne := by
    obtain ⟨hI, hO⟩ := legCurve_time_mem (bookSchedule w) C.straightening
      E.margin_le a ht
    obtain ⟨h₁, h₂, h₃⟩ := E.map_mem (E.legCurve_mem a ht)
      ⟨E.margin_pos.le.trans hI.1, hI.2.trans (by linarith [E.margin_pos])⟩
    exact ⟨⟨h₁, h₂⟩, h₃ (hO hne)⟩
  immersed p t ht := E.immersed p ht
  avoids p t ht m q hq he := E.avoids hclear p ht m hq he
  curves_apart p p' t ht t' ht' he := E.curves_apart p p' ht ht' he
  free_end a ha := exists_free_end (bookSchedule w) E.seam_still E.closes E.margin_pos.le
    E.margin_le col obj E.isMoved E.seamTime_pos le_rfl E.margin_lt E.seamTime_le_quarter
    E.seamRoom_pos E.saturation_pos C.duration_pos C.duration_lt E.seam_apart E.depth_le hfirst
    hlast ha
  covered top p hp := exists_covered (bookSchedule w) E.seam_still E.closes E.margin_pos.le
    E.margin_le col E.isMoved E.seamTime_pos le_rfl E.margin_lt E.seamTime_le_quarter
    E.seamRoom_pos E.saturation_pos C.duration_pos C.duration_lt E.seam_apart E.depth_le
    E.isShownBook.cover top hp

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end

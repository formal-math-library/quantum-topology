/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferLegs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowGerm
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowRatio

/-!
# The germs of the windows of a book

On the screen of a book the curves at a coupon are the moved legs of its window, changed in depth
only, and then run to their levels at the times of the straight picture.  The parameters of the
moves suit the lines of the plans.  So wherever the other curves pass the band of a window beside
it, the window has a germ that follows its plan, and its coupon is seen over no other curve.

## Main definitions

* `Cell.BookScene.curve`: the curves on the screen.

## Main results

* `Cell.BookChoices.isWindowStaged`, `Cell.BookChoices.windowReach_lt`: the parameters of a window.
* `Cell.BookScene.isShownWindow`: the curves at a coupon are the moved legs.
* `Cell.BookScene.exists_windowGerm`, `Cell.BookScene.plaque_snd`,
  `Cell.BookScene.window_avoids`: the germ and its coupon.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (state staged stage IsStagedRatio)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Flip bookFlips bookWord bookSchedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary leg isUpper square)
open MoveBall (solid squeezeTo)
open Coordinates (screen columnScreen columnDepth)

universe v u

/-- The strand of a face is beyond the squeeze of its window, on the side of its leg. -/
theorem rate_le_of_mem_laneTimes {n N : ℕ} {l : List (Flip (Vertex n) N)} {ε : ℝ}
    {a : Fin l.length × Fin 4} {t : ℝ} (ht : t ∈ laneTimes l ε a) :
    MoveBall.rate / 12 ≤ outward (isUpper (l[a.1.1].order.symm a.2)) *
      ((l.length : ℝ) * t - (a.1.1 + 1 / 2)) := by
  obtain ⟨m, j⟩ := a
  have e : outward (isUpper (l[m.1].order.symm j)) = -sense l[m.1] j := by
    cases h : isUpper (l[m.1].order.symm j) <;> simp [sense, h, outward]
  rw [e]
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [sense_lowerFace]
    linarith [(mem_laneTimes_lower.1 ht).2]
  · rw [sense_upperFace]
    linarith [(mem_laneTimes_upper.1 ht).1]

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}

/-! ### The parameters -/

namespace BookChoices

variable (C : BookChoices s slack) (k : Fin (bookFlips w).length)

theorem windowLine_move : windowLine (bookFlips w)[k.1].order (C.move k) = s.line k :=
  funext fun j => windowLine_eq _ _ j

/-- **The parameters of a window suit its lines**, with any directions and sides that are those
of the lines. -/
theorem isWindowStaged {up : Fin 4 → Fin 3 → Bool} {right : Fin 4 → Fin 2 → Bool}
    (hup : ∀ j m, 0 < outward (up j m) *
      (state (s.forms k) (s.line k j) (Diagram.segState m)).2.2)
    (hright : ∀ j, 0 < outward (right j 0) * (state (s.forms k) (s.line k j) 3).2.1 ∧
      0 < outward (right j 1) * (state (s.forms k) (s.line k j) 1).2.1) :
    ∃ turnTime, IsWindowStaged (bookFlips w)[k.1].order (C.move k) up right 1 (C.low k)
      (C.high k) (C.small k) (C.edge k) turnTime C.inner := by
  obtain ⟨turnTime, hT⟩ := C.staged k
  have hl := C.windowLine_move k
  refine ⟨turnTime,
    { one_le_margin := le_rfl
      low_pos := C.low_pos k
      ratio := by rw [hl]; exact hT
      up_spec := fun j m => by rw [hl]; exact hup j m
      right_spec := fun j => by rw [hl]; exact hright j
      last := ⟨s.rowFactor k 4 * outward (bookFlips w)[k.1].positive,
        mul_ne_zero (s.rowFactor_pos k 4 le_rfl).ne' ?_,
        fun v => (congrArg Prod.snd (s.state_four k v)).trans (mul_assoc _ _ _).symm⟩
      start_le := C.start_le k
      inner := C.isInner k
      inner_le := C.inner_le k
      inner_lt := fun j i hi hodd => by rw [hl]; exact C.inner_lt k j i hi hodd
      flat := C.flat k }⟩
  cases (bookFlips w)[k.1].positive <;> simp [outward]

/-- **The legs of a window are seen within the slack across** in its band. -/
theorem windowReach_lt :
    windowReach (bookFlips w)[k.1].order (C.move k) (C.edge k) C.inner < slack := by
  rw [windowReach, windowStop, C.windowLine_move k]
  exact C.reach_lt k

/-- A point of a leg within its spider is in the part of the picture in its window. -/
theorem leg_mem_windowPart (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spider ((centres (bookWord w) ∘ (bookSchedule w).time)
        (((k.1 : ℝ) + 1 / 2) / (bookFlips w).length)) (bookFlips w)[k.1] (C.straighten k)
      (bookFlips w).length k (leg j t) ∈ windowPart (bookSchedule w) C.straighten k := by
  obtain ⟨hq, htime⟩ := spider_mem_window (bookSchedule w) C.straightening k
    (MoveBall.leg_mem_solid j ht)
  exact ⟨Or.inl (mem_iUnion.2 ⟨k, leg j t, Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩), rfl⟩),
    hq, htime.trans (by norm_num)⟩

end BookChoices

/-! ### The screen -/

namespace BookScene

variable {C : BookChoices s slack} (E : BookScene C)

/-- **The curves on the screen of a book**: the legs, shown, and the slots. -/
abbrev curve : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n → ℝ → ℝ × ℝ × ℝ :=
  shownCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten C.depth
    E.margin E.map E.slot

/-- Next to the middle of a flip only the columns correct the moved picture. -/
theorem map_eq_columnScreen (k : Fin (bookFlips w).length) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ straightSupport (bookSchedule w) C.straighten)
    (ht : |((bookFlips w).length : ℝ) * p.2.2 - (k.1 + 1 / 2)| ≤ 1 / 20) :
    E.map p = columnScreen n E.margin C.point
      (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration
      (screen n E.margin (E.moves p)) := by
  refine Coordinates.flatScreen_of_still n E.margin _ _ _ _ _ _ _ _ _ _ E.seamRoom_pos
    E.seamTime_pos E.seamTime_le_quarter (Or.inl ?_)
  rw [Function.comp_apply, Coordinates.screenTime_screen n E.one_sub_pos.ne']
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hε := E.seamTime_le
  rw [le_div_iff₀ (by positivity)] at hε
  obtain ⟨k', hk'⟩ : ∃ k' : Fin (bookFlips w).length,
      |((bookFlips w).length : ℝ) * (E.moves p).2.2 - (k'.1 + 1 / 2)| ≤ 1 / 20 := by
    rcases E.isMoved.time_cases p hp with e | ⟨k', hk'⟩
    · exact ⟨k, e ▸ ht⟩
    · exact ⟨k', hk'.le⟩
  obtain ⟨h₀, h₁⟩ := abs_le.1 hk'
  have hk : (k'.1 : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast k'.isLt
  refine ⟨le_of_mul_le_mul_left ?_ hF, le_of_mul_le_mul_left ?_ hF⟩ <;>
    linarith [(Nat.cast_nonneg k'.1 : (0 : ℝ) ≤ k'.1)]

include E in
/-- **Next to its face a moved leg keeps its time.** -/
theorem moved_leg_time (k : Fin (bookFlips w).length) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (19 / 20 : ℝ) 1) :
    let p := spider ((centres (bookWord w) ∘ (bookSchedule w).time)
      (((k.1 : ℝ) + 1 / 2) / (bookFlips w).length)) (bookFlips w)[k.1] (C.straighten k)
      (bookFlips w).length k (leg j t)
    (E.moves p).2.2 = p.2.2 := by
  intro p
  set B := C.move k
  set S := C.straighten k
  set σ := (bookFlips w)[k.1].order
  have hB := C.isWindowMove k
  rw [(E.isMoved.eventually_move k p
    (C.leg_mem_windowPart k j ⟨le_trans (by norm_num) ht.1, ht.2⟩)).self_of_nhds]
  set v := S (Cell.slot σ (leg j t)) with hv
  have hp : p = toSpace (place (quadCorner (bookSchedule w) k) v)
      (windowTime (bookFlips w).length k v) := spider_eq (bookSchedule w) k _
  suffices h : squeezeTo B.factor 1 v = v ∧
      (staged B.forms B.ratio B.range 1 (B.frame v)).2.2 = (B.frame v).2.2 by
    rw [hp, apply_one_height hB, h.1, h.2, frame_snd_snd hB]
    simp only [toSpace, windowTime, Prod.snd_zero]
    ring
  have hη : C.tol ≤ 1 / 400 := C.tol_le.trans (by norm_num)
  have ht' : t ∈ Icc (12 / 17 : ℝ) 1 := ⟨le_trans (by norm_num) ht.1, ht.2⟩
  rcases le_total (legShare t) (1 - 4 * C.tol) with hc | hc
  · have hsh : 19 / 20 ≤ legShare t := by simp only [legShare]; linarith [ht.1]
    have hve : v = Cell.slot σ (leg j t) := C.fixed k _ fun a => by
      rw [slot_leg _ j ht'.1, MoveBall.bary_smul_leg_one]
      split <;> linarith [C.tol_pos]
    have hv' : v = legShare t • leg (σ.symm j) 1 := hve.trans (slot_leg σ j ht'.1)
    refine ⟨?_, ?_⟩
    · rw [hve, squeezeTo_slot_leg _ j _ ht'.1, squeezedShare_eq_legShare _ hsh,
        slot_leg σ j ht'.1]
    · obtain ⟨turnTime, hT⟩ := C.staged k
      have hl : B.frame (leg (σ.symm j) 1) = s.line k j :=
        congrFun (C.windowLine_move k) j
      rw [hv', map_smul, hl]
      refine congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) ((hT.pass j).line_top _ (by linarith) ?_)
      refine (hT.high_le_edge j).trans ?_
      have e := abs_windowLine hB j
      rw [C.windowLine_move k] at e
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < legShare t), e]
      have h0 : 0 < B.height := hB.height_pos
      have h1 : B.corner * B.height ≤ 1 / 6 * B.height :=
        mul_le_mul_of_nonneg_right hB.corner_le h0.le
      have h2 : (2 * C.edge k + 8) * C.range < B.corner * B.height := C.flat k
      have h3 : 19 / 20 * B.height ≤ legShare t * B.height :=
        mul_le_mul_of_nonneg_right hsh h0.le
      linarith [hT.range_le_edge, C.range_pos]
  · obtain ⟨h₁, h₂⟩ := straighten_leg_near_end σ j (C.near k) hη ht' hc
    exact ⟨MoveBall.squeezeTo_eq_self _ _ h₂.le,
      congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (staged_eq_self hB (C.far k j v h₁).le)⟩

include E in
/-- **Beyond a spider a moved strand keeps its time.** -/
theorem moved_lane_time {a : Fin (bookFlips w).length × Fin 4} {t : ℝ}
    (ht : t ∈ laneTimes (bookFlips w) E.margin a) :
    (E.moves (toSpace (centroid ((centres (bookWord w) ∘ (bookSchedule w).time) t)
      ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true)) t)).2.2 = t := by
  obtain ⟨m, j⟩ := a
  have hsupp := lane_mem_straightSupport (bookSchedule w) (S := C.straighten) E.margin_pos.le ht
  set hr := bookSchedule w
  set p := toSpace (centroid ((centres (bookWord w) ∘ hr.time) t)
    ((bookFlips w)[m.1].vertex ∘ j.succAbove, true)) t with hpdef
  rcases em (∃ q, p ∈ windowPart hr C.straighten q) with ⟨q, hq⟩ | hno
  swap
  · rw [(E.isMoved.eventually_rest p hsupp fun q hq => hno ⟨q, hq⟩).self_of_nhds]
    rfl
  obtain ⟨-, hin, hwin⟩ := hq
  change _ ∈ _ '' solid at hin
  change |((bookFlips w).length : ℝ) * t - _| ≤ _ at hwin
  obtain rfl : q = m := by
    by_contra hne
    exact lane_notMem_window hr E.margin_pos.le ht hne hwin hin
  rw [(E.isMoved.eventually_move q p ⟨hsupp, hin, hwin⟩).self_of_nhds, hpdef,
    centres_time_of_window hr q (hwin.trans (by norm_num)), centroid_eq_legEnd]
  rw [(apply_one_lane (C.isWindowMove q) j
    (C.far q j _ (by simp [C.tol_pos.le])) (rate_le_of_mem_laneTimes ht)).2]
  rfl

/-- **The curves at a coupon are the moved legs**, changed in depth only, and then run to their
levels at the times of the straight picture. -/
theorem isShownWindow (k : Fin (bookFlips w).length) :
    IsShownWindow (bookSchedule w) k (C.move k) (C.straighten k) C.tol (C.depth k) E.margin
      E.depthShift (fun j => faceLevel (bookFlips w) E.margin (k, j))
      fun j => E.curve (.inl (k, j)) := by
  set hr := bookSchedule w
  set c := centres (bookWord w) ∘ hr.time
  have hδ := (C.straightening k).pos
  refine
    { straightening := ⟨_, C.straightening k⟩
      id_inner := C.fixed k
      near := C.near k
      height_ne := C.height_deriv_ne k
      eta_le := C.tol_le.trans (by norm_num)
      eps_lt := E.margin_lt_half
      far := C.far k
      contDiff := fun j => E.contDiff_map.comp (E.isShownBook.contDiff_legCurve (k, j))
      spider_eq := fun j u hu => ?_
      lane_height := fun j u hu => ?_
      gap := fun j => faceLevel_gap (valid_flip hr) E.margin_le (k, j) }
  · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (legCut_mem hδ).2.le⟩
    have hpart := C.leg_mem_windowPart k j hu'
    show E.map (legCurve c (bookFlips w) C.straighten C.depth E.margin (k, j) u) = _
    rw [show legCurve c (bookFlips w) C.straighten C.depth E.margin (k, j) u = _ from if_pos hu.2,
      E.map_eq_columnScreen k hpart.1 hpart.2.2, (E.isMoved.eventually_move k _ hpart).self_of_nhds,
      centres_time_middle (bookSchedule w) k]
    rfl
  · have hu' : u ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_trans (by norm_num) (legCut_mem hδ).1) hu.1, hu.2⟩
    show (screen n E.margin
      (E.moves (legCurve c (bookFlips w) C.straighten C.depth E.margin (k, j) u))).2.2 = _
    have htime : (legCurve c (bookFlips w) C.straighten C.depth E.margin (k, j) u).2.2 =
        branchTime (bookFlips w)[k.1] (C.straighten k) (bookFlips w).length k.1 j (C.depth k)
          (faceLevel (bookFlips w) E.margin (k, j)) u :=
      congrArg (fun x : ℝ × ℝ × ℝ => x.2.2)
        (E.isShownBook.eventually_legCurve_lane (k, j) hu.1).self_of_nhds
    suffices h : (E.moves (legCurve c (bookFlips w) C.straighten C.depth E.margin (k, j) u)).2.2 =
        (legCurve c (bookFlips w) C.straighten C.depth E.margin (k, j) u).2.2 by
      rw [← htime, ← h]
      rfl
    rcases legCurve_cases hr C.straightening E.margin_le (k, j) hu' with
      ⟨t', ht', e, he, hlt⟩ | ⟨-, t, ht, -, e⟩
    · rw [e]
      refine E.moved_leg_time k j ⟨(legCut_mem hδ).1.trans ?_, ht'.2.le⟩
      rcases le_or_gt u (legCut (C.depth k)) with h | h
      · exact hu.1.trans (he h).ge
      · exact (hlt h).le
    · rw [e]
      exact E.moved_lane_time ht

include E in
/-- **The coupon of a window is seen as the moved square.** -/
theorem plaque_snd (k : Fin (bookFlips w).length) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    let q' : ℝ × ℝ := (q.1, if (bookFlips w)[k.1].positive then q.2 else 1 - q.2)
    q' ∈ unitSquare ∧ (shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
        C.straighten E.map k q).2 =
      (screen n E.margin ((C.move k).apply 1
        (spider (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) (bookFlips w)[k.1]
          (C.straighten k) (bookFlips w).length k (square q')))).2 := by
  intro q'
  have hq' : q' ∈ unitSquare := by
    obtain ⟨h₁, h₂, h₃⟩ := hq
    refine ⟨h₁, ?_⟩
    show (if (bookFlips w)[k.1].positive then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
    split_ifs <;> constructor <;> linarith
  refine ⟨hq', ?_⟩
  have hpart := square_mem_windowPart (hr := bookSchedule w)
    (fun m v hv => C.fixed m v fun i => le_trans (C.tol_le.trans (by norm_num)) (hv i)) k hq'
  rw [← (E.isColumned.upright E.isMoved (q := fun i => Coordinates.seamPoint n (.inl i))
    (m := Coordinates.seamSlope n) (η := E.saturation) E.seamRoom_pos E.margin_le k).2.2 q hq]
  show (E.map (spider ((centres (bookWord w) ∘ (bookSchedule w).time)
    (((k.1 : ℝ) + 1 / 2) / _)) _ _ _ _ (square q'))).2 = _
  rw [centres_time_middle (bookSchedule w) k,
    E.map_eq_columnScreen k hpart.1 hpart.2.2, (E.isMoved.eventually_move k _ hpart).self_of_nhds]
  rfl

/-! ### The germ and the coupon -/

variable {k : Fin (bookFlips w).length} {P : WindowPlan}
  (hP : HasPlannedLines (s.forms k) (s.line k) P)
  {place : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n → ℝ}
  (hbeside : IsBesideWindow n E.margin (C.move k) (C.edge k)
    (windowReach (bookFlips w)[k.1].order (C.move k) (C.edge k) C.inner) E.curve
    (fun j => .inl (k, j)) place)

include hP hbeside

/-- **The germ of a window**: it follows the plan of its lines and ends at the coupon where the
curves of the window begin. -/
theorem exists_windowGerm {C' : Type u} [Category.{v} C'] [MonoidalCategory C']
    [RightRigidCategory C'] {A A' : Boundary C'} {D : Diagram A A'}
    (Q : D.ShowsPieces E.curve) (hproper : P.IsProper) :
    ∃ G : D.StagedGerm, IsPlanned G P ∧
      (∀ j, (G.leg j).ribbon = Q.ribbon (.inl (k, j)) ∧
        (G.leg j).forward = Q.forward (.inl (k, j)) ∧
        G.couponEnd j = Q.time (.inl (k, j)) 0) ∧
      G.centre = windowCentre n E.margin (C.move k) ∧ G.scale = windowScale n E.margin ∧
      Icc (G.rowHeight false 0) (G.rowHeight true 0) =
        windowBand n E.margin (C.move k) (C.edge k) := by
  obtain ⟨turnTime, hT⟩ := C.isWindowStaged k hP.up_spec hP.right_spec
  have hB := C.isWindowMove k
  have hW := E.isShownWindow k
  refine ⟨windowGerm Q hB hW hT hbeside, HasPlannedLines.isPlanned ?_ hproper,
    fun j => ⟨rfl, rfl, windowGerm_couponEnd Q hB hW hT hbeside j⟩, rfl, rfl,
    windowPlaces_band Q hB hW hT⟩
  show HasPlannedLines (s.forms k) (windowLine (bookFlips w)[k.1].order (C.move k)) P
  rwa [C.windowLine_move k]

/-- **The coupon of a window is seen over no other curve**, and over a leg only where this
begins. -/
theorem window_avoids {p : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : (E.curve p t).2 = (shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time)
      (bookFlips w) C.straighten E.map k q).2) :
    ∃ j, p = .inl (k, j) ∧ t = 0 := by
  obtain ⟨turnTime, hT⟩ := C.isWindowStaged k hP.up_spec hP.right_spec
  obtain ⟨hq', hsq⟩ := E.plaque_snd k hq
  exact Cell.window_avoids (C.isWindowMove k) (E.isShownWindow k) hT hbeside ht hq' (he.trans hsq)

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end

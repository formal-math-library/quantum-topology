/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Windows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Joins
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegRegimes

/-!
# The curves of the straight picture are apart

At a time the middles of the triangles of the table are apart, and those of the triangles that a
flip does not change are outside its quadrilateral.  A spider is injective, and it reaches the
middle of a face no later than the face.  So two legs continued to their levels meet only where
they are joined, at the level.

## Main results

* `Cell.legCurve_cases`: a point of a continued leg is on the spider or on the strand beyond it.
* `Cell.legCurve_eq_legCurve`: the continued legs meet only at joins.
* `Cell.straightPoint_legCurve_mem`: they are inside the straight page.
-/

open Set Filter Function RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (Ordered Flip Schedule after InSpan IsStage)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary)
open MoveBall (solid baryRate)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)}

/-! ### The tables -/

/-- The triangle of a table that no flip of a stretch changes is the same at its ends. -/
theorem after_take_eq {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ l.length) {i : Fin N}
    (h : ∀ q (hq : q < l.length), k ≤ q → q < k' → ∀ b, l[q].pair b ≠ i) :
    after T (l.take k') i = after T (l.take k) i := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ p hp ih =>
    rw [Schedule.after_take_succ (Nat.lt_of_succ_le hk'),
      Flip.apply_of_ne _ _ (h p (Nat.lt_of_succ_le hk') hp p.lt_succ_self)]
    exact ih (Nat.le_of_succ_le hk') fun q hq h₁ h₂ => h q hq h₁ (h₂.trans p.lt_succ_self)

/-- The middles of the triangles of a stage are apart. -/
theorem centroid_injective {c : Fin n → ℂ} {T : Fin N → Ordered (Vertex n)} (h : IsStage c T) :
    Injective fun i => centroid c (T i) := fun _ j e =>
  (eq_of_centroid_eq_point h (Eq.trans e (centroid_eq_point c T j))).symm

variable (hr : Schedule W T l)

include hr in
/-- The flips of a schedule are valid. -/
theorem valid_flip (m : Fin l.length) : l[m.1].Valid (after T (l.take m.1)) :=
  hr.valid m.isLt

/-! ### A spider -/

/-- Points of the model over one point of the quadrilateral are on one fibre. -/
theorem along_eq_of_place_eq (k : Fin l.length) {u u' : ℝ × ℝ × ℝ} (hu : u ∈ solid)
    (hu' : u' ∈ solid) (e : place (quadCorner hr k) u = place (quadCorner hr k) u') :
    MoveBall.along (slope (hr.ratios k)) u (u'.2.2 - u.2.2) = u' :=
  along_of_proj_eq l[k.1].order (hr.ratios k) hu hu'
    (proj_eq_of_place_eq (isCut_quadCorner hr k) (linearIndependent_quadCorner hr k)
      (by rw [sum_fibrePoint_smul _ _ hu', sum_fibrePoint_smul _ _ hu, e]))

/-- The windows with equal times have equal vertical coordinates. -/
theorem windowTime_injective {F k : ℕ} (hF : 0 < F) {v v' : ℝ × ℝ × ℝ}
    (h : windowTime F k v = windowTime F k v') : v.2.2 = v'.2.2 := by
  have hF' : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
  simp only [windowTime, MoveBall.rate] at h
  field_simp at h
  linarith

section Spider

variable {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A spider in the corners of its quadrilateral. -/
theorem spider_eq (m : Fin l.length) (w : ℝ × ℝ × ℝ) :
    spider ((centres W ∘ hr.time) (((m.1 : ℝ) + 1 / 2) / l.length)) l[m.1] (S m) l.length m w =
      toSpace (place (quadCorner hr m) (S m (slot l[m.1].order w)))
        (windowTime l.length m (S m (slot l[m.1].order w))) := by
  rw [spider, spiderCorner_eq]

variable {δ : Fin l.length → ℝ}
  (hS : ∀ m, IsStraightening (slope (hr.ratios m)) (δ m) (S m))

include hS

/-- A spider is at a point of its quadrilateral, at a time in its window. -/
theorem spider_mem_window (m : Fin l.length) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) :
    let v := spider ((centres W ∘ hr.time) (((m.1 : ℝ) + 1 / 2) / l.length)) l[m.1] (S m)
      l.length m w
    straightPoint v ∈ place (quadCorner hr m) '' solid ∧
      |(l.length : ℝ) * v.2.2 - (m.1 + 1 / 2)| ≤ 1 / 200 := by
  intro v
  have hu := (hS m).bijOn.mapsTo (slot_mem_solid l[m.1].order hw)
  have e : v = _ := spider_eq hr m w
  refine ⟨⟨_, hu, ?_⟩, ?_⟩
  · rw [e]
    rfl
  · rw [e]
    exact (abs_windowTime_sub_le m hu).1

/-- **A spider is injective.** -/
theorem spider_injOn (m : Fin l.length) : InjOn
    (spider ((centres W ∘ hr.time) (((m.1 : ℝ) + 1 / 2) / l.length)) l[m.1] (S m) l.length m)
    solid := fun w hw w' hw' e => by
  have hu := (hS m).bijOn.mapsTo (slot_mem_solid l[m.1].order hw)
  have hu' := (hS m).bijOn.mapsTo (slot_mem_solid l[m.1].order hw')
  rw [spider_eq, spider_eq] at e
  have ep : place (quadCorner hr m) (S m (slot l[m.1].order w)) =
      place (quadCorner hr m) (S m (slot l[m.1].order w')) :=
    congrArg straightPoint e
  have h := along_eq_of_place_eq hr m hu hu' ep
  rw [windowTime_injective m.pos (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e), sub_self,
    MoveBall.along_zero] at h
  exact slot_injective _ ((hS m).bijOn.injOn (slot_mem_solid _ hw) (slot_mem_solid _ hw') h)

omit hS in
/-- The middle of a face in the model is on it. -/
theorem bary_slot_leg_one (m : Fin l.length) (j : Fin 4) :
    bary (slot l[m.1].order (DualModel.leg j 1)) (l[m.1].order.symm j) = 0 := by
  simp [bary_slot, TetraSystem.bary_leg_one]

/-- Straightened, the middle of a face stays. -/
theorem straightened_leg_one (m : Fin l.length) (j : Fin 4) :
    S m (slot l[m.1].order (DualModel.leg j 1)) = slot l[m.1].order (DualModel.leg j 1) :=
  (hS m).boundary _ (slot_mem_solid _ (MoveBall.leg_mem_solid j ⟨zero_le_one, le_rfl⟩)) _
    (bary_slot_leg_one m j)

/-- The middle of a face is at the edge of the window. -/
theorem windowTime_leg_one (m : Fin l.length) (j : Fin 4) :
    windowTime l.length m (slot l[m.1].order (DualModel.leg j 1)) =
      windowEdge l[m.1] l.length m j := by
  have h := rayTime_axis (F := l.length) (k := m.1) (j := j) l[m.1] (hS m)
    (s := 0) ⟨le_rfl, (hS m).pos.le⟩
  rw [mul_zero, add_zero] at h
  rw [← h, rayTime, show TetraSystem.inward j 0 0 0 = DualModel.leg j 1 by
    rw [TetraSystem.leg_eq_inward (by norm_num)]; norm_num, straightened_leg_one hr hS]

/-- **A spider reaches the middle of a face no later than the face.** -/
theorem eq_leg_one_of_spider_eq (m : Fin l.length) (j : Fin 4) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid)
    {s : ℝ} (hs : 0 ≤ sense l[m.1] j * (windowEdge l[m.1] l.length m j - s))
    (e : spider ((centres W ∘ hr.time) (((m.1 : ℝ) + 1 / 2) / l.length)) l[m.1] (S m) l.length m
      w = toSpace (legEnd hr m j) s) : w = DualModel.leg j 1 := by
  set ρ := l[m.1].order
  set u₀ := slot ρ (DualModel.leg j 1)
  have hu₀ : u₀ ∈ solid := slot_mem_solid ρ (MoveBall.leg_mem_solid j ⟨zero_le_one, le_rfl⟩)
  set u := S m (slot ρ w)
  have hu : u ∈ solid := (hS m).bijOn.mapsTo (slot_mem_solid ρ hw)
  rw [spider_eq] at e
  have h := along_eq_of_place_eq hr m hu₀ hu (congrArg straightPoint e).symm
  set d := u.2.2 - u₀.2.2
  have hb := hu (ρ.symm j)
  rw [← h, bary_along, bary_slot_leg_one, zero_add, baryRate_slope] at hb
  have hc := (hr.ratios m).pos (ρ.symm j)
  have hd : 0 ≤ sense l[m.1] j * d := by
    rw [sense]
    cases hup : DualModel.isUpper (ρ.symm j) <;> rw [hup] at hb <;>
      simp only [cond_true, cond_false] at hb <;> simp [ρ, hup, outward] <;> nlinarith
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  have ez : windowTime l.length m u = s := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
  have ht : s - windowEdge l[m.1] l.length m j = MoveBall.rate / 4 / l.length * d := by
    rw [← windowTime_leg_one hr hS, ← ez]
    show windowTime l.length m u - windowTime l.length m u₀ = _
    simp only [windowTime, d]
    ring
  have hκ : 0 < MoveBall.rate / 4 / (l.length : ℝ) :=
    div_pos (by norm_num [MoveBall.rate]) hF
  have hzero : sense l[m.1] j * d = 0 := by
    refine le_antisymm ?_ hd
    rw [show windowEdge l[m.1] l.length m j - s = -(MoveBall.rate / 4 / l.length * d) by
      linarith] at hs
    nlinarith
  have hd₀ : d = 0 := by
    rcases sense_eq_or l[m.1] j with hσ | hσ <;> rw [hσ] at hzero <;> linarith
  rw [hd₀, MoveBall.along_zero] at h
  exact slot_injective ρ ((hS m).bijOn.injOn (slot_mem_solid ρ hw) hu₀
    (h.symm.trans (straightened_leg_one hr hS m j).symm))

end Spider

/-! ### The strands beyond the spiders -/

/-- A point of the strand of a face is over the middle of its triangle. -/
theorem laneMap_faceCorners_axis (c : ℝ → Fin n → ℂ) (f : Flip (Vertex n) N) (j : Fin 4) (r : Bool)
    (s : ℝ) : laneMap c (faceCorners f j) (axisPoint s) =
      toSpace (centroid (c s) (f.vertex ∘ j.succAbove, r)) s :=
  laneMap_axis c (f.vertex ∘ j.succAbove, r) s

/-- The strand of a face beyond the edge of its window, up to the level. -/
def laneTimes (l : List (Flip (Vertex n) N)) (ε : ℝ) (a : Fin l.length × Fin 4) : Set ℝ :=
  {s | 0 ≤ sense l[a.1.1] a.2 * (windowEdge l[a.1.1] l.length a.1.1 a.2 - s) ∧
    0 ≤ sense l[a.1.1] a.2 * (s - faceLevel l ε a)}

variable {ε : ℝ} (hε : 0 ≤ ε)

include hr hε

/-- A lower strand is before its flip, and past the flips before at its triangle. -/
theorem lowerLane_facts {m : Fin l.length} {b : Bool} {s : ℝ}
    (hs : s ∈ laneTimes l ε (m, lowerFace l[m.1].order b)) :
    0 ≤ (l.length : ℝ) * s ∧ (l.length : ℝ) * s < m.1 + 1 / 2 ∧
      ∀ q (hq : q < l.length), q < m.1 → (l.length : ℝ) * s < q + 1 →
        ∀ b', l[q].pair b' ≠ l[m.1].pair b := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  obtain ⟨h₀, h₁⟩ := hs
  simp only [sense_lowerFace, one_mul, sub_nonneg, windowEdge] at h₀ h₁
  rw [le_div_iff₀ hF] at h₀
  have hκ : (0 : ℝ) < MoveBall.rate / 12 := by norm_num [MoveBall.rate]
  have hlt : (l.length : ℝ) * s < m.1 + 1 / 2 := by linarith
  rcases partner_lowerFace (valid_flip hr) m b with ⟨hn, hno⟩ | ⟨p, b', hn, -⟩
  · simp only [faceLevel, hn, Option.elim, sense_lowerFace, if_true] at h₁
    exact ⟨mul_nonneg hF.le (hε.trans h₁), hlt, fun q hq hqm _ b' => hno q hq b' hqm⟩
  · rw [(hn.faceLevel_eq (valid_flip hr) ε).2, div_le_iff₀ hF] at h₁
    refine ⟨?_, hlt, fun q hq hqm hsq b'' e => hn.2.2 q hq b'' ?_ hqm (e.trans hn.2.1)⟩
    · linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]
    · have : (p.1 : ℝ) < q := by linarith
      exact_mod_cast this

/-- An upper strand is after its flip, and short of the flips after at its triangle. -/
theorem upperLane_facts {m : Fin l.length} {b : Bool} {s : ℝ}
    (hs : s ∈ laneTimes l ε (m, upperFace l[m.1].order b)) :
    (l.length : ℝ) * s ≤ l.length ∧ (m.1 : ℝ) + 1 / 2 < l.length * s ∧
      ∀ q (hq : q < l.length), m.1 < q → (q : ℝ) < l.length * s →
        ∀ b', l[q].pair b' ≠ l[m.1].pair b := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  obtain ⟨h₀, h₁⟩ := hs
  simp only [sense_upperFace, neg_mul, one_mul, neg_sub, sub_nonneg, windowEdge] at h₀ h₁
  rw [div_le_iff₀ hF] at h₀
  have hκ : (0 : ℝ) < MoveBall.rate / 12 := by norm_num [MoveBall.rate]
  have hlt : (m.1 : ℝ) + 1 / 2 < l.length * s := by linarith
  rcases partner_upperFace (valid_flip hr) m b with ⟨hn, hno⟩ | ⟨p, b', hn, -⟩
  · simp only [faceLevel, hn, Option.elim, sense_upperFace, show (-1 : ℝ) ≠ 1 by norm_num,
      if_false] at h₁
    exact ⟨mul_le_of_le_one_right hF.le (by linarith), hlt,
      fun q hq hqm _ b' => hno q hq b' hqm⟩
  · rw [(hn.faceLevel_eq (valid_flip hr) ε).1, le_div_iff₀ hF] at h₁
    have hm : (m.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast m.isLt
    refine ⟨by linarith, hlt, fun q hq hqm hsq => absurd hsq ?_⟩
    have : (m.1 : ℝ) + 1 ≤ q := by exact_mod_cast hqm
    linarith

/-- The triangle of a lower strand in the tables of its times. -/
theorem after_lowerLane {m : Fin l.length} {b : Bool} {s : ℝ}
    (hs : s ∈ laneTimes l ε (m, lowerFace l[m.1].order b)) {k : ℕ} (hk : k ≤ m.1)
    (hks : (l.length : ℝ) * s < k + 1) :
    after T (l.take k) (l[m.1].pair b) = l[m.1].lower b := by
  obtain ⟨-, -, hno⟩ := lowerLane_facts hr hε hs
  refine (after_take_eq hk m.isLt.le fun q hq h₁ h₂ => hno q hq h₂ ?_).symm.trans
    ((valid_flip hr m).eq_lower b)
  have : (k : ℝ) ≤ q := Nat.cast_le.2 h₁
  linarith

/-- The triangle of an upper strand in the tables of its times. -/
theorem after_upperLane {m : Fin l.length} {b : Bool} {s : ℝ}
    (hs : s ∈ laneTimes l ε (m, upperFace l[m.1].order b)) {k : ℕ} (hk : m.1 < k)
    (hkl : k ≤ l.length) (hks : (k : ℝ) < l.length * s + 1) :
    after T (l.take k) (l[m.1].pair b) = l[m.1].upper b := by
  obtain ⟨-, -, hno⟩ := upperLane_facts hr hε hs
  have hsucc : after T (l.take k) (l[m.1].pair b) = after T (l.take (m.1 + 1)) (l[m.1].pair b) :=
    after_take_eq hk hkl fun q hq h₁ h₂ => hno q hq h₁ (by
      have : (q : ℝ) + 1 ≤ k := by exact_mod_cast h₂
      linarith)
  rw [hsucc, Schedule.after_take_succ m.isLt, Flip.apply_pair (valid_flip hr m).pair_ne]

/-- **A strand is in the table of its time**: its triangle, the side and the corners. -/
theorem exists_table {m : Fin l.length} {j : Fin 4} {s : ℝ} (hs : s ∈ laneTimes l ε (m, j)) :
    ∃ k ≤ l.length, k = ⌊(l.length : ℝ) * s + 1 / 2⌋₊ ∧ InSpan l.length k s ∧
      ∃ b : Bool, centroid ((centres W ∘ hr.time) s)
          (after T (l.take k) (l[m.1].pair b)) =
        centroid ((centres W ∘ hr.time) s) (l[m.1].vertex ∘ j.succAbove, true) ∧
      ((k ≤ m.1 ∧ j = lowerFace l[m.1].order b) ∨
        (m.1 < k ∧ j = upperFace l[m.1].order b)) := by
  set k := ⌊(l.length : ℝ) * s + 1 / 2⌋₊
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨h₀, h₁, -⟩ := lowerLane_facts hr hε hs
    have hk₁ := Nat.floor_le (show 0 ≤ (l.length : ℝ) * s + 1 / 2 by linarith)
    have hk₂ := Nat.lt_floor_add_one ((l.length : ℝ) * s + 1 / 2)
    have hkm : k ≤ m.1 := by
      have : (k : ℝ) < m.1 + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    refine ⟨k, hkm.trans m.isLt.le, rfl, ⟨Or.inr (by linarith), Or.inr (by linarith)⟩, b, ?_,
      Or.inl ⟨hkm, rfl⟩⟩
    rw [after_lowerLane hr hε hs hkm (by linarith)]
    rfl
  · obtain ⟨h₀, h₁, -⟩ := upperLane_facts hr hε hs
    have hpos : 0 ≤ (l.length : ℝ) * s + 1 / 2 := by
      linarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)]
    have hk₁ := Nat.floor_le hpos
    have hk₂ := Nat.lt_floor_add_one ((l.length : ℝ) * s + 1 / 2)
    have hmk : m.1 < k := Nat.succ_le_iff.1 (Nat.le_floor (by push_cast; linarith))
    have hkl : k ≤ l.length := by
      have : (k : ℝ) < l.length + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    refine ⟨k, hkl, rfl, ⟨Or.inr (by linarith), Or.inr (by linarith)⟩, b, ?_,
      Or.inr ⟨hmk, rfl⟩⟩
    rw [after_upperLane hr hε hs hmk hkl (by linarith)]
    rfl

/-- **A strand is outside the windows of the other flips.** -/
theorem lane_notMem_window {a : Fin l.length × Fin 4} {s : ℝ} (hs : s ∈ laneTimes l ε a)
    {q : Fin l.length} (hq : q ≠ a.1) (hw : |(l.length : ℝ) * s - (q.1 + 1 / 2)| ≤ 1 / 20) :
    centroid ((centres W ∘ hr.time) s) (l[a.1.1].vertex ∘ a.2.succAbove, true) ∉
      place (quadCorner hr q) '' solid := by
  obtain ⟨m, j⟩ := a
  obtain ⟨w₀, w₁⟩ := abs_le.1 hw
  rw [centres_time_of_window hr q (hw.trans (by norm_num))]
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨-, h₁, hno⟩ := lowerLane_facts hr hε hs
    have hqm : q.1 < m.1 := by
      refine lt_of_le_of_ne ?_ (Fin.val_ne_of_ne hq)
      have : (q.1 : ℝ) < m.1 + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hout := centroid_notMem_place hr q (i := l[m.1].pair b)
      (hno q.1 q.isLt hqm (by linarith))
    rw [after_lowerLane hr hε hs hqm.le (by linarith)] at hout
    exact hout
  · obtain ⟨-, h₁, hno⟩ := upperLane_facts hr hε hs
    have hqm : m.1 < q.1 := by
      refine lt_of_le_of_ne ?_ (Fin.val_ne_of_ne hq).symm
      have : (m.1 : ℝ) < q.1 + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hq' := hno q.1 q.isLt hqm (by linarith)
    have hout := centroid_notMem_place hr q (i := l[m.1].pair b) hq'
    rw [← Flip.apply_of_ne _ (after T (l.take q.1)) hq', ← Schedule.after_take_succ q.isLt,
      after_upperLane hr hε hs (k := q.1 + 1) (Nat.lt_succ_of_lt hqm) q.isLt
        (by push_cast; linarith)] at hout
    exact hout

/-- A lower and an upper strand with one triangle at one time are joined, at the level. -/
theorem partner_of_lane {m m' : Fin l.length} {b b' : Bool} {s : ℝ}
    (hs : s ∈ laneTimes l ε (m, lowerFace l[m.1].order b))
    (hs' : s ∈ laneTimes l ε (m', upperFace l[m'.1].order b'))
    (hi : l[m.1].pair b = l[m'.1].pair b') :
    partner l (m, lowerFace l[m.1].order b) = some (m', upperFace l[m'.1].order b') ∧
      s = faceLevel l ε (m, lowerFace l[m.1].order b) ∧
      s = faceLevel l ε (m', upperFace l[m'.1].order b') := by
  obtain ⟨-, h₁, hno⟩ := lowerLane_facts hr hε hs
  obtain ⟨-, h₁', hno'⟩ := upperLane_facts hr hε hs'
  have hlt : m'.1 < m.1 := by
    have : (m'.1 : ℝ) < m.1 := by linarith
    exact_mod_cast this
  have hn : IsNext l m' m b' b := ⟨hlt, hi, fun p hp b'' hp₁ hp₂ e => by
    rcases lt_or_ge (p : ℝ) (l.length * s) with h | h
    · exact hno' p hp hp₁ h b'' e
    · exact hno p hp hp₂ (by linarith) b'' (e.trans hi.symm)⟩
  obtain ⟨eu, el⟩ := hn.faceLevel_eq (valid_flip hr) ε
  have hlo := hs.2
  have hup := hs'.2
  simp only [sense_lowerFace, sense_upperFace, one_mul, neg_mul, neg_sub, sub_nonneg] at hlo hup
  rw [el] at hlo ⊢
  rw [eu] at hup ⊢
  exact ⟨(partner_eq_some (valid_flip hr)).2 hn.isJoined.symm, le_antisymm hup hlo,
    le_antisymm hup hlo⟩

/-- **Two strands meet only at a join.** -/
theorem eq_or_partner_of_lane {a a' : Fin l.length × Fin 4} {s : ℝ} (hs : s ∈ laneTimes l ε a)
    (hs' : s ∈ laneTimes l ε a')
    (e : centroid ((centres W ∘ hr.time) s) (l[a.1.1].vertex ∘ a.2.succAbove, true) =
      centroid ((centres W ∘ hr.time) s) (l[a'.1.1].vertex ∘ a'.2.succAbove, true)) :
    a = a' ∨ (partner l a = some a' ∧ s = faceLevel l ε a ∧ s = faceLevel l ε a') := by
  obtain ⟨m, j⟩ := a
  obtain ⟨m', j'⟩ := a'
  obtain ⟨k, hk, hkdef, hspan, b, hb, hside⟩ := exists_table hr hε hs
  obtain ⟨k', -, hkdef', -, b', hb', hside'⟩ := exists_table hr hε hs'
  obtain rfl : k' = k := hkdef'.trans hkdef.symm
  have hi : l[m.1].pair b = l[m'.1].pair b' :=
    centroid_injective (hr.isStage_time hk hspan) (hb.trans (e.trans hb'.symm))
  rcases hside with ⟨hm, rfl⟩ | ⟨hm, rfl⟩ <;> rcases hside' with ⟨hm', rfl⟩ | ⟨hm', rfl⟩
  · obtain ⟨-, h₁, hno⟩ := lowerLane_facts hr hε hs
    obtain ⟨-, h₁', hno'⟩ := lowerLane_facts hr hε hs'
    rcases lt_trichotomy m.1 m'.1 with h | h | h
    · exact absurd hi (hno' m.1 m.isLt h (by linarith) b)
    · obtain rfl := Fin.ext h
      rw [pair_inj (valid_flip hr) m hi]
      exact Or.inl rfl
    · exact absurd hi.symm (hno m'.1 m'.isLt h (by linarith) b')
  · exact Or.inr (partner_of_lane hr hε hs hs' hi)
  · obtain ⟨hp, e₁, e₂⟩ := partner_of_lane hr hε hs' hs hi.symm
    exact Or.inr ⟨partner_symm (valid_flip hr) hp, e₂, e₁⟩
  · obtain ⟨-, h₁, hno⟩ := upperLane_facts hr hε hs
    obtain ⟨-, h₁', hno'⟩ := upperLane_facts hr hε hs'
    rcases lt_trichotomy m.1 m'.1 with h | h | h
    · exact absurd hi.symm (hno m'.1 m'.isLt h (by linarith) b')
    · obtain rfl := Fin.ext h
      rw [pair_inj (valid_flip hr) m hi]
      exact Or.inl rfl
    · exact absurd hi (hno' m.1 m.isLt h (by linarith) b)

/-! ### The continued legs -/

variable {δ : Fin l.length → ℝ} {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hS : ∀ m, IsStraightening (slope (hr.ratios m)) (δ m) (S m))
  (hε' : ε ≤ 1 / (4 * l.length))

include hS hε'

omit hε in
/-- Beyond the cut the time of a continued leg runs strictly to the level. -/
theorem strictAntiOn_branchTime (a : Fin l.length × Fin 4) :
    StrictAntiOn (fun t => sense l[a.1.1] a.2 *
      branchTime l[a.1.1] (S a.1) l.length a.1.1 a.2 (δ a.1) (faceLevel l ε a) t)
      (Icc (legCut (δ a.1)) 1) := by
  have hθ := contDiff_branchTime (f := l[a.1.1]) (F := l.length) (k := a.1.1) (j := a.2)
    (δ := δ a.1) (L := faceLevel l ε a) (hS a.1).contDiff
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hθ.continuous.const_mul _).continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  rw [deriv_const_mul _ (hθ.differentiable (by simp) _)]
  exact deriv_branchTime_neg (r := hr.ratios a.1) (hS a.1) a.1.pos
    (faceLevel_gap (valid_flip hr) hε' a) (Ioo_subset_Icc_self ht)

omit hε in
/-- **A point of a continued leg** is on the spider, at the parameter itself or beyond the cut,
or on the strand beyond the spider. -/
theorem legCurve_cases (a : Fin l.length × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ t' ∈ Ico (0 : ℝ) 1, legCurve (centres W ∘ hr.time) l S δ ε a t =
        spider ((centres W ∘ hr.time) (((a.1.1 : ℝ) + 1 / 2) / l.length)) l[a.1.1] (S a.1)
          l.length a.1 (DualModel.leg a.2 t') ∧
      (t ≤ legCut (δ a.1) → t' = t) ∧ (legCut (δ a.1) < t → legCut (δ a.1) < t')) ∨
    (legCut (δ a.1) < t ∧ ∃ s ∈ laneTimes l ε a,
      s = branchTime l[a.1.1] (S a.1) l.length a.1.1 a.2 (δ a.1) (faceLevel l ε a) t ∧
      legCurve (centres W ∘ hr.time) l S δ ε a t =
        toSpace (centroid ((centres W ∘ hr.time) s) (l[a.1.1].vertex ∘ a.2.succAbove, true))
          s) := by
  obtain ⟨m, j⟩ := a
  set f := l[m.1]
  set L := faceLevel l ε (m, j)
  set θ := branchTime f (S m) l.length m.1 j (δ m) L
  obtain ⟨hcut₀, hcut₁⟩ := legCut_mem (hS m).pos
  rcases le_or_gt t (legCut (δ m)) with h | h
  · refine Or.inl ⟨t, ⟨ht.1, h.trans_lt hcut₁⟩, ?_, fun _ => rfl, fun h' => absurd h h'.not_ge⟩
    exact if_pos h
  · have hpoint : legCurve (centres W ∘ hr.time) l S δ ε (m, j) t =
        laneMap (centres W ∘ hr.time) (faceCorners f j) (axisPoint (θ t)) := if_neg h.not_ge
    have hanti := strictAntiOn_branchTime hr hS hε' (m, j)
    have hlevel : sense f j * L ≤ sense f j * θ t := by
      have := hanti.antitoneOn ⟨h.le, ht.2⟩ ⟨hcut₁.le, le_rfl⟩ ht.2
      simpa only [branchTime_one (hS m).pos] using this
    by_cases hedge : sense f j * θ t ≤ sense f j * windowEdge f l.length m.1 j
    · refine Or.inr ⟨h, θ t, ⟨?_, ?_⟩, rfl, hpoint.trans (laneMap_faceCorners_axis _ _ _ true _)⟩
      · show 0 ≤ sense f j * (windowEdge f l.length m.1 j - θ t)
        linarith [mul_sub (sense f j) (windowEdge f l.length m.1 j) (θ t)]
      · show 0 ≤ sense f j * (θ t - L)
        linarith [mul_sub (sense f j) (θ t) L]
    · -- within the straightened collar
      set κ := MoveBall.rate / 4 * MoveBall.rise (slope (hr.ratios m)) (f.order.symm j) /
        (l.length : ℝ) with hκdef
      have hσκ : 0 < sense f j * κ := by
        have h₁ := sense_mul_rise_pos f (hr.ratios m) j
        have h₂ : (0 : ℝ) < MoveBall.rate / 4 / l.length :=
          div_pos (by norm_num [MoveBall.rate]) (Nat.cast_pos.2 m.pos)
        rw [hκdef, show ∀ e ρ G : ℝ, e * (MoveBall.rate / 4 * ρ / G) =
          MoveBall.rate / 4 / G * (e * ρ) by intros; ring]
        exact mul_pos h₂ h₁
      obtain ⟨hd₀, hd₁, -⟩ := legDepth_lt (hS m).pos ⟨le_rfl, hcut₁⟩
      have hlt := hanti ⟨le_rfl, hcut₁.le⟩ ⟨h.le, ht.2⟩ h
      simp only [branchTime_of_le (hS m).pos (show legCut (δ m) ≤ (1 + legCut (δ m)) / 2 by
        linarith)] at hlt
      change sense f j * θ t < sense f j * rayTime f (S m) l.length m.1 j (axisPoint _) at hlt
      rw [axisPoint, rayTime_axis f (hS m) ⟨hd₀.1.le, hd₀.2.le⟩] at hlt
      set d := sense f j * (θ t - windowEdge f l.length m.1 j) / (sense f j * κ) with hd
      have hd' : d * (sense f j * κ) = sense f j * (θ t - windowEdge f l.length m.1 j) :=
        div_mul_cancel₀ _ hσκ.ne'
      have hσθ := mul_sub (sense f j) (θ t) (windowEdge f l.length m.1 j)
      have hd0 : 0 < d := div_pos (by linarith) hσκ
      have hdlt : d < legDepth (legCut (δ m)) := by
        refine lt_of_mul_lt_mul_right (a := sense f j * κ) ?_ hσκ.le
        rw [hd']
        have := (mul_add (sense f j) (windowEdge f l.length m.1 j)
          (κ * legDepth (legCut (δ m))))
        have := mul_left_comm (sense f j) κ (legDepth (legCut (δ m)))
        have := mul_comm (legDepth (legCut (δ m))) (sense f j * κ)
        have := mul_assoc (sense f j) κ (legDepth (legCut (δ m)))
        simp only [← hκdef] at hlt
        linarith
      have ht' : legCut (δ m) < 1 - 20 / 17 * d ∧ 1 - 20 / 17 * d < 1 := by
        rw [legDepth] at hdlt
        constructor <;> linarith
      have hdepth : legDepth (1 - 20 / 17 * d) = d := by rw [legDepth]; ring
      obtain ⟨hd₂, hd₃, ht₉⟩ := legDepth_lt (hS m).pos ⟨ht'.1.le, ht'.2⟩
      refine Or.inl ⟨1 - 20 / 17 * d, ⟨by linarith, ht'.2⟩, ?_,
        fun h' => absurd h' h.not_ge, fun _ => ht'.1⟩
      have hsp := (spider_leg_eq_lane (j := j) (contDiff_centres_time hr) (hS m) m.pos
        (by rw [spiderCorner_eq]; exact isCut_quadCorner hr m)
        (fun u hu => by rw [centres_time_of_window hr m hu, centres_time_middle hr m])
        hd₂ hd₃.le ht₉.le).1
      rw [hdepth] at hsp
      rw [hpoint, hsp]
      congr 2
      rw [axisPoint, rayTime_axis f (hS m) ⟨hd0.le, hdlt.le.trans hd₀.2.le⟩, ← hκdef]
      have hne : sense f j ≠ 0 := left_ne_zero_of_mul hσκ.ne'
      refine mul_left_cancel₀ hne ?_
      linear_combination -hd'

omit hε in
/-- **The times of a continued leg** are between the margins, and are strictly so unless it ends
at the margin. -/
theorem legCurve_time_mem (a : Fin l.length × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := (legCurve (centres W ∘ hr.time) l S δ ε a t).2.2
    z ∈ Icc ε (1 - ε) ∧ ((partner l a = none → t ≠ 1) → z ∈ Ioo ε (1 - ε)) := by
  intro z
  obtain ⟨m, j⟩ := a
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  have hm : (m.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast m.isLt
  have hm₀ : (0 : ℝ) ≤ m.1 := Nat.cast_nonneg _
  have hεF : (l.length : ℝ) * ε ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hε'
    linarith
  have key : ∀ s : ℝ, 1 / 4 < (l.length : ℝ) * s → (l.length : ℝ) * s < l.length - 1 / 4 →
      s ∈ Ioo ε (1 - ε) := fun s h₀ h₁ =>
    ⟨lt_of_mul_lt_mul_left (by linarith) hF.le, lt_of_mul_lt_mul_left (by linarith) hF.le⟩
  rcases legCurve_cases hr hS hε' (m, j) ht with ⟨t', ht', e, -⟩ | ⟨hcut, s, hs, hθ, e⟩
  · obtain ⟨-, hw⟩ := spider_mem_window hr hS m (MoveBall.leg_mem_solid j (Ico_subset_Icc_self ht'))
    rw [← e] at hw
    change |(l.length : ℝ) * z - _| ≤ _ at hw
    obtain ⟨w₀, w₁⟩ := abs_le.1 hw
    have hz := key z (by linarith) (by linarith)
    exact ⟨Ioo_subset_Icc_self hz, fun _ => hz⟩
  have hzs : z = s := by
    show (legCurve _ l S δ ε (m, j) t).2.2 = s
    rw [e]
    rfl
  rw [hzs]
  have hlt : t ≠ 1 → sense l[m.1] j * faceLevel l ε (m, j) < sense l[m.1] j * s := fun h1 => by
    have h := strictAntiOn_branchTime hr hS hε' (m, j) ⟨hcut.le, ht.2⟩
      ⟨(legCut_mem (hS m).pos).2.le, le_rfl⟩ (lt_of_le_of_ne ht.2 h1)
    simp only [branchTime_one (hS m).pos] at h
    rwa [← hθ] at h
  obtain ⟨hedge, hlev⟩ := hs
  have hκ : (0 : ℝ) ≤ MoveBall.rate / 12 ∧ MoveBall.rate / 12 ≤ 1 / 600 := by
    norm_num [MoveBall.rate]
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp only [sense_lowerFace, one_mul, sub_nonneg, windowEdge] at hedge hlev hlt
    rw [le_div_iff₀ hF] at hedge
    have hup : s < 1 - ε := lt_of_mul_lt_mul_left (by linarith) hF.le
    rcases partner_lowerFace (valid_flip hr) m b with ⟨hn, -⟩ | ⟨p, b', hn, -⟩
    · simp only [faceLevel, hn, Option.elim, sense_lowerFace, if_true] at hlev hlt
      exact ⟨⟨hlev, hup.le⟩, fun h1 => ⟨hlt (h1 hn), hup⟩⟩
    · rw [(hn.faceLevel_eq (valid_flip hr) ε).2, div_le_iff₀ hF] at hlev
      have hlow : ε < s := lt_of_mul_lt_mul_left
        (by linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]) hF.le
      exact ⟨⟨hlow.le, hup.le⟩, fun _ => ⟨hlow, hup⟩⟩
  · simp only [sense_upperFace, neg_mul, one_mul, neg_sub, sub_nonneg, neg_lt_neg_iff,
      windowEdge] at hedge hlev hlt
    rw [div_le_iff₀ hF] at hedge
    have hlow : ε < s := lt_of_mul_lt_mul_left (by linarith) hF.le
    rcases partner_upperFace (valid_flip hr) m b with ⟨hn, -⟩ | ⟨p, b', hn, -⟩
    · simp only [faceLevel, hn, Option.elim, sense_upperFace, show (-1 : ℝ) ≠ 1 by norm_num,
        if_false] at hlev hlt
      exact ⟨⟨hlow.le, hlev⟩, fun h1 => ⟨hlow, hlt (h1 hn)⟩⟩
    · rw [(hn.faceLevel_eq (valid_flip hr) ε).1, le_div_iff₀ hF] at hlev
      have hmp : (m.1 : ℝ) + 1 ≤ p.1 := by exact_mod_cast hn.1
      have hp : (p.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast p.isLt
      have hup : s < 1 - ε := lt_of_mul_lt_mul_left (by linarith) hF.le
      exact ⟨⟨hlow.le, hup.le⟩, fun _ => ⟨hlow, hup⟩⟩

omit hε' in
/-- A point of a spider is not on a strand beyond a spider. -/
theorem leg_ne_lane {a a' : Fin l.length × Fin 4} {t s : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ laneTimes l ε a') :
    spider ((centres W ∘ hr.time) (((a.1.1 : ℝ) + 1 / 2) / l.length)) l[a.1.1] (S a.1)
        l.length a.1 (DualModel.leg a.2 t) ≠
      toSpace (centroid ((centres W ∘ hr.time) s) (l[a'.1.1].vertex ∘ a'.2.succAbove, true)) s := by
  obtain ⟨m, j⟩ := a
  obtain ⟨m', j'⟩ := a'
  intro e
  have hw : DualModel.leg j t ∈ solid := MoveBall.leg_mem_solid _ (Ico_subset_Icc_self ht)
  obtain ⟨hq, hwin⟩ := spider_mem_window hr hS m hw
  rw [e] at hq hwin
  change _ ∈ _ '' solid at hq
  change |(l.length : ℝ) * s - _| ≤ _ at hwin
  by_cases hm : m = m'
  · subst hm
    rw [centres_time_of_window hr m (hwin.trans (by norm_num)), centroid_eq_legEnd] at e
    exact ht.2.ne (DualModel.leg_injective ht.1 zero_le_one
      (eq_leg_one_of_spider_eq hr hS m j' hw hs.1 e)).2
  · exact lane_notMem_window hr hε hs hm (hwin.trans (by norm_num)) hq

/-- **The continued legs meet only where they are joined.** -/
theorem legCurve_eq_legCurve {a a' : Fin l.length × Fin 4} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : legCurve (centres W ∘ hr.time) l S δ ε a t =
      legCurve (centres W ∘ hr.time) l S δ ε a' t') :
    (a = a' ∧ t = t') ∨ (partner l a = some a' ∧ t = 1 ∧ t' = 1) := by
  have hwin := fun (b : Fin l.length × Fin 4) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) =>
    (spider_mem_window hr hS b.1 (MoveBall.leg_mem_solid b.2 (Ico_subset_Icc_self hu))).2
  have hlane : ∀ (b : Fin l.length × Fin 4) {u u' : ℝ}, legCut (δ b.1) < u → u ≤ 1 →
      legCut (δ b.1) < u' → u' ≤ 1 →
      branchTime l[b.1.1] (S b.1) l.length b.1.1 b.2 (δ b.1) (faceLevel l ε b) u =
        branchTime l[b.1.1] (S b.1) l.length b.1.1 b.2 (δ b.1) (faceLevel l ε b) u' → u = u' :=
    fun b u u' h₁ h₂ h₁' h₂' hu =>
      (strictAntiOn_branchTime hr hS hε' b).injOn ⟨h₁.le, h₂⟩ ⟨h₁'.le, h₂'⟩
        (congrArg (sense l[b.1.1] b.2 * ·) hu)
  rcases legCurve_cases hr hS hε' a ht with ⟨u, hu, eu, h₀, h₁⟩ | ⟨h₁, s, hs, hs', eu⟩ <;>
    rcases legCurve_cases hr hS hε' a' ht' with
      ⟨u', hu', eu', h₀', h₁'⟩ | ⟨h₁', s', hs₂, hs₂', eu'⟩
  · rw [eu, eu'] at e
    obtain ⟨m, j⟩ := a
    obtain ⟨m', j'⟩ := a'
    have hw := hwin (m, j) hu
    have hw' := hwin (m', j') hu'
    rw [← e] at hw'
    dsimp only at hw hw'
    have hmm : m = m' := by
      obtain ⟨w₀, w₁⟩ := abs_le.1 hw
      obtain ⟨w₀', w₁'⟩ := abs_le.1 hw'
      refine Fin.ext ?_
      have d₁ : (m.1 : ℝ) < m'.1 + 1 := by linarith
      have d₂ : (m'.1 : ℝ) < m.1 + 1 := by linarith
      have d₁' : m.1 < m'.1 + 1 := by exact_mod_cast d₁
      have d₂' : m'.1 < m.1 + 1 := by exact_mod_cast d₂
      omega
    subst hmm
    obtain ⟨rfl, rfl⟩ := DualModel.leg_injective hu.1 hu'.1 (spider_injOn hr hS m
      (MoveBall.leg_mem_solid j (Ico_subset_Icc_self hu))
      (MoveBall.leg_mem_solid j' (Ico_subset_Icc_self hu')) e)
    refine Or.inl ⟨rfl, ?_⟩
    rcases le_or_gt t (legCut (δ m)) with h | h <;>
      rcases le_or_gt t' (legCut (δ m)) with h' | h'
    · exact (h₀ h).symm.trans (h₀' h')
    · linarith [h₁' h', h₀ h]
    · linarith [h₁ h, h₀' h']
    · -- both along the strand of one face
      have hc : ∀ {v : ℝ}, legCut (δ m) < v →
          (legCurve (centres W ∘ hr.time) l S δ ε (m, j) v).2.2 =
            branchTime l[m.1] (S m) l.length m.1 j (δ m) (faceLevel l ε (m, j)) v := fun hv => by
        show (branch _ _ _ _ _ _ _ _ _).2.2 = _
        rw [branch, if_neg hv.not_ge]
        rfl
      refine hlane (m, j) h ht.2 h' ht'.2 ((hc h).symm.trans (Eq.trans ?_ (hc h')))
      rw [eu, eu']
  · rw [eu, eu'] at e
    exact (leg_ne_lane hr hε hS hu hs₂ e).elim
  · rw [eu, eu'] at e
    exact (leg_ne_lane hr hε hS hu' hs e.symm).elim
  · rw [eu, eu'] at e
    obtain rfl : s = s' := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
    rcases eq_or_partner_of_lane hr hε hs hs₂ (congrArg straightPoint e) with
      rfl | ⟨hp, el, el'⟩
    · exact Or.inl ⟨rfl, hlane a h₁ ht.2 h₁' ht'.2 (hs'.symm.trans hs₂')⟩
    · refine Or.inr ⟨hp, hlane a h₁ ht.2 (legCut_mem (hS a.1).pos).2 le_rfl ?_,
        hlane a' h₁' ht'.2 (legCut_mem (hS a'.1).pos).2 le_rfl ?_⟩
      · rw [branchTime_one (hS a.1).pos, ← hs', el]
      · rw [branchTime_one (hS a'.1).pos, ← hs₂', el']

/-- **The continued legs are inside the straight page.** -/
theorem straightPoint_legCurve_mem {M : Type*} [TopologicalSpace M]
    {Q : C(page n × Icc (0 : ℝ) 1, M)}
    (hQ : ∀ x : page n, Q (x, 1) = Q (pageMonodromy W x, 0))
    (a : Fin l.length × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    straightPoint (legCurve (centres W ∘ hr.time) l S δ ε a t) ∈
      straightDomain (centres W (hr.time (legCurve (centres W ∘ hr.time) l S δ ε a t).2.2)) := by
  obtain ⟨m, j⟩ := a
  rcases legCurve_cases hr hS hε' (m, j) ht with ⟨u, hu, eu, -⟩ | ⟨-, s, hs, -, eu⟩
  · rw [eu]
    exact (spider_mem hr hS hQ m
      (Or.inr (mem_iUnion.2 ⟨j, u, Ico_subset_Icc_self hu, rfl⟩))).2
  · obtain ⟨k, hk, -, hspan, b, hb, -⟩ := exists_table hr hε hs
    rw [eu]
    show centroid ((centres W ∘ hr.time) s) _ ∈ straightDomain ((centres W ∘ hr.time) s)
    rw [← hb]
    exact centroid_mem_straightDomain (hr.isStage_time hk hspan) _

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end

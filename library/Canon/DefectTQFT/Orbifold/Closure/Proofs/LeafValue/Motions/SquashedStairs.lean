/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedCrossing

/-!
# The stairs of the squashed picture

The picture of the legs after the squash is a picture of stairs: the levels are where the runs
cross the places between the strands, each band has its one event, and between the nearest levels
all but the sides is deep under the surface.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.exists_stairPicture`: the stairs, deep in the middle.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace SquashedPicture

variable {E : Diagram A B} (P : SquashedPicture E.figure T sl R N coupon)

/-- The levels between the pieces increase. -/
theorem stairCut_mono : StrictMono P.stairCut := by
  have ht0 := P.times 0
  have := P.lev_lt
  have := P.lev_pos
  have := P.high_lt
  refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
  fin_cases j <;> simp [stairCut] <;> linarith

/-- The levels between the pieces are times of the picture. -/
theorem stairCut_mem (j : Fin 4) : P.stairCut j ∈ Ioo (0 : ℝ) 1 := by
  have ht0 := P.times 0
  have ht1 := P.times 1
  have := P.cutTime_zero_le 1
  have := P.lev_lt
  have := P.lev_pos
  have := P.fin_lt
  fin_cases j <;> simp [stairCut] <;> constructor <;> linarith

/-- The nearest levels of the runs are the levels between the pieces. -/
theorem stairStep_zero (h : Bool) (i : Fin 2) :
    P.stairStep h i 0 = P.stairCut (bif h then ![2, 3] i else ![1, 0] i) := by
  refine height_eq_of_sheet (c := h) ?_
  rw [show sheetTime h (P.stairStep h i 0) = P.levelSheet h i 0 from rfl,
    (P.levelPoint_zero h i).2.1]
  cases h <;> fin_cases i <;> simp [stairCut, sheetTime, outward]

/-- The levels of a run move outwards. -/
theorem stairStep_lt (h : Bool) (i : Fin 2) {m : ℕ} (hm : m < (regionOrder g).length) :
    outward h * P.stairStep h i m < outward h * P.stairStep h i (m + 1) := by
  have := P.levelSheet_lt h i ⟨m, hm⟩
  simp only [levelSheet, sheetTime, mul_sub] at this
  simp only [stairStep]
  linarith

/-- The last levels are inside the next levels between the pieces. -/
theorem stairStep_last (h : Bool) (i : Fin 2) :
    outward h * P.stairStep h i (regionOrder g).length <
      outward h * (bif h then ![P.stairCut 3, 1] i else ![P.stairCut 0, 0] i) := by
  have hn := (P.levelSheet_mem h i (m := (regionOrder g).length) le_rfl).2
  have := P.high_lt
  have := P.fin_lt
  have := (P.times 1).2.2
  simp only [levelSheet, sheetTime] at hn
  simp only [stairStep]
  cases h <;> fin_cases i <;> simp [stairCut, outward] at hn ⊢ <;> linarith

/-- The places of the strands are apart. -/
theorem place_apart {m m' : Fin (regionOrder g).length} (h : m < m') :
    rayPlace (regionOrder g)[m] + 3 * P.gap < rayPlace (regionOrder g)[m'] := by
  have h1 := rayPlace_lt h
  have := P.gap_sep _ _ fun e => h1.ne (congrArg rayPlace e)
  rw [abs_of_neg (sub_neg.2 h1)] at this
  linarith

/-- What the line over a slot is. -/
theorem slotLine_spec (k : Fin g) (h : Bool) :
    ShowsThread E.figure (regionFactor T sl (.inr k)) (P.strandLine (.inr k) h)
        {z | sheetTime h z ∈ Ico (P.cutTime 0) (1 / 2)} ∧
      (∀ z, sheetTime h z ∈ Ico (P.cutTime 0) (1 / 2) →
        |(P.strandLine (.inr k) h z).2.1 - rayPlace (.inr k)| < P.gap) ∧
      EqOn (P.strandLine (.inr k) h) (P.slot k) {z | sheetTime h z ∈ Icc (P.cutTime 0) P.fin} ∧
      EqOn (P.strandLine (.inr k) h) (P.endLine (.inr k) h)
        {z | sheetTime h z ∈ Ico P.fin (1 / 2)} :=
  (P.exists_slotLine k h).choose_spec

/-- The strands show the factors. -/
theorem strandLine_shows (s : RegionStrand g) (h : Bool) :
    ShowsThread E.figure (regionFactor T sl s) (P.strandLine s h)
      (threadSpan P.stairCut P.stairStep s h) := by
  rcases s with x | k
  · exact ⟨(P.band_spec h x).1.1.mono fun z hz => P.mem_threadSpan_triangle.1 hz,
      fun z hz => (P.band_spec h x).1.2 z (P.mem_threadSpan_triangle.1 hz)⟩
  · exact ⟨(P.slotLine_spec k h).1.1.mono fun z hz => P.mem_threadSpan_slot.1 hz,
      fun z hz => (P.slotLine_spec k h).1.2 z (P.mem_threadSpan_slot.1 hz)⟩

/-- The strands are about their places. -/
theorem strandLine_place (s : RegionStrand g) (h : Bool) {z : ℝ}
    (hz : z ∈ threadSpan P.stairCut P.stairStep s h) :
    |(P.strandLine s h z).2.1 - rayPlace s| < P.gap := by
  rcases s with x | k
  · exact ((P.band_spec h x).2.1 z (P.mem_threadSpan_triangle.1 hz)).1
  · exact (P.slotLine_spec k h).2.1 z (P.mem_threadSpan_slot.1 hz)

/-- Between the last levels of the outer layer the strands are at their depths. -/
theorem strandLine_depth (s : RegionStrand g) (h : Bool) {z : ℝ}
    (hz : z ∈ threadSpan P.stairCut P.stairStep s h)
    (hs : z ∈ sideSpan P.stairStep g 1 true) :
    (∀ x, s = .inl x →
        layerSide (layerOf x) * (1 / 2 - (P.strandLine s h z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
      ∀ k, s = .inr k → (P.strandLine s h z).1 = 1 / 2 := by
  rw [P.sideSpan_eq] at hs
  have hf := (P.levelSheet_mem false 1 (m := (regionOrder g).length) le_rfl).2
  have ht := (P.levelSheet_mem true 1 (m := (regionOrder g).length) le_rfl).2
  have h1 := (P.times 1).2.2
  have hlt : sheetTime h z < P.fin := by
    simp only [levelSheet, sheetTime, stairStep, cond_true] at hf ht hs ⊢
    cases h <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hf ht ⊢ <;>
      linarith [hs.1, hs.2]
  rcases s with x | k
  · refine ⟨fun x' e => ?_, fun k e => absurd e (by simp)⟩
    obtain rfl : x = x' := Sum.inl_injective e
    exact ((P.band_spec h x).2.1 z (P.mem_threadSpan_triangle.1 hz)).2 hlt
  · refine ⟨fun x e => absurd e (by simp), fun k' e => ?_⟩
    obtain rfl : k = k' := Sum.inr_injective e
    rw [(P.slotLine_spec k h).2.2.1 ⟨(P.mem_threadSpan_slot.1 hz).1, hlt.le⟩, P.slot_eq]

/-- What a side is. -/
theorem sideLine_isSide (i : Fin 2) (right : Bool) :
    P.IsSide i right (P.stairStep false i (bif right then (regionOrder g).length else 0))
      (P.stairStep true i (bif right then (regionOrder g).length else 0)) (P.sideLine i right) := by
  cases right
  · exact (P.leftLine_spec i).1
  · exact (P.rightLine_spec i).1

/-- The sides are beyond all strands. -/
theorem sideLine_beyond (i : Fin 2) (right : Bool) {z : ℝ}
    (hz : z ∈ sideSpan P.stairStep g i right) (s : RegionStrand g) :
    P.gap < outward right * ((P.sideLine i right z).2.1 - rayPlace s) := by
  have := (P.sideLine_isSide i right).beyond z hz
  cases right <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at this ⊢
  · linarith [P.first_lt s]
  · linarith [P.lt_last s]

/-- **A run passes the strand that is not of its layer.** -/
theorem runner_crosses (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length)
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) :
    ((P.runnerLine h i m (P.stairStep h i m)).2.1 + P.gap < rayPlace (regionOrder g)[m] ∧
      rayPlace (regionOrder g)[m] + P.gap <
        (P.runnerLine h i m (P.stairStep h i (m + 1))).2.1) ∧
    ∀ z ∈ runTime h (P.stairStep h i m) (P.stairStep h i (m + 1)),
      layerSide i * (1 / 2 - (P.runnerLine h i m z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      (P.runnerLine h i m z).2.1 < (P.sideLine i true z).2.1 ∧
      (∀ m' : Fin (regionOrder g).length, m' < m →
        rayPlace (regionOrder g)[m'] + P.gap < (P.runnerLine h i m z).2.1) ∧
      ∀ m' : Fin (regionOrder g).length, m < m' →
        (P.runnerLine h i m z).2.1 + P.gap < rayPlace (regionOrder g)[m'] := by
  obtain ⟨-, e₀, e₁, hz, -⟩ := P.runnerLine_spec h i m hm
  refine ⟨⟨?_, ?_⟩, fun z hz' => ⟨(hz z hz').1, ?_, (hz z hz').2.2, fun m' hlt => ?_⟩⟩
  · rw [e₀]
    refine lt_of_le_of_lt ?_ ((P.runLevel_gap m.2.le m).2 le_rfl)
    rcases Nat.eq_zero_or_pos (m : ℕ) with e | e
    · have hf : P.runLevel m = P.first := by simp [runLevel, e]
      rw [hf, e]
      linarith [(P.levelPoint_zero h i).1]
    · exact (add_le_add_left ((P.crossTime_spec h i m.2.le).2.2 e).2.1.le _)
  · rw [e₁, ((P.crossTime_spec h i (m := (m : ℕ) + 1) m.2).2.2 (Nat.succ_pos _)).2.1]
    exact (P.runLevel_gap (m := (m : ℕ) + 1) m.2 m).1 (Nat.lt_succ_self _)
  · have hs := ((P.band_step h i m z).2.2).1 hz'
    have := P.last_lt_side (i := i) (h := h) (z := z) (m := (m : ℕ) + 1) m.2
      (((P.cutTime_zero_le i).trans (P.levelSheet_mem h i m.2.le).1).trans hs.1) hs.2
    linarith [(hz z hz').2.1, (P.runLevel_apart (m := (m : ℕ) + 1) m.2).1.2]
  · linarith [(hz z hz').2.1, (P.runLevel_gap (m := (m : ℕ) + 1) m.2 m').2 hlt]

/-- **The turn of a run.** -/
theorem turnLine_shape (h : Bool) (i : Fin 2) :
    let top := P.stairStep h i (regionOrder g).length
    let A := P.turnLine h i
    A 0 = P.levelPoint h i (regionOrder g).length ∧ A 1 = P.sideLine i true top ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv A t).2.1 ∧
      (∀ s : RegionStrand g, rayPlace s + P.gap < (A t).2.1) ∧
      layerSide i * (1 / 2 - (A t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      outward h * (A t).2.2 <
        outward h * (bif h then ![P.stairCut 3, 1] i else ![P.stairCut 0, 0] i)) ∧
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 (fun t => (A t).2.2) t₀ ≠ 0 ∧
      (∀ t ∈ Ico 0 t₀, 0 < outward h * (deriv A t).2.2) ∧
      ∀ t ∈ Ioc t₀ 1, outward h * (deriv A t).2.2 < 0 := by
  intro top A
  obtain ⟨hA, hend⟩ := (P.rightLine_spec i).2.1 h
  refine ⟨hA.start, hend, fun t ht => ⟨(hA.across t ht).1,
    fun s => by linarith [P.lt_last s, (hA.across t ht).2], hA.depth t ht, ?_⟩, hA.shape⟩
  have hlt := hA.time t ht
  have := P.high_lt
  have := P.fin_lt
  have := (P.times 1).2.2
  simp only [sheetTime] at hlt
  simp only [A]
  cases h <;> fin_cases i <;> simp [stairCut, outward] at hlt ⊢ <;> linarith

/-- The points of a segment are in the pieces. -/
theorem segment_pieces (h : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (e : P.segment h i m u = p) :
    (∃ i right, p.2.2 ∈ sideSpan P.stairStep g i right ∧ p = P.sideLine i right p.2.2) ∨
    (∃ h i, ∃ m : Fin (regionOrder g).length,
      (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) ∧
      p.2.2 ∈ runTime h (P.stairStep h i m) (P.stairStep h i (m + 1)) ∧
      p = P.runnerLine h i m p.2.2) ∨
    (∃ h x k, p ∈ P.cornerLeg h x k '' Icc 0 1) ∨ ∃ h i, p ∈ P.turnLine h i '' Icc 0 1 := by
  subst e
  rcases P.segment_cases h i hm hu with ⟨k, hk, v, hv, e'⟩ |
    ⟨k, x, hkx, hxi, out, v, hv, hc, e'⟩ | e' | e' <;> rw [e']
  · obtain ⟨h₁, h₂⟩ := (P.runnerLine_spec h i k hk).2.2.2.2 v hv
    exact .inr (.inl ⟨h, i, k, hk, h₁, h₂.symm⟩)
  · obtain rfl := eq_position hkx
    subst hxi
    obtain ⟨w, hw, ew⟩ := (P.band_spec h x).2.2.2.2.1 out v hv hc
    refine .inr (.inr (.inl ⟨h, x, legCorner x h (outLeg x out), w, hw, ?_⟩))
    rw [cornerLeg, cornerIndex_legCorner, ew]
  · refine .inl ⟨i, false, ?_, ((P.leftLine_spec i).2.1 h).symm⟩
    rw [P.sideSpan_eq]
    refine P.span_of_sheet (c := h) (Nat.zero_le _) ?_ le_rfl
    change -P.cutTime 0 ≤ P.levelSheet h i 0
    rw [(P.levelPoint_zero h i).2.1]
    linarith [P.cutTime_zero_le i, P.lev_pos, P.lev_lt]
  · exact .inr (.inr (.inr ⟨h, i, 0, left_mem_Icc.2 zero_le_one,
      ((P.rightLine_spec i).2.1 h).1.start⟩))

/-- The points at a strand are on it or on the legs in its band. -/
theorem strand_pieces (h : Bool) (x : RegionIndex g) {p : ℝ × ℝ × ℝ}
    (h₀ : P.cutTime 0 ≤ sheetTime h p.2.2)
    (hor : (∃ up, ∃ t ∈ Icc (0 : ℝ) 1, p = P.leg x h (strandLeg x up) t ∧
        p.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)) ∨
      ∃ w, sheetTime h w ∈
        Icc P.lev (sheetTime h (P.leg x h (oldLeg x) 1).2.2) ∧ p = P.stem x h w) :
    (∃ s h, p.2.2 ∈ threadSpan P.stairCut P.stairStep s h ∧ p = P.strandLine s h p.2.2) ∨
      ∃ h x k, p ∈ P.cornerLeg h x k '' Icc 0 1 := by
  rcases (P.band_spec h x).2.2.2.2.2.2.2 p h₀ hor with ⟨up, u, hu, e⟩ | ⟨h₁, h₂⟩
  · refine .inr ⟨h, x, legCorner x h (strandLeg x up), u, hu, ?_⟩
    rw [cornerLeg, cornerIndex_legCorner, e]
  · exact .inl ⟨.inl x, h, P.mem_threadSpan_triangle.2 h₁, h₂⟩

/-- A point at a side leg is on a side, on a run or in a band. -/
theorem outLeg_pieces (h : Bool) (x : RegionIndex g) (out : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let p := P.leg x h (outLeg x out) t
    (∃ i right, p.2.2 ∈ sideSpan P.stairStep g i right ∧ p = P.sideLine i right p.2.2) ∨
    (∃ h i, ∃ m : Fin (regionOrder g).length,
      (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) ∧
      p.2.2 ∈ runTime h (P.stairStep h i m) (P.stairStep h i (m + 1)) ∧
      p = P.runnerLine h i m p.2.2) ∨
    (∃ h x k, p ∈ P.cornerLeg h x k '' Icc 0 1) ∨ ∃ h i, p ∈ P.turnLine h i '' Icc 0 1 := by
  intro p
  by_cases hcond : IsRim x out → if out then (P.leg x h (outLeg x out) t).2.1 ≤ P.last
      else P.cutTime (layerOf x) ≤ sheetTime h (P.leg x h (outLeg x out) t).2.2
  · obtain ⟨k, hk, u, hu, eu⟩ :=
      P.exists_on_segment h (position x) (position_spec x) out ht hcond
    exact P.segment_pieces h _ hk hu eu
  rw [Classical.not_imp] at hcond
  obtain ⟨hrim, hno⟩ := hcond
  cases out
  · simp only [Bool.false_eq_true, if_false, not_le] at hno
    obtain ⟨h₁, h₂⟩ := (P.leftLine_spec _).2.2 x h rfl hrim t ht hno.le
    exact .inl ⟨layerOf x, false, by rw [P.sideSpan_eq]; exact h₁, h₂.symm⟩
  · simp only [if_true, not_le] at hno
    rcases (P.rightLine_spec _).2.2 x h rfl hrim t ht hno with ⟨⟨u, hu, eu⟩, -⟩ | ⟨h₁, h₂⟩
    · exact .inr (.inr (.inr ⟨h, layerOf x, u, hu, eu⟩))
    · exact .inl ⟨layerOf x, true, by rw [P.sideSpan_eq]; exact h₁, h₂.symm⟩

/-- **Outside the middle piece there is nothing else.** -/
theorem stairs_covered {z} (hz : z ∈ E.figure.1)
    (hz' : z.1.2.2 ∈ Ioc 0 (P.stairCut 1) ∪ Ico (P.stairCut 2) 1) :
    (∃ s h, z.1.2.2 ∈ threadSpan P.stairCut P.stairStep s h ∧
      z.1 = P.strandLine s h z.1.2.2) ∨
    (∃ i right, z.1.2.2 ∈ sideSpan P.stairStep g i right ∧ z.1 = P.sideLine i right z.1.2.2) ∨
    (∃ h i, ∃ m : Fin (regionOrder g).length,
      (∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) ∧
      z.1.2.2 ∈ runTime h (P.stairStep h i m) (P.stairStep h i (m + 1)) ∧
      z.1 = P.runnerLine h i m z.1.2.2) ∨
    (∃ h x k, z.1 ∈ P.cornerLeg h x k '' Icc 0 1) ∨
      ∃ h i, z.1 ∈ P.turnLine h i '' Icc 0 1 := by
  have hlev := P.lev_lt
  have hlev0 := P.lev_pos
  have hfin := P.fin_lt
  have hz'' : z.1.2.2 ∈ Ioc 0 (1 / 2 - P.cutTime 0) ∪ Ico (1 / 2 + P.cutTime 0) 1 := hz'
  obtain ⟨habs, h01⟩ : P.cutTime 0 ≤ |z.1.2.2 - 1 / 2| ∧ z.1.2.2 ∈ Ioo (0 : ℝ) 1 := by
    rcases hz'' with h | h
    · exact ⟨le_abs.2 (.inr (by linarith [h.2])), h.1, by linarith [h.2]⟩
    · exact ⟨le_abs.2 (.inl (by linarith [h.1])), by linarith [h.1], h.2⟩
  have outer : ∀ h, 0 < sheetTime h z.1.2.2 → P.cutTime 0 ≤ sheetTime h z.1.2.2 := fun h hp => by
    simp only [sheetTime] at hp ⊢
    cases h <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hp ⊢
    · rw [abs_of_neg (by linarith)] at habs; linarith
    · rw [abs_of_pos (by linarith)] at habs; linarith
  rcases P.covered z hz (hlev.le.trans habs) h01 with
    ⟨s, h, hs, e⟩ | ⟨x, h, j, t, ⟨ht, hwin⟩, e⟩ | ⟨x, h, hs, e⟩ | ⟨k, hk, e⟩
  · have hI : sheetTime h z.1.2.2 ∈ Ico P.fin (1 / 2) := by
      refine ⟨hs, ?_⟩
      simp only [sheetTime]
      cases h <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
        linarith [h01.1, h01.2]
    have hI' : sheetTime h z.1.2.2 ∈ Ico (P.cutTime 0) (1 / 2) :=
      ⟨by linarith [hI.1, (P.times 0).1, (P.times 0).2.1, (P.times 0).2.2], hI.2⟩
    refine .inl ⟨s, h, ?_, ?_⟩
    · rcases s with x | k
      · refine P.mem_threadSpan_triangle.2 ⟨hI', fun hb => ?_⟩
        linarith [hb.2, hI.1, (P.times (layerOf x)).2.2,
          (P.levelSheet_mem h (layerOf x) (m := (position x : ℕ) + 1) (position x).2).2]
      · exact P.mem_threadSpan_slot.2 hI'
    · rcases s with x | k
      · exact e.trans ((P.band_spec h x).2.2.2.2.2.2.1 _ hI).symm
      · exact e.trans ((P.slotLine_spec k h).2.2.2 hI).symm
  · have strand : ∀ up, j = strandLeg x up →
        (∃ s h, z.1.2.2 ∈ threadSpan P.stairCut P.stairStep s h ∧
          z.1 = P.strandLine s h z.1.2.2) ∨ ∃ h x k, z.1 ∈ P.cornerLeg h x k '' Icc 0 1 := by
      rintro up rfl
      have hp := P.strand_sheet_pos h (position x) (position_spec x) up ht
      rw [e] at hp
      exact P.strand_pieces h x (outer h hp) (.inl ⟨up, t, ht, e.symm, e ▸ hwin⟩)
    rcases crossingLeg_cases x j with ej | ej | ej | ej
    · exact (strand false ej).imp id fun h' => .inr (.inr (.inl h'))
    · exact (strand true ej).imp id fun h' => .inr (.inr (.inl h'))
    all_goals
      subst ej
      refine .inr ?_
      rw [← e]
      exact P.outLeg_pieces h x _ ht
  · have hp : 0 < sheetTime h z.1.2.2 := hlev0.trans_le hs.1
    exact (P.strand_pieces h x (outer h hp) (.inr ⟨z.1.2.2, hs, e⟩)).imp id
      fun h' => .inr (.inr (.inl h'))
  · obtain ⟨h, hh'⟩ : ∃ h, P.cutTime 0 ≤ sheetTime h z.1.2.2 := by
      rcases le_abs.1 habs with h' | h'
      · exact ⟨true, by simpa [sheetTime, outward] using h'⟩
      · exact ⟨false, by simpa [sheetTime, outward] using h'⟩
    have hle : sheetTime h z.1.2.2 ≤ P.fin := by
      simp only [sheetTime]
      cases h <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
        linarith [hk.1, hk.2]
    exact .inl ⟨.inr k, h, P.mem_threadSpan_slot.2 ⟨hh', hle.trans_lt hfin⟩,
      e.trans ((P.slotLine_spec k h).2.2.1 ⟨hh', hle⟩).symm⟩

/-- The coupons are in the middle or each in its band. -/
theorem stairs_boxes {w} (hw : w ∈ E.figure.2) :
    (∀ a, (w.1 a).2.2 ∈ Ioo (P.stairCut 1) (P.stairCut 2)) ∨
      ∃ h x, ∃ m : Fin (regionOrder g).length,
      (regionOrder g)[m] = .inl x ∧ w.2 = coupon x h ∧ ∀ a, (w.1 a).1 = 1 / 2 ∧
        |(w.1 a).2.1 - rayPlace (.inl x)| < P.gap ∧
        (w.1 a).2.2 ∈ Ioo (min (P.stairStep h (layerOf x) m) (P.stairStep h (layerOf x) (m + 1)))
          (max (P.stairStep h (layerOf x) m) (P.stairStep h (layerOf x) (m + 1))) := by
  rcases P.coupons w hw with hmid | ⟨x, c, rfl⟩
  · refine .inl fun a => ?_
    have := abs_lt.1 (hmid a)
    have := P.lev_lt
    change (w.1 a).2.2 ∈ Ioo (1 / 2 - P.cutTime 0) (1 / 2 + P.cutTime 0)
    constructor <;> linarith
  · refine .inr ⟨c, x, position x, position_spec x, rfl, fun a => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨-, l, r, lo, hi, -, -, -, hfun, -⟩ := P.box_mem x c
      simp only [hfun]
    · obtain ⟨-, l, r, lo, hi, hlr, -, hsub, hfun, -⟩ := P.box_mem x c
      have hu : (P.box x c a).2.1 ∈
          Ioo (rayPlace (.inl x) - P.room) (rayPlace (.inl x) + P.room) :=
        hsub (by rw [hfun]; exact ⟨by nlinarith [a.2.1.1], by nlinarith [a.2.1.2]⟩)
      exact abs_lt.2 ⟨by linarith [hu.1, P.room_lt], by linarith [hu.2, P.room_lt]⟩
    · exact ((P.band_step c _ (position x) _).1).2 (P.box_band c (position x) (position_spec x) a)

/-- The sides at the middle are shallow and far across. -/
theorem sides_middle (i : Fin 2) (right : Bool) {z : ℝ}
    (hz : z ∈ Icc (P.stairCut 1) (P.stairCut 2)) :
    P.reach < outward right * ((P.sideLine i right z).2.1 - 1 / 2) ∧
      HasExcess R g N (P.sideLine i right z) (· < P.η / 2) := by
  have hz' : z ∈ Icc (1 / 2 - P.cutTime 0) (1 / 2 + P.cutTime 0) := hz
  have hz0 : |z - 1 / 2| ≤ P.cutTime 0 := abs_le.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hle : ∀ m ≤ (regionOrder g).length,
      z ∈ Icc (P.stairStep false i m) (P.stairStep true i m) := fun m hm =>
    P.span_of_sheet (c := true) hm (by simp [sheetTime, outward]; linarith [hz'.1]) (by
      have := (P.cutTime_zero_le i).trans (P.levelSheet_mem true i hm).1
      simp [sheetTime, outward]
      linarith [hz'.2])
  obtain ⟨h₁, h₂⟩ := (P.sideLine_isSide i right).core z
    (hle _ (by cases right <;> simp)) hz0
  exact ⟨h₂, h₁⟩

/-- All else at the middle is deep, and next to the middle time or near across. -/
theorem middle_deep {y : ℝ × ℝ × ℝ}
    (hy : (∃ z ∈ E.figure.1, z.1 = y) ∨ ∃ w ∈ E.figure.2, ∃ a, w.1 a = y)
    (hy' : y.2.2 ∈ Icc (P.stairCut 1) (P.stairCut 2)) :
    (∃ i right, y = P.sideLine i right y.2.2) ∨ HasExcess R g N y (P.η ≤ ·) ∧
      (y.2.2 ∈ Icc (1 / 2 - P.lev) (1 / 2 + P.lev) ∨
        |y.2.1 - 1 / 2| + straightScale (g + 2) / 15 ≤ P.reach) := by
  have hy'' : y.2.2 ∈ Icc (1 / 2 - P.cutTime 0) (1 / 2 + P.cutTime 0) := hy'
  have hy0 : |y.2.2 - 1 / 2| ≤ P.cutTime 0 :=
    abs_le.2 ⟨by linarith [hy''.1], by linarith [hy''.2]⟩
  rcases P.core y hy hy0 with ⟨x, c, out, hrim, t, ht, e⟩ | ⟨hex, hor⟩
  · left
    subst e
    have hs : sheetTime c (P.leg x c (outLeg x out) t).2.2 ≤ P.cutTime 0 := by
      simp only [sheetTime]
      cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
        linarith [(abs_le.1 hy0).1, (abs_le.1 hy0).2]
    cases out
    · exact ⟨layerOf x, false, (((P.leftLine_spec _).2.2 x c rfl hrim t ht
        (hs.trans (P.cutTime_zero_le _))).2).symm⟩
    · by_cases hlast : P.last < (P.leg x c (outLeg x true) t).2.1
      · rcases (P.rightLine_spec _).2.2 x c rfl hrim t ht hlast with ⟨-, hgt⟩ | ⟨-, h₂⟩
        · exact absurd (hgt.trans_le hs) (P.cutTime_zero_le _).not_gt
        · exact ⟨layerOf x, true, h₂.symm⟩
      · exfalso
        obtain ⟨tL, t₀, tR, h₁, h₂, h₃, -, -, -, -, -, -, -, -, hbeyond, htime, -⟩ :=
          P.rim_right c hrim
        have htle : t ≤ tR := by
          by_contra hn
          exact hlast (hbeyond t ⟨(h₂.trans h₃).trans (not_le.1 hn), ht.2⟩)
        linarith [(htime t ⟨ht.1, htle⟩).1, P.cutTime_zero_le (layerOf x)]
  · refine .inr ⟨hex, hor.imp_left fun h => ?_⟩
    have := abs_lt.1 h
    constructor <;> linarith

/-- The stairs of a squashed picture. -/
def stairs : StairPicture E.figure T sl coupon where
  cut := P.stairCut
  cut_mono := P.stairCut_mono
  cut_mem := P.stairCut_mem
  cut_middle := by
    have := P.lev_lt
    have := P.lev_pos
    constructor <;> simp [stairCut] <;> linarith
  step := P.stairStep
  step_zero := P.stairStep_zero
  step_lt h i _ hm := P.stairStep_lt h i hm
  step_last := P.stairStep_last
  place := rayPlace
  gap := P.gap
  gap_pos := P.gap_pos
  place_apart _ _ h := P.place_apart h
  thread := P.strandLine
  thread_shows := P.strandLine_shows
  thread_place s h _ hz := P.strandLine_place s h hz
  thread_depth s h _ hz hs := P.strandLine_depth s h hz hs
  side := P.sideLine
  side_shows i right := (P.sideLine_isSide i right).shows
  side_beyond i right _ hz := P.sideLine_beyond i right hz
  side_depth i right z hz := (P.sideLine_isSide i right).depth z hz
  point := P.levelPoint
  side_ends h i := (P.leftLine_spec i).2.1 h
  runner := P.runnerLine
  runner_shows h i m hm := (P.runnerLine_spec h i m hm).1
  runner_crosses := P.runner_crosses
  runner_ends h i m hm := ⟨(P.runnerLine_spec h i m hm).2.1, (P.runnerLine_spec h i m hm).2.2.1⟩
  corner := P.cornerLeg
  box_mem := P.crossing_box
  corner_shows := P.crossing_shows
  corner_shape := P.crossing_shape
  corner_ends := P.crossing_ends
  corner_line := P.crossing_line
  apex := P.turnLine
  apex_shows h i := ((P.rightLine_spec i).2.1 h).1.shows
  apex_shape := P.turnLine_shape
  covered _ hz hz' := P.stairs_covered hz hz'
  boxes _ hw := P.stairs_boxes hw

/-- The stairs are deep in the middle. -/
theorem stairs_isDeep : P.stairs.IsDeep R N P.η := by
  have := P.lev_lt
  have := P.lev_pos
  refine ⟨P.η_pos, 1 / 2 - P.lev, 1 / 2 + P.lev, P.reach, ?_, by linarith, ?_,
    P.scale_lt_reach, fun i right z hz => P.sides_middle i right hz,
    fun y hy hy' => P.middle_deep hy hy'⟩
  · change 1 / 2 - P.cutTime 0 < _
    linarith
  · change _ < 1 / 2 + P.cutTime 0
    linarith

/-- **The squashed picture is a picture of stairs, deep in the middle.** -/
theorem exists_stairPicture (P : SquashedPicture E.figure T sl R N coupon) :
    ∃ S : StairPicture E.figure T sl coupon, ∃ η, S.IsDeep R N η :=
  ⟨P.stairs, P.η, P.stairs_isDeep⟩

end SquashedPicture

end FurtherProofs.Orbifold

end

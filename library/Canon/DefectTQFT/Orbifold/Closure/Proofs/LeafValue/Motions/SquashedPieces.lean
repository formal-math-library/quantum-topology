/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedBands
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedSides

/-!
# The pieces of the stairs of a squashed picture

The levels, the threads of the strands and of the runs, the sides with the turns, and the legs in
the bands are chosen once, as the data of the picture of stairs.

## Main definitions

* `FurtherProofs.Orbifold.SquashedPicture.stairCut`, `stairStep`: the levels.
* `FurtherProofs.Orbifold.SquashedPicture.strandLine`: the strands as threads.
* `FurtherProofs.Orbifold.SquashedPicture.sideLine`, `turnLine`: the sides and the turns.
* `FurtherProofs.Orbifold.SquashedPicture.cornerLeg`: the legs in the bands.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- The band between two times in their distances from the middle. -/
theorem band_iff {c : Bool} {p q z : ℝ} (h : sheetTime c p < sheetTime c q) :
    (z ∈ Ioo (min p q) (max p q) ↔ sheetTime c z ∈ Ioo (sheetTime c p) (sheetTime c q)) ∧
      (z ∈ Icc (min p q) (max p q) ↔ sheetTime c z ∈ Icc (sheetTime c p) (sheetTime c q)) ∧
      (z ∈ runTime c p q ↔ sheetTime c z ∈ Icc (sheetTime c p) (sheetTime c q)) := by
  unfold sheetTime runTime at *
  cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true, cond_false, cond_true,
    mem_Ioo, mem_Icc] at *
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The two sheets see a time with opposite signs. -/
theorem sheetTime_not (c : Bool) (z : ℝ) : sheetTime (!c) z = -sheetTime c z := by
  simp only [sheetTime, outward_not, neg_mul]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- A triangle has a position in the order of the sweep. -/
theorem exists_position (x : RegionIndex g) :
    ∃ m : Fin (regionOrder g).length, (regionOrder g)[m] = .inl x := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (mem_regionOrder (.inl x : RegionStrand g))
  exact ⟨⟨k, hk⟩, e⟩

/-- The position of a triangle in the order of the sweep. -/
def position (x : RegionIndex g) : Fin (regionOrder g).length :=
  (exists_position x).choose

/-- The position of a triangle is its position. -/
theorem position_spec (x : RegionIndex g) : (regionOrder g)[position x] = .inl x :=
  (exists_position x).choose_spec

/-- Only the position of a triangle has it. -/
theorem eq_position {x : RegionIndex g} {m : Fin (regionOrder g).length}
    (h : (regionOrder g)[m] = .inl x) : m = position x :=
  position_unique (h.trans (position_spec x).symm)

/-- The leg at a corner. -/
def cornerIndex (x : RegionIndex g) (h : Bool) (k : Bool × Bool) : Fin 4 :=
  (exists_legCorner x h k).choose

/-- The leg at a corner has it. -/
theorem legCorner_cornerIndex (x : RegionIndex g) (h : Bool) (k : Bool × Bool) :
    legCorner x h (cornerIndex x h k) = k :=
  (exists_legCorner x h k).choose_spec

/-- The leg at the corner of a leg. -/
theorem cornerIndex_legCorner (x : RegionIndex g) (h : Bool) (j : Fin 4) :
    cornerIndex x h (legCorner x h j) = j :=
  legCorner_injective x h (legCorner_cornerIndex x h _)

namespace SquashedPicture

variable {E : Diagram A B} (P : SquashedPicture E.figure T sl R N coupon)

/-- The level of a layer at a distance from the middle no farther than a later one. -/
theorem levelSheet_le (c : Bool) (i : Fin 2) {m m' : ℕ} (h : m ≤ m')
    (hm' : m' ≤ (regionOrder g).length) : P.levelSheet c i m ≤ P.levelSheet c i m' := by
  rcases h.eq_or_lt with e | e
  · rw [e]
  · exact (P.levelSheet_mono c i e hm').le

/-- **A side spans the times up to its level** on each sheet. -/
theorem span_of_sheet {c : Bool} {i : Fin 2} {m : ℕ} (hm : m ≤ (regionOrder g).length) {z : ℝ}
    (h₀ : -P.cutTime 0 ≤ sheetTime c z) (h₁ : sheetTime c z ≤ P.levelSheet c i m) :
    z ∈ Icc (P.levelPoint false i m).2.2 (P.levelPoint true i m).2.2 := by
  have hf := (P.cutTime_zero_le i).trans (P.levelSheet_mem false i hm).1
  have ht := (P.cutTime_zero_le i).trans (P.levelSheet_mem true i hm).1
  simp only [levelSheet] at h₁ hf ht
  unfold sheetTime at *
  cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at * <;>
    constructor <;> linarith

/-- A point of a leg at the strand is off the middle time towards its own side. -/
theorem strand_sheet_pos (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) (up : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < sheetTime c (P.leg x c (strandLeg x up) t).2.2 := by
  obtain ⟨t₀, ht₀, -, -, -, -, hband, -, hmono⟩ := P.exists_legTurn c m hm up
  have hlow := ((P.lev_pos.trans (P.cutTime_lt _).2).trans_le
    (P.levelSheet_mem c (layerOf x) m.2.le).1)
  rcases le_or_gt t t₀ with h | h
  · exact hlow.trans (hband t ⟨ht.1, h⟩).1
  · cases up
    · have htop := P.lev_pos.trans (P.lev_lt_top x c)
      rcases ht.2.eq_or_lt with e | e
      · rw [e]; exact htop
      · have := hmono t ⟨h.le, ht.2⟩ 1 ⟨ht₀.2.le, le_rfl⟩ e
        simp only [outward, Bool.false_eq_true, if_false] at this
        change 0 < sheetTime c (P.leg x c (oldLeg x) t).2.2
        simp only [strandLeg, cond_false] at this
        linarith
    · have := hmono t₀ ⟨le_rfl, ht₀.2.le⟩ t ⟨h.le, ht.2⟩ h
      simp only [outward, if_true, one_mul] at this
      linarith [(hband t₀ ⟨ht₀.1, le_rfl⟩).1]

/-- A triangle is the last one before the level after it and the first one after the level
before. -/
theorem extremal_at {x x' : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) :
    (rayPlace (.inl x') < P.runLevel (m + 1) → rayPlace (.inl x') ≤ rayPlace (.inl x)) ∧
      (¬ rayPlace (.inl x') < P.runLevel m → rayPlace (.inl x) ≤ rayPlace (.inl x')) := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (mem_regionOrder (.inl x' : RegionStrand g))
  obtain ⟨h₁, -⟩ := P.runLevel_gap m.2.le ⟨k, hk⟩
  obtain ⟨-, h₂⟩ := P.runLevel_gap (m := (m : ℕ) + 1) m.2 ⟨k, hk⟩
  simp only [Fin.getElem_fin, e] at h₁ h₂
  have hg := P.gap_pos
  rcases lt_trichotomy k (m : ℕ) with h | h | h
  · exact ⟨fun _ => by
      have := rayPlace_lt (m := ⟨k, hk⟩) (m' := m) h
      rw [hm] at this
      simp only [Fin.getElem_fin, e] at this
      exact this.le, fun hn => absurd (by linarith [h₁ h]) hn⟩
  · subst h
    rw [Fin.getElem_fin, e] at hm
    rw [Sum.inl_injective hm]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact ⟨fun hn => absurd hn (by linarith [h₂ h]), fun _ => by
      have := rayPlace_lt (m := m) (m' := ⟨k, hk⟩) h
      rw [hm] at this
      simp only [Fin.getElem_fin, e] at this
      exact this.le⟩

/-- **A side leg up to the end of its run is on the segment** next to its triangle. -/
theorem exists_on_segment (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) (out : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : IsRim x out → if out then (P.leg x c (outLeg x out) t).2.1 ≤ P.last
      else P.cutTime (layerOf x) ≤ sheetTime c (P.leg x c (outLeg x out) t).2.2) :
    ∃ k ≤ (regionOrder g).length, ∃ u ∈ Icc (0 : ℝ) 1,
      P.segment c (layerOf x) k u = P.leg x c (outLeg x out) t := by
  have hg := P.gap_pos
  cases out
  · have hl : P.runLevel m + P.gap < rayPlace (.inl x) :=
      hm ▸ (P.runLevel_gap m.2.le m).2 le_rfl
    refine ⟨m, m.2.le, (P.isSegment c _ m.2.le).covers x rfl false
      (iff_of_false (fun hh => by linarith [hh.2]) Bool.false_ne_true) (fun x' hx' hiff => ?_) t ht
      h⟩
    have := (P.extremal_at (x' := x') m hm).2 fun hlt =>
      Bool.false_ne_true (hiff.1 ⟨hx', hlt⟩)
    simp only [outward, Bool.false_eq_true, if_false]
    linarith
  · have hr : rayPlace (.inl x) + P.gap < P.runLevel (m + 1) :=
      hm ▸ (P.runLevel_gap (m := (m : ℕ) + 1) m.2 m).1 (Nat.lt_succ_self _)
    refine ⟨(m : ℕ) + 1, m.2, (P.isSegment c _ m.2).covers x rfl true
      (iff_of_true ⟨rfl, by linarith⟩ rfl) (fun x' hx' hiff => ?_) t ht h⟩
    have := (P.extremal_at (x' := x') m hm).1 (hiff.2 rfl).2
    simp only [outward, if_true]
    linarith

/-- The coupon of a triangle is in the band. -/
theorem box_band (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) (a : unitSquare) :
    P.levelSheet c (layerOf x) m < sheetTime c (P.box x c a).2.2 ∧
      sheetTime c (P.box x c a).2.2 < P.levelSheet c (layerOf x) (m + 1) :=
  P.band_of_between c m hm rfl (.inr ((P.coupon_sheet x c).2.2 a))

/-- The coupon alone is in its band. -/
theorem coupon_alone (c : Bool) {x x' : RegionIndex g} (c' : Bool)
    (m m' : Fin (regionOrder g).length) (hm : (regionOrder g)[m] = .inl x)
    (hm' : (regionOrder g)[m'] = .inl x') (a : unitSquare)
    (h : sheetTime c (P.box x' c' a).2.2 ∈
      Icc (P.levelSheet c (layerOf x) m) (P.levelSheet c (layerOf x) (m + 1))) :
    x' = x ∧ c' = c := by
  obtain ⟨h₁, h₂⟩ := P.box_band c' m' hm' a
  have hpos : ∀ (d : Bool) (i : Fin 2) {k : ℕ}, k ≤ (regionOrder g).length →
      0 < P.levelSheet d i k := fun d i k hk =>
    (P.lev_pos.trans (P.cutTime_lt i).2).trans_le (P.levelSheet_mem d i hk).1
  obtain rfl : c' = c := by
    by_contra hne
    have hc : c' = !c := by revert hne; cases c <;> cases c' <;> simp
    have := sheetTime_not c (P.box x' c' a).2.2
    rw [← hc] at this
    linarith [h.1, hpos c (layerOf x) m.2.le, hpos c' (layerOf x') m'.2.le]
  refine ⟨?_, rfl⟩
  by_cases hlay : layerOf x' = layerOf x
  · rw [hlay] at h₁ h₂
    rcases lt_trichotomy m m' with hlt | e | hlt
    · have := P.levelSheet_le c' (layerOf x) (m := (m : ℕ) + 1) hlt m'.2.le
      linarith [h.2]
    · subst e
      rw [hm] at hm'
      exact (Sum.inl_injective hm').symm
    · have := P.levelSheet_le c' (layerOf x) (m := (m' : ℕ) + 1) hlt m.2.le
      linarith [h.1]
  · exfalso
    have key : ∀ i i' : Fin 2, i ≠ i' → (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by decide
    rcases key _ _ hlay with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h₁ h₂ <;> rw [e'] at h
    · linarith [(P.levelSheet_mem c' 0 (m := (m' : ℕ) + 1) m'.2).2,
        (P.levelSheet_mem c' 1 m.2.le).1, P.high_lt, h.1]
    · linarith [(P.levelSheet_mem c' 0 (m := (m : ℕ) + 1) m.2).2,
        (P.levelSheet_mem c' 1 m'.2.le).1, P.high_lt, h.2]

/-! ### The data -/

/-- The levels between the pieces. -/
def stairCut : Fin 4 → ℝ :=
  ![1 / 2 - P.cutTime 1, 1 / 2 - P.cutTime 0, 1 / 2 + P.cutTime 0, 1 / 2 + P.cutTime 1]

/-- The levels of the runs. -/
def stairStep (h : Bool) (i : Fin 2) (m : ℕ) : ℝ :=
  (P.levelPoint h i m).2.2

/-- The strand of a triangle off its band. -/
def triangleLine (h : Bool) (x : RegionIndex g) : ℝ → ℝ × ℝ × ℝ :=
  (P.exists_band h (position x) (position_spec x)).choose

/-- A leg in the band of its triangle. -/
def bandLeg (h : Bool) (x : RegionIndex g) : Fin 4 → ℝ → ℝ × ℝ × ℝ :=
  (P.exists_band h (position x) (position_spec x)).choose_spec.choose

/-- The legs in the bands by their corners. -/
def cornerLeg (h : Bool) (x : RegionIndex g) (k : Bool × Bool) : ℝ → ℝ × ℝ × ℝ :=
  P.bandLeg h x (cornerIndex x h k)

/-- What the pieces at a triangle are. -/
theorem band_spec (h : Bool) (x : RegionIndex g) :
    ShowsThread E.figure (regionFactor T sl (.inl x)) (P.triangleLine h x)
        (P.strandSpan h (layerOf x) (position x)) ∧
      (∀ z ∈ P.strandSpan h (layerOf x) (position x),
        |(P.triangleLine h x z).2.1 - rayPlace (.inl x)| < P.gap ∧
        (sheetTime h z < P.fin →
          layerSide (layerOf x) * (1 / 2 - (P.triangleLine h x z).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10))) ∧
      (∀ j, P.IsCorner h x (position x) j (P.bandLeg h x j)) ∧
      (∀ out, P.bandLeg h x (outLeg x out) 1 =
        P.levelPoint h (layerOf x) (if out then (position x : ℕ) + 1 else position x)) ∧
      (∀ out, ∀ v ∈ Icc (0 : ℝ) 1, (if out then v ≤ P.crossTime h (layerOf x) (position x + 1)
          else P.crossTime h (layerOf x) (position x) ≤ v) →
        ∃ u ∈ Icc (0 : ℝ) 1, P.bandLeg h x (outLeg x out) u =
          P.segment h (layerOf x) (if out then (position x : ℕ) + 1 else position x) v) ∧
      (∀ up, P.bandLeg h x (strandLeg x up) 1 =
        P.triangleLine h x (P.bandLeg h x (strandLeg x up) 1).2.2) ∧
      (∀ z, sheetTime h z ∈ Ico P.fin (1 / 2) →
        P.triangleLine h x z = P.endLine (.inl x) h z) ∧
      ∀ p : ℝ × ℝ × ℝ, P.cutTime 0 ≤ sheetTime h p.2.2 →
        ((∃ up, ∃ t ∈ Icc (0 : ℝ) 1, p = P.leg x h (strandLeg x up) t ∧
            p.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)) ∨
          ∃ z, sheetTime h z ∈
            Icc P.lev (sheetTime h (P.leg x h (oldLeg x) 1).2.2) ∧ p = P.stem x h z) →
        (∃ up, ∃ u ∈ Icc (0 : ℝ) 1, p = P.bandLeg h x (strandLeg x up) u) ∨
          p.2.2 ∈ P.strandSpan h (layerOf x) (position x) ∧ p = P.triangleLine h x p.2.2 :=
  (P.exists_band h (position x) (position_spec x)).choose_spec.choose_spec

/-- The strands as threads. -/
def strandLine (s : RegionStrand g) (h : Bool) : ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun x => P.triangleLine h x) (fun k => (P.exists_slotLine k h).choose) s

open Classical in
/-- A run passing a strand not of its layer. -/
def runnerLine (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length) : ℝ → ℝ × ℝ × ℝ :=
  if hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i then
    (P.exists_runnerLine h m hm).choose
  else fun _ => 0

/-- What a run passing a strand is. -/
theorem runnerLine_spec (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length)
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) :
    ShowsThread E.figure (T, true) (P.runnerLine h i m)
        (runTime h (P.stairStep h i m) (P.stairStep h i (m + 1))) ∧
      P.runnerLine h i m (P.stairStep h i m) = P.levelPoint h i m ∧
      P.runnerLine h i m (P.stairStep h i (m + 1)) = P.levelPoint h i (m + 1) ∧
      (∀ z ∈ runTime h (P.stairStep h i m) (P.stairStep h i (m + 1)),
        layerSide i * (1 / 2 - (P.runnerLine h i m z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
        (P.runnerLine h i m z).2.1 ≤ P.runLevel (m + 1) ∧
        ∀ m' : Fin (regionOrder g).length, m' < m →
          rayPlace (regionOrder g)[m'] + P.gap < (P.runnerLine h i m z).2.1) ∧
      ∀ u ∈ Icc (P.crossTime h i m) (P.crossTime h i (m + 1)),
        (P.segment h i m u).2.2 ∈ runTime h (P.stairStep h i m) (P.stairStep h i (m + 1)) ∧
          P.runnerLine h i m (P.segment h i m u).2.2 = P.segment h i m u := by
  rw [runnerLine, dif_pos hm]
  exact (P.exists_runnerLine h m hm).choose_spec

/-- The sides of the layers. -/
def sideLine (i : Fin 2) (right : Bool) : ℝ → ℝ × ℝ × ℝ :=
  bif right then (P.exists_rightSide i).choose else (P.exists_leftSide i).choose

/-- The turns of the runs. -/
def turnLine (h : Bool) (i : Fin 2) : ℝ → ℝ × ℝ × ℝ :=
  (P.exists_rightSide i).choose_spec.choose h

/-- What the left side is. -/
theorem leftLine_spec (i : Fin 2) :
    P.IsSide i false (P.stairStep false i 0) (P.stairStep true i 0) (P.sideLine i false) ∧
      (∀ h, P.sideLine i false (P.stairStep h i 0) = P.levelPoint h i 0) ∧
      ∀ x h, layerOf x = i → IsRim x false → ∀ t ∈ Icc (0 : ℝ) 1,
        sheetTime h (P.leg x h (outLeg x false) t).2.2 ≤ P.cutTime i →
          (P.leg x h (outLeg x false) t).2.2 ∈
              Icc (P.stairStep false i 0) (P.stairStep true i 0) ∧
            P.sideLine i false (P.leg x h (outLeg x false) t).2.2 =
              P.leg x h (outLeg x false) t :=
  (P.exists_leftSide i).choose_spec

/-- What the right side and the turns are. -/
theorem rightLine_spec (i : Fin 2) :
    let n := (regionOrder g).length
    P.IsSide i true (P.stairStep false i n) (P.stairStep true i n) (P.sideLine i true) ∧
      (∀ h, P.IsTurn h i (P.turnLine h i) ∧
        P.turnLine h i 1 = P.sideLine i true (P.stairStep h i n)) ∧
      ∀ x h, layerOf x = i → IsRim x true → ∀ t ∈ Icc (0 : ℝ) 1,
        P.last < (P.leg x h (outLeg x true) t).2.1 →
          ((∃ u ∈ Icc (0 : ℝ) 1, P.turnLine h i u = P.leg x h (outLeg x true) t) ∧
            P.cutTime i < sheetTime h (P.leg x h (outLeg x true) t).2.2) ∨
          (P.leg x h (outLeg x true) t).2.2 ∈
              Icc (P.stairStep false i n) (P.stairStep true i n) ∧
            P.sideLine i true (P.leg x h (outLeg x true) t).2.2 = P.leg x h (outLeg x true) t :=
  (P.exists_rightSide i).choose_spec.choose_spec

/-! ### The spans -/

/-- The band of a level in the distances from the middle. -/
theorem band_step (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length) (z : ℝ) :
    let p := P.stairStep h i m
    let q := P.stairStep h i (m + 1)
    (z ∈ Ioo (min p q) (max p q) ↔
        sheetTime h z ∈ Ioo (P.levelSheet h i m) (P.levelSheet h i (m + 1))) ∧
      (z ∈ Icc (min p q) (max p q) ↔
        sheetTime h z ∈ Icc (P.levelSheet h i m) (P.levelSheet h i (m + 1))) ∧
      (z ∈ runTime h p q ↔
        sheetTime h z ∈ Icc (P.levelSheet h i m) (P.levelSheet h i (m + 1))) :=
  band_iff (P.levelSheet_lt h i m)

/-- The times outside the middle piece on a side. -/
theorem mem_outside {h : Bool} {z : ℝ} :
    z ∈ runTime h (P.stairCut (bif h then 2 else 1)) (bif h then 1 else 0) ∩ Ioo 0 1 ↔
      sheetTime h z ∈ Ico (P.cutTime 0) (1 / 2) := by
  have h1 : P.stairCut 1 = 1 / 2 - P.cutTime 0 := rfl
  have h2 : P.stairCut 2 = 1 / 2 + P.cutTime 0 := rfl
  have := P.lev_lt
  have := P.lev_pos
  unfold runTime sheetTime
  cases h <;>
    simp only [outward, Bool.false_eq_true, if_false, if_true, cond_false, cond_true, h1, h2,
      mem_inter_iff, mem_Icc, mem_Ioo, mem_Ico] <;>
    constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩; constructor <;> linarith
  · rintro ⟨h₁, h₂⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩; constructor <;> linarith
  · rintro ⟨h₁, h₂⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The times of the strand of a triangle. -/
theorem mem_threadSpan_triangle {h : Bool} {x : RegionIndex g} {z : ℝ} :
    z ∈ threadSpan P.stairCut P.stairStep (.inl x) h ↔
      z ∈ P.strandSpan h (layerOf x) (position x) := by
  unfold threadSpan strandSpan
  simp only [mem_ofPred_eq, ← P.mem_outside]
  refine and_congr_right fun _ => ⟨fun H hb => ?_, fun H x' ex m hm em => ?_⟩
  · exact H x rfl (position x) (position x).2 (position_spec x)
      ((P.band_step h _ (position x) z).1.2 hb)
  · obtain rfl : x = x' := Sum.inl_injective ex
    intro hb
    refine H ?_
    rw [← eq_position (m := ⟨m, hm⟩) em]
    exact (P.band_step h _ ⟨m, hm⟩ z).1.1 hb

/-- The times of the strand of a slot. -/
theorem mem_threadSpan_slot {h : Bool} {k : Fin g} {z : ℝ} :
    z ∈ threadSpan P.stairCut P.stairStep (.inr k : RegionStrand g) h ↔
      sheetTime h z ∈ Ico (P.cutTime 0) (1 / 2) := by
  unfold threadSpan
  simp only [mem_ofPred_eq, ← P.mem_outside, reduceCtorEq, IsEmpty.forall_iff, implies_true,
    and_true]

/-- The times of a side. -/
theorem sideSpan_eq (i : Fin 2) (right : Bool) :
    sideSpan P.stairStep g i right =
      Icc (P.stairStep false i (bif right then (regionOrder g).length else 0))
        (P.stairStep true i (bif right then (regionOrder g).length else 0)) :=
  rfl

/-- A run is on the left of the right side of its layer. -/
theorem last_lt_side {h : Bool} {i : Fin 2} {z : ℝ} {m : ℕ} (hm : m ≤ (regionOrder g).length)
    (h₀ : P.cutTime 0 ≤ sheetTime h z) (h₁ : sheetTime h z ≤ P.levelSheet h i m) :
    P.last < (P.sideLine i true z).2.1 := by
  have := (P.rightLine_spec i).1.beyond z (P.span_of_sheet le_rfl
    (by linarith [P.lev_pos, P.lev_lt]) (h₁.trans (P.levelSheet_le h i hm le_rfl)))
  rwa [if_pos rfl] at this

end SquashedPicture

end FurtherProofs.Orbifold

end

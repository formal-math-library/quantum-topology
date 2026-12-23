/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedRuns

/-!
# The levels of the squashed runs

The levels of the stair of a layer are the heights where its run crosses the places of the levels,
and the cut at the start.  They increase, a coupon of a triangle lies between the two levels about
its strand, and so does every height that is between the two side legs of the triangle.

## Main definitions

* `FurtherProofs.Orbifold.SquashedPicture.segment`: the segment of a run at a level.
* `FurtherProofs.Orbifold.SquashedPicture.levelPoint`: the point of a run at a level.
* `FurtherProofs.Orbifold.SquashedPicture.levelSheet`: its distance from the middle time.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.levelSheet_lt`: the levels increase.
* `FurtherProofs.Orbifold.SquashedPicture.band_of_between`: what is between the side legs of a
  triangle is between the levels about it.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- The strand at a position of the order determines the position. -/
theorem position_unique {m m' : Fin (regionOrder g).length}
    (h : (regionOrder g)[m] = (regionOrder g)[m']) : m = m' := by
  rcases lt_trichotomy m m' with hlt | e | hlt
  · exact absurd (congrArg rayPlace h) (rayPlace_lt hlt).ne
  · exact e
  · exact absurd (congrArg rayPlace h) (rayPlace_lt hlt).ne'

namespace SquashedPicture

variable (P : SquashedPicture E.figure T sl R N coupon)

/-- The triangles of a layer on the left of a level. -/
def leftOf (i : Fin 2) (m : ℕ) : Set (RegionIndex g) :=
  {x | layerOf x = i ∧ rayPlace (.inl x) < P.runLevel m}

/-- The segment of a run at a level. -/
def segment (c : Bool) (i : Fin 2) (m : ℕ) : ℝ → ℝ × ℝ × ℝ :=
  (P.exists_segments c i).choose (P.leftOf i m)

/-- The segments are segments. -/
theorem isSegment (c : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) :
    P.IsSegment c i (P.leftOf i m) (P.segment c i m) :=
  (P.exists_segments c i).choose_spec m hm

/-- A level is good for the segment at it. -/
theorem leftOf_good (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) (x : RegionIndex g)
    (hx : layerOf x = i) :
    P.room < |P.runLevel m - rayPlace (.inl x)| ∧
      (x ∈ P.leftOf i m ↔ rayPlace (.inl x) < P.runLevel m) :=
  ⟨P.room_lt.trans ((P.runLevel_apart hm).2 _), ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩⟩

/-- A run crosses each of its levels once. -/
theorem exists_crossTime (c : Bool) (i : Fin 2) (m : ℕ) :
    ∃ θ : ℝ, (m = 0 → θ = 0) ∧ (0 < m → m ≤ (regionOrder g).length →
      θ ∈ Ioc (0 : ℝ) 1 ∧ (P.segment c i m θ).2.1 = P.runLevel m ∧
      (∀ u ∈ Ico 0 θ, (P.segment c i m u).2.1 < P.runLevel m) ∧
      ∀ u ∈ Ioc θ 1, P.runLevel m < (P.segment c i m u).2.1) := by
  by_cases h : 0 < m ∧ m ≤ (regionOrder g).length
  · obtain ⟨θ, hθ⟩ := (P.isSegment c i h.2).crossing _ (P.runLevel_apart h.2).1
      (P.leftOf_good i h.2)
    exact ⟨θ, fun e => absurd e h.1.ne', fun _ _ => hθ⟩
  · exact ⟨0, fun _ => rfl, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩

/-- The time on its segment where a run is at a level. -/
def crossTime (c : Bool) (i : Fin 2) (m : ℕ) : ℝ :=
  (P.exists_crossTime c i m).choose

/-- The point of a run at a level. -/
def levelPoint (c : Bool) (i : Fin 2) (m : ℕ) : ℝ × ℝ × ℝ :=
  P.segment c i m (P.crossTime c i m)

/-- The distance from the middle time of a level. -/
def levelSheet (c : Bool) (i : Fin 2) (m : ℕ) : ℝ :=
  sheetTime c (P.levelPoint c i m).2.2

/-- At the start a run is at the start of its first segment. -/
theorem crossTime_zero (c : Bool) (i : Fin 2) : P.crossTime c i 0 = 0 :=
  (P.exists_crossTime c i 0).choose_spec.1 rfl

/-- What the time of a level says. -/
theorem crossTime_spec (c : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) :
    P.crossTime c i m ∈ Icc (0 : ℝ) 1 ∧
      (∀ u ∈ Ico 0 (P.crossTime c i m), (P.segment c i m u).2.1 < P.runLevel m) ∧
      (0 < m → 0 < P.crossTime c i m ∧ (P.levelPoint c i m).2.1 = P.runLevel m ∧
        ∀ u ∈ Ioc (P.crossTime c i m) 1, P.runLevel m < (P.segment c i m u).2.1) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · rw [P.crossTime_zero]
    exact ⟨left_mem_Icc.2 zero_le_one, fun u hu => absurd hu.2 hu.1.not_gt,
      fun h => absurd h (lt_irrefl 0)⟩
  · obtain ⟨hθ, e, hb, ha⟩ := (P.exists_crossTime c i m).choose_spec.2 h hm
    exact ⟨Ioc_subset_Icc_self hθ, hb, fun _ => ⟨hθ.1, e, ha⟩⟩

/-- No triangle of a layer is left of the start. -/
theorem notMem_leftOf_zero (i : Fin 2) (x : RegionIndex g) : x ∉ P.leftOf i 0 := fun h => by
  have := h.2
  rw [runLevel, if_pos rfl] at this
  linarith [P.first_lt (.inl x), P.gap_pos]

/-- All triangles of a layer are left of the last level. -/
theorem mem_leftOf_last {i : Fin 2} {x : RegionIndex g} (hx : layerOf x = i) :
    x ∈ P.leftOf i (regionOrder g).length := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (mem_regionOrder (.inl x : RegionStrand g))
  refine ⟨hx, ?_⟩
  have := (P.runLevel_gap le_rfl ⟨k, hk⟩).1 hk
  simp only [Fin.getElem_fin, e] at this
  linarith [P.gap_pos]

/-- **The start of a run** is before the first place at the cut. -/
theorem levelPoint_zero (c : Bool) (i : Fin 2) :
    (P.levelPoint c i 0).2.1 < P.first ∧ P.levelSheet c i 0 = P.cutTime i ∧
      ∃ x, layerOf x = i ∧ IsRim x false ∧
        ∃ t ∈ Icc (0 : ℝ) 1, P.levelPoint c i 0 = P.leg x c (outLeg x false) t := by
  simp only [levelSheet, levelPoint, P.crossTime_zero]
  rcases (P.isSegment c i (Nat.zero_le _)).start with ⟨x, hx, -⟩ | ⟨-, h⟩
  · exact absurd hx (P.notMem_leftOf_zero i x)
  · exact h

/-- **The end of a run** is the end of its last segment, at the last place. -/
theorem crossTime_last (c : Bool) (i : Fin 2) :
    P.crossTime c i (regionOrder g).length = 1 := by
  set n := (regionOrder g).length with hn
  have hn0 : 0 < n := by
    obtain ⟨x, -⟩ := exists_layer (g := g) 0
    exact List.length_pos_of_mem (mem_regionOrder (.inl x))
  obtain ⟨hθ, -, h⟩ := P.crossTime_spec c i (m := n) le_rfl
  rcases (P.isSegment c i (m := n) le_rfl).stop with ⟨x, hx, hxi, -⟩ | ⟨-, he, -⟩
  · exact absurd (P.mem_leftOf_last hxi) hx
  · refine le_antisymm hθ.2 (not_lt.1 fun hlt => ((h hn0).2.2 1 ⟨hlt, le_rfl⟩).ne' ?_)
    rw [he, runLevel, if_neg hn0.ne', dif_neg (lt_irrefl _)]

/-- **At a strand of another layer or a slot a run keeps its segment** and moves on. -/
theorem segment_succ (c : Bool) {i : Fin 2} (m : Fin (regionOrder g).length)
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) :
    P.segment c i (m + 1) = P.segment c i m ∧
      P.crossTime c i m < P.crossTime c i (m + 1) := by
  have hm' : (m : ℕ) + 1 ≤ (regionOrder g).length := m.2
  have hset : P.leftOf i (m + 1) = P.leftOf i m := by
    ext x
    simp only [leftOf, mem_ofPred_eq]
    refine and_congr_right fun hx => ?_
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (mem_regionOrder (.inl x : RegionStrand g))
    have hkm : k ≠ m := fun ek => hm x (by subst ek; simpa [Fin.getElem_fin] using e) hx
    obtain ⟨h₁, h₂⟩ := P.runLevel_gap m.2.le ⟨k, hk⟩
    obtain ⟨h₃, h₄⟩ := P.runLevel_gap hm' ⟨k, hk⟩
    simp only [Fin.getElem_fin, e] at h₁ h₂ h₃ h₄
    have := P.gap_pos
    rcases lt_or_gt_of_ne hkm with hlt | hlt
    · exact iff_of_true (by linarith [h₃ (by omega)]) (by linarith [h₁ hlt])
    · exact iff_of_false (by linarith [h₄ (by omega)]) (by linarith [h₂ hlt.le])
  have hseg : P.segment c i (m + 1) = P.segment c i m := by rw [segment, hset, ← segment]
  refine ⟨hseg, ?_⟩
  obtain ⟨hθ, hb, ha⟩ := P.crossTime_spec c i m.2.le
  obtain ⟨hθ', hb', ha'⟩ := P.crossTime_spec c i hm'
  obtain ⟨h0, e', -⟩ := ha' (Nat.succ_pos _)
  rcases Nat.eq_zero_or_pos (m : ℕ) with e | e
  · have : P.crossTime c i (m : ℕ) = 0 := by rw [e]; exact P.crossTime_zero c i
    rwa [this]
  · obtain ⟨-, em, hab⟩ := ha e
    refine not_le.1 fun hle => ?_
    have hlev := P.runLevel_lt (Nat.lt_succ_self (m : ℕ)) hm'
    rw [levelPoint, hseg] at e'
    rcases hle.eq_or_lt with e'' | e''
    · rw [e'', ← levelPoint, em] at e'
      exact hlev.ne e'
    · have := hb _ ⟨hθ'.1, e''⟩
      linarith

/-- **At a triangle of the layer** the segment before ends and the one after starts at the
coupon, and both are seen from the triangle. -/
theorem segment_own (c : Bool) {i : Fin 2} (m : Fin (regionOrder g).length) {x : RegionIndex g}
    (hm : (regionOrder g)[m] = .inl x) (hx : layerOf x = i) :
    P.segment c i m 1 = P.leg x c (outLeg x false) 0 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, P.IsNearSide x c false (P.segment c i m u)) ∧
      P.segment c i (m + 1) 0 = P.leg x c (outLeg x true) 0 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, P.IsNearSide x c true (P.segment c i (m + 1) u)) ∧
      P.crossTime c i m < 1 ∧ 0 < P.crossTime c i (m + 1) := by
  have hm' : (m : ℕ) + 1 ≤ (regionOrder g).length := m.2
  have hl : P.runLevel m + P.gap < rayPlace (.inl x) :=
    hm ▸ (P.runLevel_gap m.2.le m).2 le_rfl
  have hr : rayPlace (.inl x) + P.gap < P.runLevel (m + 1) :=
    hm ▸ (P.runLevel_gap hm' m).1 (Nat.lt_succ_self _)
  have hg := P.gap_pos
  have hnot : x ∉ P.leftOf i m := fun h => by linarith [h.2]
  have hin : x ∈ P.leftOf i (m + 1) := ⟨hx, by linarith⟩
  -- the nearest triangle of the layer on either side of the level is `x`
  have hpos : ∀ {x' : RegionIndex g}, layerOf x' = i →
      (x' ∉ P.leftOf i m → rayPlace (.inl x) ≤ rayPlace (.inl x')) ∧
        (x' ∈ P.leftOf i (m + 1) → rayPlace (.inl x') ≤ rayPlace (.inl x)) := by
    intro x' hx'
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (mem_regionOrder (.inl x' : RegionStrand g))
    obtain ⟨h₁, -⟩ := P.runLevel_gap m.2.le ⟨k, hk⟩
    obtain ⟨-, h₄⟩ := P.runLevel_gap hm' ⟨k, hk⟩
    simp only [Fin.getElem_fin, e] at h₁ h₄
    rcases lt_trichotomy k (m : ℕ) with hlt | ek | hlt
    · refine ⟨fun h => absurd ⟨hx', by linarith [h₁ hlt]⟩ h, fun _ => ?_⟩
      linarith [h₁ hlt]
    · subst ek
      rw [Fin.getElem_fin, e] at hm
      rw [Sum.inl_injective hm]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · refine ⟨fun _ => ?_, fun h => absurd h.2 (by linarith [h₄ (by omega)])⟩
      linarith [h₄ (by omega)]
  have hleft : P.segment c i m 1 = P.leg x c (outLeg x false) 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, P.IsNearSide x c false (P.segment c i m u) := by
    rcases (P.isSegment c i m.2.le).stop with ⟨x', hx', hi', hmin, h⟩ | ⟨hall, -⟩
    · obtain rfl : x' = x := Sum.inl_injective
        (rayPlace_injective (le_antisymm (hmin x hnot hx) ((hpos hi').1 hx')))
      exact h
    · exact absurd (hall x hx) hnot
  have hright : P.segment c i (m + 1) 0 = P.leg x c (outLeg x true) 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, P.IsNearSide x c true (P.segment c i (m + 1) u) := by
    rcases (P.isSegment c i hm').start with ⟨x', hx', hi', hmax, h⟩ | ⟨hall, -⟩
    · obtain rfl : x' = x := Sum.inl_injective
        (rayPlace_injective (le_antisymm ((hpos hi').2 hx') (hmax x hin hx)))
      exact h
    · exact absurd hin (hall x hx)
  refine ⟨hleft.1, hleft.2, hright.1, hright.2, ?_, ((P.crossTime_spec c i hm').2.2
    (Nat.succ_pos _)).1⟩
  obtain ⟨hθ, -, ha⟩ := P.crossTime_spec c i m.2.le
  refine hθ.2.lt_of_ne fun e => ?_
  rcases Nat.eq_zero_or_pos (m : ℕ) with e0 | e0
  · rw [e0, P.crossTime_zero] at e
    exact zero_ne_one e
  · have := (ha e0).2.1
    rw [levelPoint, e, hleft.1] at this
    linarith [(abs_lt.1 (P.side_start x c false).2).1, P.room_lt]

/-- The starts of the two side legs are on the two edges of the coupon. -/
theorem coupon_sheet (x : RegionIndex g) (c : Bool) :
    sheetTime c (P.leg x c (outLeg x false) 0).2.2 <
        sheetTime c (P.leg x c (outLeg x true) 0).2.2 ∧
      (∀ j, sheetTime c (P.leg x c j 0).2.2 ∈ Icc (sheetTime c (P.leg x c (outLeg x false) 0).2.2)
        (sheetTime c (P.leg x c (outLeg x true) 0).2.2)) ∧
      ∀ a, sheetTime c (P.box x c a).2.2 ∈ Icc (sheetTime c (P.leg x c (outLeg x false) 0).2.2)
        (sheetTime c (P.leg x c (outLeg x true) 0).2.2) := by
  obtain ⟨-, l, r, lo, hi, -, hlh, -, hfun, hleg⟩ := P.box_mem x c
  have key : ∀ j, (P.leg x c j 0).2.2 = bif (legCorner x c j).1 then hi else lo := fun j => by
    obtain ⟨⟨u, -, e⟩, -⟩ := hleg j
    rw [e]
  have hbetween : ∀ h ∈ Icc lo hi,
      sheetTime c h ∈ Icc (sheetTime c (bif (false == c) then hi else lo))
        (sheetTime c (bif (true == c) then hi else lo)) := fun h hh => by
    cases c <;> simp [sheetTime, outward] <;> constructor <;> linarith [hh.1, hh.2]
  simp only [key, (outLeg_corner T sl x c false).1, (outLeg_corner T sl x c true).1]
  refine ⟨?_, fun j => hbetween _ ?_, fun a => hbetween _ ?_⟩
  · cases c <;> simp [sheetTime, outward] <;> linarith
  · cases (legCorner x c j).1 <;> simp [hlh.le]
  · rw [hfun]
    constructor <;> nlinarith [a.2.2.1, a.2.2.2, hlh]

/-- **What is between the two side legs of a triangle is between the levels about it**: strictly
between all their points out of the room, or on the coupon. -/
theorem band_of_between (c : Bool) {i : Fin 2} (m : Fin (regionOrder g).length)
    {x : RegionIndex g} (hm : (regionOrder g)[m] = .inl x) (hx : layerOf x = i) {s : ℝ}
    (h : (∀ out, ∀ t' ∈ Icc (0 : ℝ) 1,
        (P.leg x c (outLeg x out) t').2.1 ∈ Icc P.first P.last →
        P.room ≤ |(P.leg x c (outLeg x out) t').2.1 - rayPlace (.inl x)| →
          0 < outward out * (sheetTime c (P.leg x c (outLeg x out) t').2.2 - s)) ∨
      s ∈ Icc (sheetTime c (P.leg x c (outLeg x false) 0).2.2)
        (sheetTime c (P.leg x c (outLeg x true) 0).2.2)) :
    P.levelSheet c i m < s ∧ s < P.levelSheet c i (m + 1) := by
  have hm' : (m : ℕ) + 1 ≤ (regionOrder g).length := m.2
  obtain ⟨e₁, n₁, e₂, n₂, hθ₁, hθ₂⟩ := P.segment_own c m hm hx
  obtain ⟨hθ, -, ha⟩ := P.crossTime_spec c i m.2.le
  obtain ⟨hθ', -, ha'⟩ := P.crossTime_spec c i hm'
  have hl : P.runLevel m + P.gap < rayPlace (.inl x) :=
    hm ▸ (P.runLevel_gap m.2.le m).2 le_rfl
  have hr : rayPlace (.inl x) + P.gap < P.runLevel (m + 1) :=
    hm ▸ (P.runLevel_gap hm' m).1 (Nat.lt_succ_self _)
  rcases h with h | h
  · constructor
    · rcases n₁ _ hθ with ⟨t, ht, e, hr'⟩ | ⟨-, t, ht, hr', hf, hs⟩
      · rcases Nat.eq_zero_or_pos (m : ℕ) with e0 | e0
        · have := (P.levelPoint_zero c i).1
          rw [levelPoint, show (0 : ℕ) = (m : ℕ) from e0.symm] at this
          exact absurd hr'.1 this.not_ge
        · have ea := (ha e0).2.1
          rw [levelPoint] at ea
          have hfar : P.room ≤ |(P.leg x c (outLeg x false) t).2.1 - rayPlace (.inl x)| := by
            rw [← e, ea]
            exact le_abs.2 (.inr (by linarith [P.room_lt]))
          have := h false t ht (e ▸ hr') hfar
          simp only [outward, Bool.false_eq_true, if_false] at this
          rw [levelSheet, levelPoint, e]
          linarith
      · have := h false t ht hr' hf
        simp only [outward, Bool.false_eq_true, if_false] at this hs
        rw [levelSheet, levelPoint]
        linarith
    · rcases n₂ _ hθ' with ⟨t, ht, e, hr'⟩ | ⟨-, t, ht, hr', hf, hs⟩
      · have ea := (ha' (Nat.succ_pos _)).2.1
        rw [levelPoint] at ea
        have hfar : P.room ≤ |(P.leg x c (outLeg x true) t).2.1 - rayPlace (.inl x)| := by
          rw [← e, ea]
          exact le_abs.2 (.inl (by linarith [P.room_lt]))
        have := h true t ht (e ▸ hr') hfar
        simp only [outward, if_true, one_mul] at this
        rw [levelSheet, levelPoint, e]
        linarith
      · have := h true t ht hr' hf
        simp only [outward, if_true, one_mul] at this hs
        rw [levelSheet, levelPoint]
        linarith
  · have l₁ := sheet_lt_of_rises (P.isSegment c i m.2.le).rises hθ
      (right_mem_Icc.2 zero_le_one) hθ₁
    have l₂ := sheet_lt_of_rises (P.isSegment c i hm').rises (left_mem_Icc.2 zero_le_one) hθ' hθ₂
    rw [e₁] at l₁
    rw [e₂] at l₂
    exact ⟨l₁.trans_le h.1, h.2.trans_lt l₂⟩

/-- **The levels increase.** -/
theorem levelSheet_lt (c : Bool) (i : Fin 2) (m : Fin (regionOrder g).length) :
    P.levelSheet c i m < P.levelSheet c i (m + 1) := by
  by_cases hown : ∃ x, (regionOrder g)[m] = .inl x ∧ layerOf x = i
  · obtain ⟨x, hm, hx⟩ := hown
    obtain ⟨h, -, -⟩ := P.coupon_sheet x c
    exact (P.band_of_between c m hm hx (.inr ⟨le_rfl, h.le⟩)).1.trans
      (P.band_of_between c m hm hx (.inr ⟨le_rfl, h.le⟩)).2
  · push Not at hown
    obtain ⟨e, hlt⟩ := P.segment_succ c m hown
    simp only [levelSheet, levelPoint, e]
    exact sheet_lt_of_rises (P.isSegment c i m.2.le).rises (P.crossTime_spec c i m.2.le).1
      (P.crossTime_spec c i (m := (m : ℕ) + 1) m.2).1 hlt

/-- A later level is farther from the middle. -/
theorem levelSheet_mono (c : Bool) (i : Fin 2) {m m' : ℕ} (h : m < m')
    (hm' : m' ≤ (regionOrder g).length) : P.levelSheet c i m < P.levelSheet c i m' := by
  induction m' with
  | zero => omega
  | succ k ih =>
    have hk := P.levelSheet_lt c i ⟨k, hm'⟩
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with e | e
    · rw [e]; exact hk
    · exact (ih e (Nat.le_of_succ_le hm')).trans hk

/-- **The levels are in the times of the layer.** -/
theorem levelSheet_mem (c : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) :
    P.levelSheet c i m ∈ Ico (P.cutTime i) (P.high i) :=
  (P.isSegment c i hm).time _ (P.crossTime_spec c i hm).1

end SquashedPicture

end FurtherProofs.Orbifold

end

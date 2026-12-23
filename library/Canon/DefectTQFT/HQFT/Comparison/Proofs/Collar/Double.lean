/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Pattern
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Region
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.TurnedPoints
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Book

/-!
# The double of a segment

Each slot of a segment has four triangles of the turned stage: two at the slit and the halves of
the gaps beside it.  Two copies of them, glued along the outer sides, make the double of the
segment.  All of them are at the bottom or the top of the page and only the sides of the slits are
free.  In the upper copy the orientation is turned.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.Cell`, `index`: the triangles of a segment.
* `FieldTheoryResults.PinchCollar.Segment.DoublePoint`, `sheet`: the double.
* `FieldTheoryResults.PinchCollar.Segment.doublePattern`: its pattern.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.exists_index_eq`: the cells are all triangles of the segment.
* `FieldTheoryResults.PinchCollar.Segment.doublePattern_tri`: the triangles of the pattern.
-/

open Set Function
open Relation (EqvGen)
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex weight spread)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.Orbifold (edgeTransfer edgeTransfer_self edgeTransfer_succAbove)

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {n : ℕ}

/-- The weights at an edge depend on its two corners only. -/
theorem weight_succAbove_congr {i i' : Fin (4 * (n + 1))} {p p' : Fin 3}
    (h : ∀ l, turnedRow n i (p.succAbove l) = turnedRow n i' (p'.succAbove l))
    (u : stdSimplex ℝ (Fin 2)) :
    weight (turnedRow n) i (stdSimplex.map p.succAbove u) =
      weight (turnedRow n) i' (stdSimplex.map p'.succAbove u) := by
  funext v
  have e : ∀ (j : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)), weight (turnedRow n) j q v =
      ∑ l, q l • if turnedRow n j l = v then (1 : ℝ) else 0 := fun j q =>
    Finset.sum_congr rfl fun l _ => by split <;> simp
  rw [e, e, Model.sum_map_smul p.succAbove u fun l => if turnedRow n i l = v then (1 : ℝ) else 0,
    Model.sum_map_smul p'.succAbove u fun l => if turnedRow n i' l = v then (1 : ℝ) else 0]
  simp only [h]

variable (w : List (Fin (n - 1) × Bool))

/-- Triangles with equal weights are one point off the slits and off the middles of the gaps. -/
theorem tri_eq_of_turnedWeight_eq {x x' : Index n} {q q' : stdSimplex ℝ (Fin 3)}
    (hx : ∀ g b, x = .inr (.inl (g, b)) → q 0 = 0 ∨ q 2 = 0)
    (hx' : ∀ g b, x' = .inr (.inl (g, b)) → q' 0 = 0 ∨ q' 2 = 0)
    (hs : ∀ k, weight (turnedRow n) (number n x) q (.leftEnd k) = 0 ∨
      weight (turnedRow n) (number n x) q (.rightEnd k) = 0)
    (h : weight (turnedRow n) (number n x) q = weight (turnedRow n) (number n x') q') :
    (turnedLayering w).tri 0 (number n x) q = (turnedLayering w).tri 0 (number n x') q' := by
  have raw : ∀ {x : Index n} {q}, (∀ g b, x = .inr (.inl (g, b)) → q 0 = 0 ∨ q 2 = 0) →
      ∃ z r, (turnedLayering w).tri 0 (number n x) q = (bookSchedule w).tri 0 (number n z) r ∧
        weight (rowCorners n) (number n z) r = weight (turnedRow n) (number n x) q := by
    intro x q hx
    obtain ⟨z, r, e, ⟨-, -, hW⟩ | ⟨g, b, c, rfl, rfl, hW⟩⟩ := exists_book w x q
    · exact ⟨z, r, e, hW⟩
    refine ⟨_, r, e, hW.trans ?_⟩
    rw [turnedWeight_gap]
    refine congrArg _ (stdSimplex.ext (funext fun m => ?_))
    obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply (halfLift b q)
    have hm : min (halfLift b q 0) (halfLift b q 3) = 0 := by
      have hy : halfLift b q 0 = q 0 ∧ halfLift b q 3 = q 2 := by
        cases b
        · exact ⟨stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 0,
            stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 2⟩
        · exact ⟨stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 0,
            stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 2⟩
      rw [hy.1, hy.2]
      rcases hx g b rfl with h | h <;> rw [h]
      · exact min_eq_left (q.2.1 2)
      · exact min_eq_right (q.2.1 0)
    fin_cases m <;> simp [f₀, f₁, f₂, f₃, hm]
  obtain ⟨z, r, e, hW⟩ := raw hx
  obtain ⟨z', r', e', hW'⟩ := raw hx'
  rw [e, e']
  exact tri_eq_of_weight_eq w (hW.trans (h.trans hW'.symm)) fun k => by rw [hW]; exact hs k

namespace Segment

variable (s : Segment n)

/-- The triangles of a segment: at the slit of a slot, `false` below, or half of a gap beside it,
`false` before. -/
abbrev Cell : Type :=
  Fin s.size × (Bool ⊕ Bool)

/-- A slot of the segment. -/
def slot (j : Fin s.size) : Fin n :=
  ⟨s.first + j, by have := s.first_add_le; omega⟩

/-- The gap on a side of a slot. -/
def gapOf (j : Fin s.size) (b : Bool) : Fin (n + 1) :=
  bif b then (s.slot j).succ else (s.slot j).castSucc

/-- A cell as a triangle of the turned stage. -/
def index : s.Cell → Index n
  | (j, .inl b) => .inl (s.slot j, b)
  | (j, .inr b) => .inr (.inl (s.gapOf j b, !b))

/-- The corners of a cell. -/
def cellCorners : s.Cell → Fin 3 → Vertex n
  | (j, .inl false) => ![.bottom, .leftEnd (s.slot j), .rightEnd (s.slot j)]
  | (j, .inl true) => ![.leftEnd (s.slot j), .rightEnd (s.slot j), .top]
  | (j, .inr b) => ![.bottom, bif b then .rightEnd (s.slot j) else .leftEnd (s.slot j), .top]

/-- They are the corners in the turned stage. -/
theorem turnedRow_index (c : s.Cell) : turnedRow n (number n (s.index c)) = s.cellCorners c := by
  rcases c with ⟨j, (_ | _) | (_ | _)⟩ <;>
    simp [turnedRow, index, turnedCorners, cellCorners, gapOf, gapLeft, gapRight]

/-- Different cells are different triangles. -/
theorem index_injective : Injective s.index := by
  rintro ⟨j, (_ | _) | (_ | _)⟩ ⟨j', (_ | _) | (_ | _)⟩ h <;>
    simp_all [index, gapOf, slot, Fin.ext_iff]

/-- The cells are triangles of the segment. -/
theorem index_mem (c : s.Cell) :
    number n (s.index c) ∈ segmentTriangles n s.first s.size := by
  rw [number_mem_segmentTriangles_iff s.first_add_le]
  rcases c with ⟨j, b | (_ | _)⟩ <;> simp [index, place, gapOf, slot]

/-- **Every triangle of the segment is a cell.** -/
theorem exists_index_eq {i : Fin (4 * (n + 1))} (h : i ∈ segmentTriangles n s.first s.size) :
    ∃ c, number n (s.index c) = i := by
  obtain ⟨x, rfl⟩ := (number n).surjective i
  obtain ⟨h₁, h₂⟩ := (number_mem_segmentTriangles_iff s.first_add_le x).1 h
  suffices ∃ c, s.index c = x from this.imp fun c hc => congrArg (number n) hc
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · simp only [place] at h₁ h₂
    exact ⟨(⟨k - s.first, by omega⟩, .inl b), by simp [index, slot, Fin.ext_iff]; omega⟩
  · cases b <;> simp only [place, cond_true, cond_false, add_zero] at h₁ h₂
    · exact ⟨(⟨g - s.first - 1, by omega⟩, .inr true), by
        simp [index, slot, gapOf, Fin.ext_iff]; omega⟩
    · exact ⟨(⟨g - s.first, by omega⟩, .inr false), by
        simp [index, slot, gapOf, Fin.ext_iff]; omega⟩
  · cases b <;> simp only [place, cond_true, cond_false] at h₁ h₂
    · omega
    · have := s.first_add_le
      omega

/-- An end of a slot of the segment is a corner of no other triangle. -/
theorem mem_of_end (j : Fin s.size) {i : Fin (4 * (n + 1))} {l : Fin 3}
    (h : turnedRow n i l = .leftEnd (s.slot j) ∨ turnedRow n i l = .rightEnd (s.slot j)) :
    i ∈ segmentTriangles n s.first s.size := by
  obtain ⟨x, rfl⟩ := (number n).surjective i
  rw [number_mem_segmentTriangles_iff s.first_add_le]
  simp only [turnedRow, Equiv.symm_apply_apply] at h
  rcases x with ⟨k, (_ | _)⟩ | ⟨g, (_ | _)⟩ | (_ | _)
  case inr.inl.false =>
    rcases gapLeft_cases g with ⟨-, e⟩ | ⟨k, rfl, e⟩ <;>
      fin_cases l <;> simp [turnedCorners, e, slot, Fin.ext_iff] at h <;> (simp [place]; omega)
  case inr.inl.true =>
    rcases gapRight_cases g with ⟨-, e⟩ | ⟨k, rfl, e⟩ <;>
      fin_cases l <;> simp [turnedCorners, e, slot, Fin.ext_iff] at h <;> (simp [place]; omega)
  all_goals
    fin_cases l <;> simp [turnedCorners, slot, Fin.ext_iff] at h <;> simp [place] <;> omega

/-! ### The space -/

/-- The double of the closed segment: two sheets over it, one on the edge. -/
abbrev DoublePoint : Type :=
  {z : page n × ℝ // s.gauge (s.coord z.1) ≤ 1 ∧ |z.2| = 1 - s.gauge (s.coord z.1)}

/-- A sheet over the closed segment. -/
def sheet (e : Bool) : C({x : page n // s.gauge (s.coord x) ≤ 1}, s.DoublePoint) where
  toFun x := ⟨(x.1, (bif e then 1 else -1) * (1 - s.gauge (s.coord x.1))), x.2, by
    cases e <;> simp [abs_of_nonneg (sub_nonneg.2 x.2), abs_sub_comm (s.gauge _)]⟩
  continuous_toFun :=
    (continuous_subtype_val.prodMk (continuous_const.mul (continuous_const.sub
      (s.isSize_gauge.continuous.comp
          (s.continuous_coord.comp continuous_subtype_val))))).subtype_mk
        _

/-- The sheets meet only on the edge. -/
theorem sheet_eq_iff {e e' : Bool} {x x' : {x : page n // s.gauge (s.coord x) ≤ 1}} :
    s.sheet e x = s.sheet e' x' ↔ x = x' ∧ (e = e' ∨ s.gauge (s.coord x.1) = 1) := by
  constructor
  · intro h
    have h₁ : x = x' := Subtype.ext (congrArg (fun z : s.DoublePoint => z.1.1) h)
    subst h₁
    refine ⟨rfl, ?_⟩
    have h₂ := congrArg (fun z : s.DoublePoint => z.1.2) h
    cases e <;> cases e' <;> simp [sheet] at h₂ ⊢ <;> linarith
  · rintro ⟨rfl, rfl | h⟩
    · rfl
    · refine Subtype.ext (Prod.ext rfl ?_)
      simp [sheet, h]

/-- A triangle of the double. -/
def doubleTri (d : s.Cell × Bool) : C(stdSimplex ℝ (Fin 3), s.DoublePoint) :=
  (s.sheet d.2).comp ⟨fun q => ⟨(turnedLayering w).tri 0 (number n (s.index d.1)) q,
    (s.gauge_coord_tri w _ q).1 (s.index_mem d.1)⟩,
    (ContinuousMap.continuous _).subtype_mk _⟩

/-! ### The gluing -/

/-- The half of the gap across a side from the bottom to the top, in the same copy, or at the two
outer sides in the other. -/
def across (j : Fin s.size) : Bool → Bool → s.Cell × Bool
  | true, e => if h : (j : ℕ) + 1 < s.size then ((⟨j + 1, h⟩, .inr false), e)
      else ((j, .inr true), !e)
  | false, e =>
      if 0 < (j : ℕ) then ((⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, .inr true), e)
      else ((j, .inr false), !e)

/-- The glued edges, known by the opposite corners. -/
def glueEdge : s.Cell × Bool → Fin 3 → Option ((s.Cell × Bool) × Fin 3)
  | ((j, .inl false), e), l =>
    ![none, some (((j, .inr true), e), 2), some (((j, .inr false), e), 2)] l
  | ((j, .inl true), e), l =>
    ![some (((j, .inr true), e), 0), some (((j, .inr false), e), 0), none] l
  | ((j, .inr b), e), l =>
    ![some (((j, .inl true), e), bif b then 0 else 1), some (s.across j b e, 1),
      some (((j, .inl false), e), bif b then 1 else 2)] l

/-- The half across a side is of the same gap, and the half across it is the first. -/
theorem across_spec (j : Fin s.size) (b e : Bool) : ∃ j' b' e',
    s.across j b e = ((j', .inr b'), e') ∧ s.gapOf j' b' = s.gapOf j b ∧
      s.across j' b' e' = ((j, .inr b), e) ∧ ((j', b'), e') ≠ ((j, b), e) ∧
      ((b != e) == true) = !((b' != e') == true) := by
  cases b
  · by_cases h : 0 < (j : ℕ)
    · refine ⟨_, true, e, if_pos h, ?_, ?_, by simp, by cases e <;> rfl⟩
      · simp [gapOf, slot, Fin.ext_iff]
        omega
      · rw [across, dif_pos (show (j : ℕ) - 1 + 1 < s.size by omega)]
        simp only [Prod.mk.injEq, and_true, Fin.ext_iff]
        omega
    · exact ⟨j, false, !e, if_neg h, rfl, by rw [across, if_neg h, Bool.not_not],
        by simp, by cases e <;> rfl⟩
  · by_cases h : (j : ℕ) + 1 < s.size
    · refine ⟨_, false, e, dif_pos h, ?_, ?_, by simp, by cases e <;> rfl⟩
      · simp [gapOf, slot, Fin.ext_iff]
        omega
      · rw [across, if_pos (Nat.succ_pos _)]
        simp
    · exact ⟨j, true, !e, dif_neg h, rfl, by rw [across, dif_neg h, Bool.not_not],
        by simp, by cases e <;> rfl⟩

/-- The gluing is mutual and glues no edge to itself. -/
theorem glueEdge_symm {d d' : s.Cell × Bool} {p p' : Fin 3} (h : s.glueEdge d p = some (d', p')) :
    s.glueEdge d' p' = some (d, p) ∧ (d', p') ≠ (d, p) := by
  rcases d with ⟨⟨j, κ | b⟩, e⟩
  · cases κ <;> fin_cases p <;> simp [glueEdge] at h
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      simp [glueEdge]
  · fin_cases p <;> simp [glueEdge] at h <;> obtain ⟨rfl, rfl⟩ := h
    · cases b <;> simp [glueEdge]
    · obtain ⟨j', b', e', he, -, hback, hne, -⟩ := s.across_spec j b e
      rw [he]
      refine ⟨by simp [glueEdge, hback], fun hh => hne ?_⟩
      simpa using hh
    · cases b <;> simp [glueEdge]

/-- Glued edges have the same corners in order, and the sign changes. -/
theorem glueEdge_spec {d d' : s.Cell × Bool} {p p' : Fin 3}
    (h : s.glueEdge d p = some (d', p')) :
    (∀ l, s.cellCorners d.1 (p.succAbove l) = s.cellCorners d'.1 (p'.succAbove l)) ∧
      ((Sum.elim (fun b => !b) id d.1.2 != d.2) == (p == 1)) =
        !((Sum.elim (fun b => !b) id d'.1.2 != d'.2) == (p' == 1)) := by
  rcases d with ⟨⟨j, κ | b⟩, e⟩
  · cases κ <;> fin_cases p <;> simp [glueEdge] at h
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun l => by fin_cases l <;> rfl, by cases e <;> rfl⟩
  · fin_cases p <;> simp [glueEdge] at h <;> obtain ⟨rfl, rfl⟩ := h
    · cases b <;> exact ⟨fun l => by fin_cases l <;> rfl, by cases e <;> rfl⟩
    · obtain ⟨j', b', e', he, -, -, -, hsign⟩ := s.across_spec j b e
      rw [he]
      refine ⟨fun l => by fin_cases l <;> rfl, ?_⟩
      simpa using hsign
    · cases b <;> exact ⟨fun l => by fin_cases l <;> rfl, by cases e <;> rfl⟩

/-- The two halves of a gap agree on the side from the bottom to the top. -/
theorem tri_gap_side (g : Fin (n + 1)) (b b' : Bool) (u : stdSimplex ℝ (Fin 2)) :
    (turnedLayering w).tri 0 (number n (.inr (.inl (g, b))))
        (stdSimplex.map (1 : Fin 3).succAbove u) =
      (turnedLayering w).tri 0 (number n (.inr (.inl (g, b'))))
        (stdSimplex.map (1 : Fin 3).succAbove u) := by
  have hp : ∀ c, number n (.inr (.inl (g, c))) = (gapFlip g).pair !c := fun c => by cases c <;> rfl
  simp only [hp, (turnedLayering_gap w _ _).1]
  refine congrArg (fun y => gapQuad w _ (proj turnOrder evenRatios y)) ?_
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f u)
    (funext fun l => by cases b <;> cases b' <;> fin_cases l <;> rfl)

/-- A half beside another half of the segment has it across the side, an outer one itself. -/
theorem across_of_gapOf_eq {j j' : Fin s.size} {b b' : Bool}
    (h : s.gapOf j' b' = s.gapOf j b) :
    (j', b') = (j, b) ∨ ∀ e, s.across j b e = ((j', .inr b'), e) := by
  cases b <;> cases b' <;> simp [gapOf, slot, Fin.ext_iff] at h
  · exact Or.inl (Prod.ext (Fin.ext h) rfl)
  · refine Or.inr fun e => ?_
    rw [across, if_pos (show 0 < (j : ℕ) by omega)]
    simp [Fin.ext_iff]
    omega
  · refine Or.inr fun e => ?_
    rw [across, dif_pos (show (j : ℕ) + 1 < s.size by omega)]
    simp [Fin.ext_iff]
    omega
  · exact Or.inl (Prod.ext (Fin.ext h) rfl)

/-- A half of a gap with a half outside the segment goes on in the other copy. -/
theorem across_of_outer {j : Fin s.size} {b c : Bool}
    (h : number n (.inr (.inl (s.gapOf j b, c))) ∉ segmentTriangles n s.first s.size) (e : Bool) :
    s.across j b e = ((j, .inr b), !e) := by
  rw [number_mem_segmentTriangles_iff s.first_add_le] at h
  have := j.isLt
  cases b <;> cases c <;> simp [place, gapOf, slot] at h
  all_goals
    rw [across]
    split_ifs
    · omega
    · rfl

/-- A cell at a slit is glued to a half of a gap in the same copy. -/
theorem doubleTri_slot_edge {j : Fin s.size} {κ e : Bool} {d' : s.Cell × Bool} {p p' : Fin 3}
    (h : s.glueEdge ((j, .inl κ), e) p = some (d', p')) (u : stdSimplex ℝ (Fin 2)) :
    s.doubleTri w ((j, .inl κ), e) (stdSimplex.map p.succAbove u) =
      s.doubleTri w d' (stdSimplex.map p'.succAbove u) := by
  have hw := weight_succAbove_congr (i := number n (s.index (j, .inl κ)))
    (i' := number n (s.index d'.1)) (p := p) (p' := p')
    (by simpa only [s.turnedRow_index] using (s.glueEdge_spec h).1) u
  obtain ⟨b', hp', rfl⟩ : ∃ b', (p' = 0 ∨ p' = 2) ∧ d' = ((j, .inr b'), e) := by
    cases κ <;> fin_cases p <;> simp [glueEdge] at h
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      simp
  refine s.sheet_eq_iff.2 ⟨Subtype.ext ?_, Or.inl rfl⟩
  show (turnedLayering w).tri 0 _ _ = (turnedLayering w).tri 0 _ _
  refine (tri_eq_of_turnedWeight_eq w ?_ (by simp [index]) (fun k => ?_) hw.symm).symm
  · intro _ _ _
    rcases hp' with rfl | rfl
    exacts [Or.inl (stdSimplex.map_succAbove_apply_self _ u),
      Or.inr (stdSimplex.map_succAbove_apply_self _ u)]
  · simp only [Model.weight, s.turnedRow_index, cellCorners, Fin.sum_univ_three]
    cases b' <;> simp

/-- Glued edges are one edge of the double. -/
theorem doubleTri_edge {d d' : s.Cell × Bool} {p p' : Fin 3} (h : s.glueEdge d p = some (d', p'))
    (u : stdSimplex ℝ (Fin 2)) : s.doubleTri w d (stdSimplex.map p.succAbove u) =
      s.doubleTri w d' (stdSimplex.map p'.succAbove u) := by
  rcases d with ⟨⟨j, κ | b⟩, e⟩
  · exact s.doubleTri_slot_edge w h u
  by_cases hp : p = 1
  · subst hp
    simp [glueEdge] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨j', b', e', he, hgap, -, -, -⟩ := s.across_spec j b e
    rw [he]
    refine s.sheet_eq_iff.2 ⟨Subtype.ext ?_, ?_⟩
    · show (turnedLayering w).tri 0 _ _ = (turnedLayering w).tri 0 _ _
      simp only [index, hgap]
      exact tri_gap_side w _ _ _ u
    · rcases eq_or_ne e e' with hee | hee
      · exact Or.inl hee
      refine Or.inr (le_antisymm ((s.gauge_coord_tri w _ _).1 (s.index_mem _)) ?_)
      have hout : number n (.inr (.inl (s.gapOf j b, b))) ∉
          segmentTriangles n s.first s.size := by
        rw [number_mem_segmentTriangles_iff s.first_add_le]
        cases b <;> rw [across] at he <;> split_ifs at he with hj <;>
          simp [place, gapOf, slot] at he hee ⊢ <;>
          first
          | omega
          | exact absurd he.2 hee
      show 1 ≤ s.gauge (s.coord ((turnedLayering w).tri 0 (number n (s.index (j, .inr b))) _))
      simp only [index]
      rw [tri_gap_side w _ (!b) b u]
      exact (s.gauge_coord_tri w _ _).2 hout
  · obtain ⟨⟨j', κ', rfl⟩⟩ : Nonempty (Σ' (j' : Fin s.size), Σ' κ' : Bool,
        d' = ((j', .inl κ'), e)) := by
      cases b <;> fin_cases p <;> simp [glueEdge] at h hp
      all_goals
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨j, _, rfl⟩
    exact (s.doubleTri_slot_edge w (s.glueEdge_symm h).1 u).symm

/-! ### The pattern -/

/-- The numbers of the triangles of the double. -/
def doubleIndex : s.Cell × Bool ≃ Fin (Fintype.card (s.Cell × Bool)) :=
  Fintype.equivFin _

/-- The gluing on the numbers. -/
def doubleMate (a : Fin (Fintype.card (s.Cell × Bool)) × Fin 3) :
    Option (Fin (Fintype.card (s.Cell × Bool)) × Fin 3) :=
  (s.glueEdge (s.doubleIndex.symm a.1) a.2).map fun b => (s.doubleIndex b.1, b.2)

/-- Two points of the double joined along glued edges. -/
def Joined (a b : (s.Cell × Bool) × stdSimplex ℝ (Fin 3)) : Prop :=
  EqvGen (EdgeStep s.doubleMate) (s.doubleIndex a.1, a.2) (s.doubleIndex b.1, b.2)

/-- An edge joins. -/
theorem joined_edge {d d' : s.Cell × Bool} {p p' : Fin 3} (h : s.glueEdge d p = some (d', p'))
    (u : stdSimplex ℝ (Fin 2)) :
    s.Joined (d, stdSimplex.map p.succAbove u) (d', stdSimplex.map p'.succAbove u) :=
  .rel _ _ ⟨p, p', u, by simp [doubleMate, h], rfl, rfl⟩

/-- Joined points are one point. -/
theorem doubleTri_eq_of_joined {a b : (s.Cell × Bool) × stdSimplex ℝ (Fin 3)}
    (h : s.Joined a b) : s.doubleTri w a.1 a.2 = s.doubleTri w b.1 b.2 := by
  have key : ∀ {z z' : Fin (Fintype.card (s.Cell × Bool)) × stdSimplex ℝ (Fin 3)},
      EqvGen (EdgeStep s.doubleMate) z z' →
      s.doubleTri w (s.doubleIndex.symm z.1) z.2 =
        s.doubleTri w (s.doubleIndex.symm z'.1) z'.2 := by
    intro z z' hz
    induction hz with
    | rel x y hxy =>
      obtain ⟨p, p', u, hm, hx, hy⟩ := hxy
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hm
      have e₁ : s.doubleIndex b.1 = y.1 := congrArg Prod.fst e
      have e₂ : b.2 = p' := congrArg Prod.snd e
      subst e₂
      rw [hx, hy, ← e₁, Equiv.symm_apply_apply]
      exact s.doubleTri_edge w hb u
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  simpa using key h

/-- An edge point of a triangle at a slit is a point of a half of a gap. -/
theorem joined_half (j : Fin s.size) (b e : Bool) {q : stdSimplex ℝ (Fin 3)}
    (h : bif b then q 0 = 0 ∨ q 1 = 0 else q 1 = 0 ∨ q 2 = 0) :
    ∃ b' q', s.Joined (((j, .inl b), e), q) (((j, .inr b'), e), q') := by
  cases b <;> rcases h with h | h <;> obtain ⟨u, rfl⟩ := stdSimplex.exists_map_succAbove_eq _ q h
  exacts [⟨true, _, s.joined_edge (d' := ((j, .inr true), e)) (p' := 2) rfl u⟩,
    ⟨false, _, s.joined_edge (d' := ((j, .inr false), e)) (p' := 2) rfl u⟩,
    ⟨true, _, s.joined_edge (d' := ((j, .inr true), e)) (p' := 0) rfl u⟩,
    ⟨false, _, s.joined_edge (d' := ((j, .inr false), e)) (p' := 0) rfl u⟩]

/-- **The bottom is one point of the double, and so is the top.** -/
theorem joined_pole {p : Fin 3} (hp : p ≠ 1) {q : stdSimplex ℝ (Fin 3)} (hq : q p = 1)
    (d d' : Fin s.size × Bool × Bool) :
    s.Joined (((d.1, .inr d.2.1), d.2.2), q) (((d'.1, .inr d'.2.1), d'.2.2), q) := by
  have hz : ∀ {q : stdSimplex ℝ (Fin 3)}, q p = 1 → ∀ l, l ≠ p → q l = 0 := fun {q} hq l hl => by
    have hs := Model.sum_simplex q
    have h0 : (0 : ℝ) ≤ q 0 := q.2.1 0
    have h1 : (0 : ℝ) ≤ q 1 := q.2.1 1
    have h2 : (0 : ℝ) ≤ q 2 := q.2.1 2
    have : p = 0 ∨ p = 2 := by fin_cases p <;> simp_all
    rcases this with rfl | rfl <;> fin_cases l <;>
      first | exact absurd rfl hl | (simp only [Fin.reduceFinMk]; linarith)
  have hop : ∀ {c c' : s.Cell × Bool} {l l' : Fin 3}, s.glueEdge c l = some (c', l') →
      (∃ i : Fin 2, l.succAbove i = p ∧ l'.succAbove i = p) → s.Joined (c, q) (c', q) := by
    rintro c c' l l' hg ⟨i, hi, hi'⟩
    obtain ⟨u, hu⟩ := stdSimplex.exists_map_succAbove_eq l q
      (hz hq l (hi ▸ (Fin.succAbove_ne l i).symm))
    have hui : u i = 1 := by
      have := stdSimplex.map_succAbove_apply l u i
      rw [hi, hu] at this
      exact (hq.symm.trans this).symm
    have h' : stdSimplex.map l'.succAbove u = q := by
      have h1 : stdSimplex.map l'.succAbove u p = 1 := by
        rw [← hi']
        exact (stdSimplex.map_succAbove_apply l' u i).trans hui
      refine stdSimplex.ext (funext fun m => ?_)
      by_cases hm : m = p
      · rw [hm, h1, hq]
      · rw [hz h1 m hm, hz hq m hm]
    have h := s.joined_edge hg u
    rwa [hu, h'] at h
  have step : ∀ j b e, s.Joined (((j, .inr b), e), q) (((s.across j b e)), q) := fun j b e =>
    hop (c := ((j, .inr b), e)) (l := 1) (l' := 1) rfl
      (Fin.exists_succAbove_eq hp |>.imp fun i hi => ⟨hi, hi⟩)
  have flip : ∀ j e, s.Joined (((j, .inr false), e), q) (((j, .inr true), e), q) := fun j e => by
    fin_cases p
    · exact (hop (c' := ((j, .inl false), e)) (l := 2) (l' := 2) rfl ⟨0, rfl, rfl⟩).trans _ _ _
        ((hop (c := ((j, .inr true), e)) (c' := ((j, .inl false), e)) (l := 2) (l' := 1) rfl
          ⟨0, rfl, rfl⟩).symm _ _)
    · exact absurd rfl hp
    · exact (hop (c' := ((j, .inl true), e)) (l := 0) (l' := 1) rfl ⟨1, rfl, rfl⟩).trans _ _ _
        ((hop (c := ((j, .inr true), e)) (c' := ((j, .inl true), e)) (l := 0) (l' := 0) rfl
          ⟨1, rfl, rfl⟩).symm _ _)
  let base : Fin s.size := ⟨0, s.size_pos⟩
  have toBase : ∀ (k : ℕ) (hk : k < s.size) (b e : Bool),
      s.Joined (((⟨k, hk⟩, .inr b), e), q) (((base, .inr false), e), q) := by
    intro k
    induction k with
    | zero =>
      intro hk b e
      cases b
      · exact .refl _
      · exact (flip _ e).symm _ _
    | succ k ih =>
      intro hk b e
      have h' : s.Joined (((⟨k + 1, hk⟩, .inr false), e), q) (((base, .inr false), e), q) := by
        have h := step ⟨k, by omega⟩ true e
        rw [across, dif_pos (show k + 1 < s.size from hk)] at h
        exact (h.symm _ _).trans _ _ _ (ih (by omega) true e)
      cases b
      · exact h'
      · exact ((flip _ e).symm _ _).trans _ _ _ h'
  have copy : ∀ e, s.Joined (((base, .inr false), e), q) (((base, .inr false), true), q) := by
    intro e
    cases e
    · have h := step base false false
      rwa [across, if_neg (show ¬0 < (base : ℕ) from lt_irrefl 0)] at h
    · exact .refl _
  exact ((toBase d.1 d.1.2 d.2.1 d.2.2).trans _ _ _ (copy _)).trans _ _ _
    (((toBase d'.1 d'.1.2 d'.2.1 d'.2.2).trans _ _ _ (copy _)).symm _ _)

/-- The weight at the end of a half of a gap. -/
theorem weight_half_end (j : Fin s.size) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    weight (turnedRow n) (number n (s.index (j, .inr b))) q
      (bif b then .rightEnd (s.slot j) else .leftEnd (s.slot j)) = q 1 := by
  simp only [Model.weight, s.turnedRow_index, cellCorners, Fin.sum_univ_three]
  cases b <;> simp

/-- At an end of a slot of the segment or inside its slit the size is below one. -/
theorem gauge_lt_one_of_end (j : Fin s.size) {x : Index n} {q : stdSimplex ℝ (Fin 3)}
    (h : weight (turnedRow n) (number n x) q (.leftEnd (s.slot j)) ≠ 0 ∨
      weight (turnedRow n) (number n x) q (.rightEnd (s.slot j)) ≠ 0) :
    s.gauge (s.coord ((turnedLayering w).tri 0 (number n x) q)) < 1 := by
  rw [← s.mem_segmentOpen_iff w]
  by_contra hx
  obtain ⟨i, hi, q', e⟩ := (notMem_segmentOpen_iff w).1 hx
  obtain ⟨x', rfl⟩ := (number n).surjective i
  rw [← turnedWeight_eq_of_tri_eq w e] at h
  rcases h with h | h <;> obtain ⟨l, hl, -⟩ := Model.exists_corner h
  exacts [hi (s.mem_of_end j (Or.inl hl)), hi (s.mem_of_end j (Or.inr hl))]

/-- **Equal points of halves of gaps are joined.** -/
theorem joined_of_half {j j' : Fin s.size} {b b' e e' : Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : s.doubleTri w ((j, .inr b), e) q = s.doubleTri w ((j', .inr b'), e') q') :
    s.Joined (((j, .inr b), e), q) (((j', .inr b'), e'), q') := by
  obtain ⟨hp, he⟩ := s.sheet_eq_iff.1 h
  have hpt : (turnedLayering w).tri 0 (number n (s.index (j, .inr b))) q =
      (turnedLayering w).tri 0 (number n (s.index (j', .inr b'))) q' := congrArg Subtype.val hp
  have hW := turnedWeight_eq_of_tri_eq w hpt
  have hs := Model.sum_simplex q
  have hs' := Model.sum_simplex q'
  by_cases h1 : q 1 = 0 ∧ q' 1 = 0
  · have hB := congrFun hW .bottom
    have hT := congrFun hW .top
    simp only [Model.weight, s.turnedRow_index, cellCorners, Fin.sum_univ_three] at hB hT
    obtain rfl : q = q' := by
      refine stdSimplex.ext (funext fun l => ?_)
      fin_cases l
      · cases b <;> cases b' <;> simpa using hB
      · exact h1.1.trans h1.2.symm
      · cases b <;> cases b' <;> simpa using hT
    by_cases hpole : q 0 = 1 ∨ q 2 = 1
    · rcases hpole with hpole | hpole
      · exact s.joined_pole (p := 0) (by decide) hpole (j, _, e) (j', _, e')
      · exact s.joined_pole (p := 2) (by decide) hpole (j, _, e) (j', _, e')
    push Not at hpole
    have h0 : 0 < q 0 := lt_of_le_of_ne (q.2.1 0) fun h0 => hpole.2 (by linarith [h1.1])
    have h2 : 0 < q 2 := lt_of_le_of_ne (q.2.1 2) fun h2 => hpole.1 (by linarith [h1.1])
    simp only [index] at hpt
    obtain ⟨c, hc⟩ := eq_gap_of_tri_eq w hpt h0 h2
    obtain ⟨u, hu⟩ := stdSimplex.exists_map_succAbove_eq 1 q h1.1
    have hg : s.gapOf j' b' = s.gapOf j b := congrArg Prod.fst (Sum.inl_injective
      (Sum.inr_injective hc))
    have hstep : ∀ d, s.across j b e = d → s.Joined (((j, .inr b), e), q) (d, q) := fun d hd => by
      have := s.joined_edge (d := ((j, .inr b), e)) (d' := d) (p := 1) (p' := 1) (by
        simp [glueEdge, hd]) u
      rwa [hu] at this
    rcases eq_or_ne e e' with rfl | hee
    · rcases s.across_of_gapOf_eq hg with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact .refl _
      · exact hstep _ (h' e)
    have hgauge := he.resolve_left hee
    obtain ⟨i, hi, q₁, e₁⟩ := (notMem_segmentOpen_iff w).1 fun hmem =>
      ((s.mem_segmentOpen_iff w _).1 hmem).ne hgauge
    obtain ⟨x, rfl⟩ := (number n).surjective i
    obtain ⟨c', rfl⟩ := eq_gap_of_tri_eq w e₁.symm h0 h2
    have hout := s.across_of_outer hi
    rcases s.across_of_gapOf_eq hg with h' | h'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact hstep _ ((hout e).trans (by cases e <;> cases e' <;> simp_all))
    · exact absurd ((h' e).symm.trans (hout e)) (by simp)
  · rcases not_and_or.1 h1 with hne | hne
    · have hend := congrFun hW (bif b then .rightEnd (s.slot j) else .leftEnd (s.slot j))
      rw [s.weight_half_end] at hend
      obtain ⟨l, hl, -⟩ := Model.exists_corner (hend ▸ hne)
      obtain ⟨rfl, rfl⟩ : j = j' ∧ b = b' := by
        rw [s.turnedRow_index] at hl
        cases b <;> cases b' <;> fin_cases l <;> simp [cellCorners, slot, Fin.ext_iff] at hl <;>
          exact ⟨Fin.ext hl.symm, rfl⟩
      obtain rfl := turnedLayering_tri_injective w _ _ _ hpt
      obtain rfl : e = e' := he.resolve_right (s.gauge_lt_one_of_end w j (by
        cases b
        · exact Or.inl ((s.weight_half_end j false q).trans_ne hne)
        · exact Or.inr ((s.weight_half_end j true q).trans_ne hne))).ne
      exact .refl _
    · have hend := congrFun hW (bif b' then .rightEnd (s.slot j') else .leftEnd (s.slot j'))
      rw [s.weight_half_end j'] at hend
      obtain ⟨l, hl, -⟩ := Model.exists_corner (hend.symm ▸ hne)
      obtain ⟨rfl, rfl⟩ : j = j' ∧ b = b' := by
        rw [s.turnedRow_index] at hl
        cases b <;> cases b' <;> fin_cases l <;> simp [cellCorners, slot, Fin.ext_iff] at hl <;>
          exact ⟨Fin.ext hl, rfl⟩
      obtain rfl := turnedLayering_tri_injective w _ _ _ hpt
      obtain rfl : e = e' := he.resolve_right (s.gauge_lt_one_of_end w j (by
        cases b
        · exact Or.inl ((s.weight_half_end j false q).trans_ne hne)
        · exact Or.inr ((s.weight_half_end j true q).trans_ne hne))).ne
      exact .refl _

end Segment

end FieldTheoryResults.PinchCollar

end

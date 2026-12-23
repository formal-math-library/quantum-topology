/-
The chord systems read from a pattern whose rim follows the boundary data.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Part
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Split
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Basic

/-!
# Reading a sheet from a pattern

The paths that a pattern leaves in the pages join the points on the binding and at the caps, and in
the boundary short paths join the caps of neighbouring levels and the two ends of each arc.  These
paths give, at every level, a pairing of the points of a rim, so a sheet as soon as no two of them
interleave.

## Main definitions

* `LowDimensionalTopology.SheetPieces`: the pieces of the pages and the boundary with their ends.
* `LowDimensionalTopology.SheetPieces.mate`: the pairing, `sheet`: the sheet.

## Main results

* `LowDimensionalTopology.SheetPieces.pos_mate`: the pairing follows the paths.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern
open LowDimensionalTopology.Matching

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {n : ℕ}

/-- The pieces of the pages and of the boundary in which the paths of a pattern end at the points
of a rim. -/
structure SheetPieces (P : K.Pattern) (R : Rim n) extends SlabSplit P n where
  /-- The interior points. -/
  pts : Finset (Fin n × ℤ)
  /-- The point of the pattern at a point of the rim or of the binding. -/
  pos : Point n → Finset V × ℤ
  pos_injOn : Set.InjOn pos {p | ∃ k, p ∈ R.levelPts pts k}
  page_card : ∀ k, ∀ x ∈ P.pts, ((page k).filter (x.1 ⊆ ·)).card ≤ 2
  page_subset : ∀ k, page k ⊆ K.triangles
  page_end : ∀ k x, (x ∈ P.pts ∧ ((page k).filter (x.1 ⊆ ·)).card = 1) ↔
    ∃ p ∈ R.levelPts pts k, (¬ R.IsStart p ∧ ¬ R.IsEnd p) ∧ pos p = x
  page_not_boundary : ∀ k, ∀ F ∈ page k, ¬ K.IsBoundaryTriangle F
  page_disjoint : ∀ k k', k ≠ k' → ∀ F ∈ page k, F ∉ page k'
  /-- The piece of the boundary along the arc at a level. -/
  arc : ZMod n → PatternPart P
  arc_start : ∀ s, ∀ F ∈ (arc (R.lo s : ZMod n)).tris,
    K.IsBoundaryTriangle F ∧ ∀ t ∈ K.tetsAt F, slab t = R.lo s
  arc_stop : ∀ s, ∀ F ∈ (arc (R.hi s : ZMod n)).tris,
    K.IsBoundaryTriangle F ∧ ∀ t ∈ K.tetsAt F, slab t = (R.hi s : ZMod n) - 1
  arc_start_end : ∀ s x, (arc (R.lo s : ZMod n)).IsEnd x ↔
    x = pos (R.startPt s) ∨ x = pos (R.startPt (R.loMate s))
  arc_stop_end : ∀ s x, (arc (R.hi s : ZMod n)).IsEnd x ↔
    x = pos (R.endPt s) ∨ x = pos (R.endPt (R.hiMate s))
  arc_disjoint : ∀ k k', k ≠ k' → ∀ F ∈ (arc k).tris, F ∉ (arc k').tris
  /-- The piece of the boundary at a vertex after a lifted level. -/
  side : Fin n → ℤ → PatternPart P
  side_slab : ∀ s l, R.lo s ≤ l → l < R.hi s → ∀ F ∈ (side s l).tris,
    K.IsBoundaryTriangle F ∧ ∀ t ∈ K.tetsAt F, slab t = l
  side_end : ∀ s l, R.lo s ≤ l → l < R.hi s → ∀ x,
    (side s l).IsEnd x ↔ x = pos (.inr (s, l)) ∨ x = pos (.inr (s, l + 1))
  side_arc_disjoint : ∀ s l, R.lo s ≤ l → l < R.hi s → ∀ k, ∀ F ∈ (side s l).tris, F ∉ (arc k).tris

namespace SheetPieces

variable {P : K.Pattern} {R : Rim n} (D : SheetPieces P R)

/-- The page as a piece. -/
def pagePart (k : ZMod n) : PatternPart P := ⟨D.page k, D.page_subset k, D.page_card k⟩

/-- The piece in which the chord at a point of a level runs. -/
def piece (k : ZMod n) (p : Point n) : PatternPart P :=
  if R.IsStart p ∨ R.IsEnd p then D.arc k else D.pagePart k

variable {k : ZMod n} {p q : Point n}

/-- The piece along the arc for its ends. -/
theorem piece_of_rim (h : R.IsStart p ∨ R.IsEnd p) : D.piece k p = D.arc k := if_pos h

/-- The page for the other points. -/
theorem piece_of_inner (h : ¬ R.IsStart p ∧ ¬ R.IsEnd p) : D.piece k p = D.pagePart k :=
  if_neg (not_or.2 h)

/-- A start on a level determines the level. -/
theorem eq_of_startPt_mem {s : Fin n} (h : R.startPt s ∈ R.levelPts D.pts k) :
    k = (R.lo s : ZMod n) := ((R.inr_mem_levelPts D.pts k).1 h).2.symm

/-- A stop on a level determines the level. -/
theorem eq_of_endPt_mem {s : Fin n} (h : R.endPt s ∈ R.levelPts D.pts k) :
    k = (R.hi s : ZMod n) := ((R.inr_mem_levelPts D.pts k).1 h).2.symm

/-- A start is on its level. -/
theorem startPt_mem (s : Fin n) : R.startPt s ∈ R.levelPts D.pts (R.lo s : ZMod n) :=
  (R.inr_mem_levelPts D.pts _).2 ⟨⟨le_rfl, (R.lo_lt_hi s).le⟩, rfl⟩

/-- A stop is on its level. -/
theorem endPt_mem (s : Fin n) : R.endPt s ∈ R.levelPts D.pts (R.hi s : ZMod n) :=
  (R.inr_mem_levelPts D.pts _).2 ⟨⟨(R.lo_lt_hi s).le, le_rfl⟩, rfl⟩

/-- A point of a level ends a path in its piece. -/
theorem isEnd_pos (hp : p ∈ R.levelPts D.pts k) : (D.piece k p).IsEnd (D.pos p) := by
  by_cases h : R.IsStart p ∨ R.IsEnd p
  · rw [D.piece_of_rim h]
    rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [D.eq_of_startPt_mem hp]
      exact (D.arc_start_end s _).2 (.inl rfl)
    · rw [D.eq_of_endPt_mem hp]
      exact (D.arc_stop_end s _).2 (.inl rfl)
  · rw [not_or] at h
    rw [D.piece_of_inner h]
    exact (D.page_end k _).2 ⟨p, hp, h, rfl⟩

/-- An end in the piece of a point is the place of a point with the same piece. -/
theorem exists_of_isEnd (hp : p ∈ R.levelPts D.pts k) {x : Finset V × ℤ}
    (hx : (D.piece k p).IsEnd x) :
    ∃ q ∈ R.levelPts D.pts k, D.pos q = x ∧ (R.IsStart q ↔ R.IsStart p) ∧
      (R.IsEnd q ↔ R.IsEnd p) := by
  by_cases h : R.IsStart p ∨ R.IsEnd p
  · rw [D.piece_of_rim h] at hx
    rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hs : ∀ t, R.IsStart (R.startPt t) ∧ ¬ R.IsEnd (R.startPt t) := fun t =>
        ⟨⟨t, rfl⟩, R.not_isEnd_of_isStart ⟨t, rfl⟩⟩
      obtain rfl := D.eq_of_startPt_mem hp
      rcases (D.arc_start_end s x).1 hx with rfl | rfl
      · exact ⟨_, hp, rfl, Iff.rfl, Iff.rfl⟩
      · exact ⟨_, R.lo_loMate s ▸ D.startPt_mem (R.loMate s), rfl, iff_of_true (hs _).1 (hs _).1,
          iff_of_false (hs _).2 (hs _).2⟩
    · have hs : ∀ t, R.IsEnd (R.endPt t) ∧ ¬ R.IsStart (R.endPt t) := fun t =>
        ⟨⟨t, rfl⟩, fun h => R.not_isEnd_of_isStart h ⟨t, rfl⟩⟩
      obtain rfl := D.eq_of_endPt_mem hp
      rcases (D.arc_stop_end s x).1 hx with rfl | rfl
      · exact ⟨_, hp, rfl, Iff.rfl, Iff.rfl⟩
      · exact ⟨_, R.hi_hiMate s ▸ D.endPt_mem (R.hiMate s), rfl, iff_of_false (hs _).2 (hs _).2,
          iff_of_true (hs _).1 (hs _).1⟩
  · rw [not_or] at h
    rw [D.piece_of_inner h] at hx
    obtain ⟨q, hq, hq', rfl⟩ := (D.page_end k x).1 hx
    exact ⟨q, hq, rfl, iff_of_false hq'.1 h.1, iff_of_false hq'.2 h.2⟩

open Classical in
/-- The pairing: the point at the other end of the path. -/
noncomputable def mate (k : ZMod n) (p : Point n) : Point n :=
  if h : ∃ q ∈ R.levelPts D.pts k, D.pos q = (D.piece k p).endMate (D.pos p) then h.choose else p

/-- **The pairing follows the paths** and keeps starts and stops. -/
theorem pos_mate (hp : p ∈ R.levelPts D.pts k) :
    D.mate k p ∈ R.levelPts D.pts k ∧ D.pos (D.mate k p) = (D.piece k p).endMate (D.pos p) ∧
      D.piece k (D.mate k p) = D.piece k p ∧ (R.IsStart (D.mate k p) ↔ R.IsStart p) ∧
      (R.IsEnd (D.mate k p) ↔ R.IsEnd p) := by
  obtain ⟨q, hq, hqx, hs, he⟩ := D.exists_of_isEnd hp (D.isEnd_pos hp).endMate
  have h : ∃ q ∈ R.levelPts D.pts k, D.pos q = (D.piece k p).endMate (D.pos p) := ⟨q, hq, hqx⟩
  have e : D.mate k p = q := by
    rw [mate, dif_pos h]
    exact D.pos_injOn ⟨k, h.choose_spec.1⟩ ⟨k, hq⟩ (h.choose_spec.2.trans hqx.symm)
  rw [e]
  exact ⟨hq, hqx, by simp only [piece, hs, he], hs, he⟩

/-- The pairing is an involution. -/
theorem mate_mate (hp : p ∈ R.levelPts D.pts k) : D.mate k (D.mate k p) = p := by
  obtain ⟨hm, hx, hpiece, -⟩ := D.pos_mate hp
  obtain ⟨hm', hx', -⟩ := D.pos_mate hm
  refine D.pos_injOn ⟨k, hm'⟩ ⟨k, hp⟩ ?_
  rw [hx', hpiece, hx, (D.isEnd_pos hp).endMate_endMate]

/-- A chord has two ends. -/
theorem mate_ne (hp : p ∈ R.levelPts D.pts k) : D.mate k p ≠ p := fun e =>
  (D.isEnd_pos hp).endMate_ne (by rw [← (D.pos_mate hp).2.1, e])

/-- The arcs at starts are chords. -/
theorem mate_startPt (s : Fin n) :
    D.mate (R.lo s : ZMod n) (R.startPt s) = R.startPt (R.loMate s) := by
  have hp := D.startPt_mem s
  obtain ⟨hm, hx, -⟩ := D.pos_mate hp
  have hend := (D.isEnd_pos hp).endMate
  rw [D.piece_of_rim (.inl ⟨s, rfl⟩)] at hend hx
  rw [← hx] at hend
  rcases (D.arc_start_end s _).1 hend with e | e
  · exact absurd (D.pos_injOn ⟨_, hm⟩ ⟨_, hp⟩ e) (D.mate_ne hp)
  · exact D.pos_injOn ⟨_, hm⟩ ⟨_, R.lo_loMate s ▸ D.startPt_mem (R.loMate s)⟩ e

/-- The arcs at stops are chords. -/
theorem mate_endPt (s : Fin n) :
    D.mate (R.hi s : ZMod n) (R.endPt s) = R.endPt (R.hiMate s) := by
  have hp := D.endPt_mem s
  obtain ⟨hm, hx, -⟩ := D.pos_mate hp
  have hend := (D.isEnd_pos hp).endMate
  rw [D.piece_of_rim (.inr ⟨s, rfl⟩)] at hend hx
  rw [← hx] at hend
  rcases (D.arc_stop_end s _).1 hend with e | e
  · exact absurd (D.pos_injOn ⟨_, hm⟩ ⟨_, hp⟩ e) (D.mate_ne hp)
  · exact D.pos_injOn ⟨_, hm⟩ ⟨_, R.hi_hiMate s ▸ D.endPt_mem (R.hiMate s)⟩ e

/-- The chords of the pieces do not interleave. -/
def IsNoncrossing : Prop :=
  ∀ k, ∀ p ∈ R.levelPts D.pts k, ∀ q ∈ R.levelPts D.pts k, R.key p < R.key q →
    R.key q < R.key (D.mate k p) →
      R.key p < R.key (D.mate k q) ∧ R.key (D.mate k q) < R.key (D.mate k p)

/-- The sheet read from the pieces. -/
noncomputable abbrev sheet (h : D.IsNoncrossing) : Sheet R where
  pts := D.pts
  mate := D.mate
  mate_mem _ _ hp := (D.pos_mate hp).1
  mate_mate _ _ hp := D.mate_mate hp
  mate_ne _ _ hp := D.mate_ne hp
  noncrossing := h
  mate_start := D.mate_startPt
  mate_end := D.mate_endPt

/-- An interior point lies on some level. -/
theorem card_pts_le : D.pts.card ≤ P.pts.card := by
  refine Finset.card_le_card_of_injOn (fun x => D.pos (.inl x)) (fun x hx => ?_)
    fun x hx y hy e => ?_
  · exact ((D.page_end 0 _).2 ⟨.inl x, (R.inl_mem_levelPts D.pts 0).2 (Finset.mem_coe.1 hx),
      ⟨R.not_isStart_inl x, R.not_isEnd_inl x⟩, rfl⟩).1
  · exact Sum.inl_injective (D.pos_injOn ⟨0, (R.inl_mem_levelPts D.pts 0).2 hx⟩
      ⟨0, (R.inl_mem_levelPts D.pts 0).2 hy⟩ e)

end SheetPieces

end LowDimensionalTopology

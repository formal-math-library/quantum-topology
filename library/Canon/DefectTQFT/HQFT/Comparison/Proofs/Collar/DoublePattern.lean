/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Double

/-!
# The pattern of the double of a segment

Equal points of the double are joined along glued edges: inside a triangle there is one triangle,
inside a slit one in each copy, and every other point is a point of a half of a gap.  So the double
is a pattern with the bottom and the top as its two vertices that move.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.doublePattern`: the pattern.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.joined_of_eq`: equal points are joined.
* `FieldTheoryResults.PinchCollar.Segment.doublePattern_tri`, `doublePattern_positive`: its triangles.
-/

open Set Function
open Relation (EqvGen)
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex weight)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.Orbifold (edgeTransfer edgeTransfer_succAbove)

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Segment

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n)

/-- An open point of the double is in one triangle only. -/
theorem eq_of_doubleTri_eq_of_pos {d d' : s.Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) (h : s.doubleTri w d q = s.doubleTri w d' q') : (d, q) = (d', q') := by
  obtain ⟨hp, he⟩ := s.sheet_eq_iff.1 h
  have hpt : (turnedLayering w).tri 0 (number n (s.index d.1)) q =
      (turnedLayering w).tri 0 (number n (s.index d'.1)) q' := congrArg Subtype.val hp
  obtain ⟨hi, rfl⟩ := (turnedLayering w).tri_eq 0 (Nat.zero_le _) _ _ q q' hq hpt
  have hc := s.index_injective ((number n).injective hi)
  have hlt := (s.mem_segmentOpen_iff w _).1
    ((tri_mem_segmentOpen_iff w (p := s.first) (r := s.size) hq).2 (s.index_mem d.1))
  exact Prod.ext (Prod.ext hc (he.resolve_right hlt.ne)) rfl

/-- A point is inside a triangle, inside a slit, or joined to a point of a half of a gap. -/
theorem joined_cases (d : s.Cell × Bool) (q : stdSimplex ℝ (Fin 3)) :
    (∀ l, 0 < q l) ∨
      (∃ j b, d.1 = (j, .inl b) ∧
        bif b then q 2 = 0 ∧ 0 < q 0 ∧ 0 < q 1 else q 0 = 0 ∧ 0 < q 1 ∧ 0 < q 2) ∨
      ∃ j b e q', s.Joined (d, q) (((j, .inr b), e), q') := by
  rcases d with ⟨⟨j, b | b⟩, e⟩
  swap
  · exact Or.inr (Or.inr ⟨j, b, e, q, .refl _⟩)
  have pos : ∀ l, q l ≠ 0 → 0 < q l := fun l h => lt_of_le_of_ne (q.2.1 l) (Ne.symm h)
  by_cases h : bif b then q 0 = 0 ∨ q 1 = 0 else q 1 = 0 ∨ q 2 = 0
  · obtain ⟨b', q', hj⟩ := s.joined_half j b e h
    exact Or.inr (Or.inr ⟨j, b', e, q', hj⟩)
  cases b <;> simp only [cond_true, cond_false, not_or] at h
  · by_cases h0 : q 0 = 0
    · exact Or.inr (Or.inl ⟨j, false, rfl, h0, pos 1 h.1, pos 2 h.2⟩)
    · exact Or.inl fun l => by fin_cases l <;> apply pos <;> tauto
  · by_cases h2 : q 2 = 0
    · exact Or.inr (Or.inl ⟨j, true, rfl, h2, pos 0 h.1, pos 1 h.2⟩)
    · exact Or.inl fun l => by fin_cases l <;> apply pos <;> tauto

/-- **A point inside a slit is in one triangle of the double only.** -/
theorem eq_of_doubleTri_eq_of_slit {j : Fin s.size} {b e : Bool} {q q' : stdSimplex ℝ (Fin 3)}
    {d' : s.Cell × Bool}
    (hq : bif b then q 2 = 0 ∧ 0 < q 0 ∧ 0 < q 1 else q 0 = 0 ∧ 0 < q 1 ∧ 0 < q 2)
    (h : s.doubleTri w ((j, .inl b), e) q = s.doubleTri w d' q') :
    (((j, .inl b), e), q) = (d', q') := by
  obtain ⟨hp, he⟩ := s.sheet_eq_iff.1 h
  have hpt : (turnedLayering w).tri 0 (number n (s.index (j, .inl b))) q =
      (turnedLayering w).tri 0 (number n (s.index d'.1)) q' := congrArg Subtype.val hp
  have hW := turnedWeight_eq_of_tri_eq w hpt
  have hL : weight (turnedRow n) (number n (s.index (j, .inl b))) q (.leftEnd (s.slot j)) ≠ 0 := by
    simp only [Model.weight, s.turnedRow_index, Fin.sum_univ_three]
    cases b <;> simp only [cond_true, cond_false] at hq <;> simp [cellCorners] <;> linarith
  have hR : weight (turnedRow n) (number n (s.index (j, .inl b))) q (.rightEnd (s.slot j)) ≠ 0 := by
    simp only [Model.weight, s.turnedRow_index, Fin.sum_univ_three]
    cases b <;> simp only [cond_true, cond_false] at hq <;> simp [cellCorners] <;> linarith
  have hlt := (s.gauge_lt_one_of_end w j (x := s.index (j, .inl b)) (q := q) (Or.inl hL)).ne
  rw [hW] at hL hR
  obtain ⟨l, hl, -⟩ := Model.exists_corner hL
  obtain ⟨m, hm, -⟩ := Model.exists_corner hR
  rcases d' with ⟨⟨j', b' | b'⟩, e'⟩
  · rw [s.turnedRow_index] at hl
    obtain rfl : j = j' := by
      cases b' <;> fin_cases l <;> simp [cellCorners, slot, Fin.ext_iff] at hl <;>
        exact Fin.ext hl.symm
    obtain rfl : b = b' := by
      by_contra hb
      cases b <;> cases b'
      · exact hb rfl
      · exact tri_slot_ne w (s.slot j) hq.1 hq.2.1 hq.2.2 hpt
      · have hs := Model.sum_simplex q'
        have h₁ := congrFun hW (.leftEnd (s.slot j))
        have h₂ := congrFun hW (.rightEnd (s.slot j))
        have h₀ := congrFun hW .bottom
        simp [Model.weight, s.turnedRow_index, cellCorners, Fin.sum_univ_three] at h₀ h₁ h₂
        simp only [cond_true] at hq
        exact tri_slot_ne w (s.slot j) (q := q') (by linarith) (by linarith) (by linarith) hpt.symm
      · exact hb rfl
    obtain rfl := turnedLayering_tri_injective w _ _ _ hpt
    obtain rfl : e = e' := he.resolve_right hlt
    rfl
  · rw [s.turnedRow_index] at hl hm
    exfalso
    cases b' <;> fin_cases l <;> fin_cases m <;>
      simp [cellCorners, slot, Fin.ext_iff] at hl hm

/-- **Equal points of the double are joined.** -/
theorem joined_of_eq {d d' : s.Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : s.doubleTri w d q = s.doubleTri w d' q') : s.Joined (d, q) (d', q') := by
  have only : ∀ {d d' : s.Cell × Bool} {q q' : stdSimplex ℝ (Fin 3)},
      s.doubleTri w d q = s.doubleTri w d' q' →
        (d, q) = (d', q') ∨ ∃ j b e r, s.Joined (d, q) (((j, .inr b), e), r) := by
    intro d d' q q' h
    rcases s.joined_cases d q with hq | ⟨j, b, hd, hq⟩ | hh
    · exact Or.inl (s.eq_of_doubleTri_eq_of_pos w hq h)
    · obtain ⟨c, e⟩ := d
      obtain rfl : c = (j, .inl b) := hd
      exact Or.inl (s.eq_of_doubleTri_eq_of_slit w hq h)
    · exact Or.inr hh
  rcases only h with e | ⟨j, b, e, r, hr⟩
  · rw [e]
    exact .refl _
  rcases only h.symm with e' | ⟨j', b', e', r', hr'⟩
  · rw [e']
    exact .refl _
  refine hr.trans _ _ _ ((s.joined_of_half w ?_).trans _ _ _ (hr'.symm _ _))
  exact (s.doubleTri_eq_of_joined w hr).symm.trans (h.trans (s.doubleTri_eq_of_joined w hr'))

/-- The corner of a cell at the bottom, `false`, or the top. -/
def cellCorner : Bool → s.Cell → Option (Fin 3)
  | false, (_, .inl false) => some 0
  | false, (_, .inl true) => none
  | true, (_, .inl false) => none
  | true, (_, .inl true) => some 2
  | false, (_, .inr _) => some 0
  | true, (_, .inr _) => some 2

/-- The corner is the one at this vertex. -/
theorem cellCorner_eq_some_iff (v : Bool) (c : s.Cell) (l : Fin 3) :
    s.cellCorner v c = some l ↔ s.cellCorners c l = bif v then .top else .bottom := by
  rcases c with ⟨j, (_ | _) | (_ | _)⟩ <;> cases v <;> fin_cases l <;>
    simp [cellCorner, cellCorners]

/-- The sign of a triangle of the double. -/
def cellPositive (d : s.Cell × Bool) : Bool :=
  Sum.elim (fun b => !b) id d.1.2 != d.2

/-- **The double as a pattern.** -/
def doublePattern : Pattern s.DoublePoint where
  card := Fintype.card (s.Cell × Bool)
  tri i := s.doubleTri w (s.doubleIndex.symm i)
  positive i := s.cellPositive (s.doubleIndex.symm i)
  mate := s.doubleMate
  mate_symm a b h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [doubleMate, (s.glueEdge_symm hc).1]
  mate_ne a h := by
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 h
    refine (s.glueEdge_symm hc).2 ?_
    rw [← e]
    simp
  tri_edge a b h u := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa using s.doubleTri_edge w hc u
  direction a b h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [cellPositive] using (s.glueEdge_spec hc).2
  glued z z' h := by
    have := s.joined_of_eq w h
    simpa [Joined] using this
  surjective z := by
    obtain ⟨⟨x, t⟩, hx, ht⟩ := z
    obtain ⟨i, hi, q, hq⟩ := (s.gauge_le_one_iff_exists w x).1 hx
    obtain ⟨c, rfl⟩ := s.exists_index_eq hi
    refine ⟨s.doubleIndex (c, decide (0 ≤ t)), q, ?_⟩
    rw [Equiv.symm_apply_apply]
    refine Subtype.ext (Prod.ext hq ?_)
    show (bif decide (0 ≤ t) then (1 : ℝ) else -1) *
      (1 - s.gauge (s.coord ((turnedLayering w).tri 0 (number n (s.index c)) q))) = t
    change |t| = 1 - s.gauge (s.coord x) at ht
    rw [show (turnedLayering w).tri 0 (number n (s.index c)) q = x from hq, ← ht]
    rcases le_or_gt 0 t with h | h
    · simp [h, abs_of_nonneg h]
    · simp [not_le.2 h, abs_of_neg h]
  corner v i := s.cellCorner v (s.doubleIndex.symm i).1
  corner_ne i k h h' := by
    rw [cellCorner_eq_some_iff] at h h'
    rw [h] at h'
    simp at h'
  exists_corner i := by
    rcases (s.doubleIndex.symm i).1 with ⟨j, (_ | _) | b⟩
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩, ⟨false, rfl⟩]
  isSome_mate_iff i p := by
    simp only [doubleMate, Option.isSome_map]
    rcases s.doubleIndex.symm i with ⟨⟨j, (_ | _) | b⟩, e⟩ <;> fin_cases p <;>
      simp [glueEdge, cellCorner]
  corner_mate i p b h v k hk hkp := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkp
    rw [cellCorner_eq_some_iff] at hk
    rw [edgeTransfer_succAbove, cellCorner_eq_some_iff, Equiv.symm_apply_apply,
      ← (s.glueEdge_spec hc).1 l]
    exact hk

/-- A triangle of the pattern. -/
theorem doublePattern_tri (d : s.Cell × Bool) :
    (s.doublePattern w).tri (s.doubleIndex d) = s.doubleTri w d := by
  simp [doublePattern]

/-- The sign of a triangle of the pattern. -/
theorem doublePattern_positive (d : s.Cell × Bool) :
    (s.doublePattern w).positive (s.doubleIndex d) = s.cellPositive d := by
  simp [doublePattern]

/-- The weight that moves, at a triangle of the double. -/
theorem moved_doubleTri (d : s.Cell × Bool) (q : stdSimplex ℝ (Fin 3)) :
    (s.doublePattern w).moved (s.doubleTri w d q) =
      (s.cellCorner false d.1).elim 0 (fun l => q l) +
        (s.cellCorner true d.1).elim 0 fun l => q l := by
  rw [← s.doublePattern_tri w d]
  refine ((s.doublePattern w).moved_tri (s.doubleIndex d) q).trans ?_
  simp [doublePattern, Pattern.cornerValue]

end Segment

end FieldTheoryResults.PinchCollar

end

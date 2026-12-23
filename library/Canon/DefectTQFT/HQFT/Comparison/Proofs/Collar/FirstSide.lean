/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Realisation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.ShapeIsotopy
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Faces

/-!
# The outer side before a segment

The half of the gap before a segment has a side from the bottom to the top through the break of
the gap.  Moved, this side is the left half of the edge of the rectangle of the coupon: it crosses
the line of the slots left of the first slot only.  The bottom is on the edge of the segment, so no
depth is left over it, and it moves below the line of the slots.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.movedPoint_firstSide`: where the side is moved to.
* `FieldTheoryResults.PinchCollar.Segment.movedPoint_firstPole`: where its ends are moved to.
* `FieldTheoryResults.PinchCollar.Segment.movedPoint_bottom`: the moves of the bottom.
-/

open Set DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (straighten mid)
open FieldTheoryResults.CutExterior (wholeSegment turned_gap_vertex)

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Shape

variable {r : ℕ} (S : Shape r)

/-- Over the left break the cones cross the line of the slots left of their middle. -/
theorem re_cone_left_lt (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (S.cone b t (-((r : ℝ) / 2))).im = 0) : (S.cone b t (-((r : ℝ) / 2))).re < 0 := by
  obtain ⟨e₁, e₂⟩ := S.re_cone b t (-((r : ℝ) / 2))
  rw [S.chain_ends.1] at e₁ e₂
  rw [e₂] at h
  rw [e₁]
  have hH := S.le_height
  have hl := S.left_re
  have hr := S.one_le_size
  obtain ⟨i₁, i₂⟩ := abs_le.1 S.left_im
  obtain ⟨m₁, m₂⟩ := abs_le.1 (le_refl |S.mid|)
  have := abs_nonneg S.mid
  have := abs_nonneg S.left.re
  have := abs_nonneg S.right.re
  have ht₁ : 0 < 1 - t := sub_pos.2 (ht.2.lt_of_ne fun e => by
    cases b <;> simp [e] at h <;> linarith)
  have hmid : 12 * (t * |S.mid|) ≤ (1 - t) / 2 := by
    have h' : t * S.height ≤ (1 - t) / 2 := by
      cases b <;> simp only [cond_true, cond_false] at h <;>
        nlinarith [mul_le_mul_of_nonneg_left i₁ ht₁.le, mul_le_mul_of_nonneg_left i₂ ht₁.le]
    nlinarith [mul_le_mul_of_nonneg_left
      (show 12 * |S.mid| ≤ S.height by linarith) ht.1]
  nlinarith [mul_le_mul_of_nonneg_left m₂ ht.1,
    mul_le_mul_of_nonneg_left (show S.left.re ≤ -(1 / 2) by linarith) ht₁.le]

end Shape

namespace Segment

variable {n : ℕ} (s : Segment n) (w : List (Fin (n - 1) × Bool))

/-- A point of the side from the bottom to the top in the half of the gap before the segment. -/
def firstSide (q : stdSimplex ℝ (Fin 3)) : page n :=
  (turnedLayering w).tri 0 (number n (s.index (⟨0, s.size_pos⟩, .inr false))) q

/-- **It is over the left break.** -/
theorem firstSide_spec {q : stdSimplex ℝ (Fin 3)} (hq : q 1 = 0) :
    ∃ p : Sheet s.size, (p.2.2 : ℝ) = -((s.size : ℝ) / 2) ∧ p.1 = decide (q 0 ≤ q 2) ∧
      (p.2.1 : ℝ) = q 0 + q 2 - 2 * min (q 0) (q 2) ∧
      s.shape.openedSpot p - mid s.size = s.shape.spot p ∧
      s.coord (s.firstSide w q) = s.shape.spot p ∧ s.gauge (s.coord (s.firstSide w q)) = 1 ∧
      ∀ y : {z : page n // s.gauge (s.coord z) ≤ 1}, (y : page n) = s.firstSide w q →
        (s.movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ) = s.first + s.shape.moved p := by
  set x : Index s.size := .inr (.inl (0, true)) with hx
  have hloc : s.localIndex x = s.index (⟨0, s.size_pos⟩, .inr false) := by
    simp [hx, localIndex, index, gapOf, slot]
  have hmem : number s.size x ∈ segmentTriangles s.size 0 s.size :=
    gap_mem_segmentTriangles.2
      ⟨⟨0, s.size_pos⟩, ⟨le_rfl, by rw [zero_add]; exact s.size_pos⟩, by simp⟩
  have hs := s.one_le_size
  set p := sheetPoint s.size x q with hp
  have hq₀ : 0 ≤ q 0 := q.2.1 0
  have hq₂ : 0 ≤ q 2 := q.2.1 2
  have hsum : q 0 + q 2 = 1 := by
    have := Model.sum_simplex q
    linarith
  have hp₂ : (p.2.2 : ℝ) = -((s.size : ℝ) / 2) := by
    simp only [hp, hx, sheetPoint, hq, zero_div, zero_mul, mul_zero, add_zero, Fin.val_zero,
      Nat.cast_zero, zero_sub]
    exact congrArg Subtype.val (projIcc_of_mem _ ⟨le_rfl, by linarith⟩)
  have hp₁ : (p.2.1 : ℝ) = q 0 + q 2 - 2 * min (q 0) (q 2) := by
    refine congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨?_, ?_⟩)
    · linarith [min_le_left (q 0) (q 2), min_le_right (q 0) (q 2)]
    · linarith [le_min hq₀ hq₂]
  have hg : s.shape.gauge (s.shape.openedSpot p - mid s.size) = 1 :=
    (s.shape.gauge_openedSpot p).2.2 (Or.inr (Or.inl hp₂))
  have hc : s.coord (s.firstSide w q) = s.shape.openedSpot p - mid s.size := by
    rw [firstSide, ← hloc]
    exact s.coord_tri w x hmem q
  have hspot : s.shape.openedSpot p - mid s.size = s.shape.spot p := by
    rw [Shape.openedSpot, Model.push_of_far _ fun k => ?_, add_sub_cancel_left]
    exact not_lt.1 fun h => (s.shape.near_slot h.le).2.ne
      ((s.shape.gauge_cone p.1 p.2.1.2 p.2.2.2).2.2 (Or.inr (Or.inl hp₂)))
  refine ⟨p, hp₂, rfl, hp₁, hspot, hc.trans hspot, ?_, fun y hy => ?_⟩
  · rw [hc, s.gauge_eq_shape]
    exact hg
  · exact s.coe_movedPoint_tri w x hmem q y (by rw [hy, firstSide, hloc])

/-- **The side is moved onto the edge of the rectangle left of the middle**, so that it crosses
the line of the slots left of the first slot only. -/
theorem movedPoint_firstSide {q : stdSimplex ℝ (Fin 3)} (hq : q 1 = 0)
    (y : {z : page n // s.gauge (s.coord z) ≤ 1}) (hy : (y : page n) = s.firstSide w q) :
    (s.movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ).im ≠ 0 ∨
      (s.movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ).re = s.first - 3 / 8 := by
  obtain ⟨p, hp₂, -, -, hspot, -, -, hm⟩ := s.firstSide_spec w hq
  rw [hm y hy]
  refine or_iff_not_imp_left.2 fun him => ?_
  rw [not_not, Complex.add_im, Complex.natCast_im, zero_add] at him
  rw [Complex.add_re, Complex.natCast_re, sub_eq_add_neg, add_right_inj]
  set W := wholeSegment s.size_pos
  have hW : (W.size : ℝ) = s.size := rfl
  have hs := s.one_le_size
  have h₁ := (s.shape.moved_spec p).2.2 (Or.inr (Or.inl hp₂))
  obtain ⟨k, hk, e⟩ : ∃ k > 0, s.shape.moved p - mid s.size = (k : ℝ) • s.shape.spot p := by
    refine ⟨_, (radialFactor_mem W.isSize_rect s.shape.isSize_gauge s.shape.gauge_lt_rect
      W.core_mem.1 W.core_mem.2 (s.shape.spot p) (s := 1) ⟨zero_le_one, le_rfl⟩).1, ?_⟩
    rw [Shape.moved, add_sub_cancel_left, hspot]
    rfl
  have him' : (s.shape.spot p).im = 0 := by
    have := congrArg Complex.im e
    simp [him, hk.ne'] at this
    exact this
  have hre : (s.shape.moved p - mid s.size).re < 0 := by
    rw [e, Complex.smul_re, smul_eq_mul]
    refine mul_neg_of_pos_of_neg hk ?_
    have := s.shape.re_cone_left_lt p.1 (t := p.2.1) p.2.1.2
    rw [← hp₂] at this
    exact this him'
  rw [Segment.rect, hW, show (s.shape.moved p - mid s.size).im = 0 by simp [him], abs_zero,
    zero_div, max_eq_left (div_nonneg (abs_nonneg _) (by linarith)),
    div_eq_one_iff_eq (by linarith), abs_of_neg hre] at h₁
  simp [Model.mid] at h₁ ⊢
  linarith

/-- **An end of the side is moved onto its long side near the middle.** -/
theorem movedPoint_firstPole (b : Bool) (y : {z : page n // s.gauge (s.coord z) ≤ 1})
    (hy : (y : page n) = s.firstSide w (stdSimplex.vertex (bif b then 2 else 0))) :
    |(s.movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ).re - s.first - mid s.size| ≤ 1 / 8 ∧
      (s.movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ).im = cond b (1 / 8) (-(1 / 8)) := by
  obtain ⟨⟨b', t, x⟩, -, hb, ht, -, -, -, hm⟩ :=
    s.firstSide_spec w (q := stdSimplex.vertex (bif b then 2 else 0)) (by cases b <;> rfl)
  obtain rfl : b' = b := hb.trans (by cases b <;> simp [stdSimplex.vertex_coe])
  obtain rfl : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (by
    cases b' <;> simpa [stdSimplex.vertex_coe] using ht)
  obtain ⟨h₁, h₂, -⟩ := s.shape.moved_pole b' x
  rw [hm y hy]
  simpa using And.intro h₁ h₂

/-- **The bottom is moved below the line of the slots, with no depth left over it.** -/
theorem movedPoint_bottom (y : {z : page n // s.gauge (s.coord z) ≤ 1})
    (hy : (y : page n) = s.firstSide w (stdSimplex.vertex 0)) :
    ((y : page n) : ℂ) = rowPoint (n := n) .bottom ∧
      ∀ σ, (s.movedPoint (y, σ) : ℂ).im < 0 ∧ s.stepTime (y, σ) = 0 := by
  obtain ⟨⟨b, t, x⟩, -, hb, ht, -, hc, hg, -⟩ :=
    s.firstSide_spec w (q := stdSimplex.vertex 0) rfl
  obtain rfl : b = false := hb.trans (by simp [stdSimplex.vertex_coe])
  obtain rfl : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (by
    simpa [stdSimplex.vertex_coe] using ht)
  refine ⟨?_, fun σ => ⟨?_, (s.edge_spec (x := y) (hy ▸ hg) σ).1⟩⟩
  · rw [hy]
    refine (turned_gap_vertex w (s.gapOf ⟨0, s.size_pos⟩ false) false 0).trans ?_
    simp [gapCorners, lowerFace, turnOrder, Fin.succAbove]
  · show (straighten n _).im < 0
    rw [hy, hc]
    set v := s.shape.spot (false, ⟨1, zero_le_one, le_rfl⟩, x) with hv
    have hH : 0 < s.shape.height := by
      have := s.shape.le_height
      have := abs_nonneg s.shape.mid
      have := abs_nonneg s.shape.left.re
      have := abs_nonneg s.shape.right.re
      linarith
    have hi : v.im = -s.shape.height := by
      simp [hv, Shape.spot, (s.shape.re_cone false 1 x).2]
    have hk := (radialFactor_mem s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect)
      s.core_mem.1 s.core_mem.2 v σ.2).1
    have hneg : ((s.centre : ℂ) + radialPush s.core s.rect s.gauge (σ : ℝ) v).im < 0 := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add, radialPush, Complex.smul_im, hi,
        smul_eq_mul]
      exact mul_neg_of_pos_of_neg hk (neg_lt_zero.2 hH)
    obtain ⟨c, e, hpos⟩ := exists_im_straighten (n := n)
      ((s.centre : ℂ) + radialPush s.core s.rect s.gauge (σ : ℝ) v)
    rw [e]
    exact mul_neg_of_pos_of_neg (hpos hneg.ne) hneg

end Segment

end FieldTheoryResults.PinchCollar

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.SheetPoint
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Map
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnStrands

/-!
# The free sides of the cut book of a presentation

The two copies of the rectangle of a coupon in the cut book of a surgery presentation, placed in
the surgered manifold, are the two sheets of the coupon in the boxes of the graph.

## Main results

* `FieldTheoryResults.CutExterior.bookPlace_sheet`: **the free sides go by the formula of the sheets**.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook (page pageMonodromy cutQuot)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- In the boxes and tubes the straightened book is the surgery map at a point of space. -/
theorem linkPlace_eq_spacePoint {a : Q.layout.linkPage} {q : ℂ} {T : ℝ} {j : ℤ}
    (ha : (a : ℂ × ℝ) = (q, T + j)) (hT : ((q, T + j) : ℂ × ℝ) ∈ Q.layout.fullSet) :
    linkPlace Q a = Q.surgery (Knot.stereoInv (spacePoint Q.slots q (2 * Real.pi * T))) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Q.layout.fullSet_facts hT
  rw [linkPlace_eq_drawnPlace Q (by rw [ha]; exact h₀), ha, drawnPlace_eq Q _ h₁ h₂ h₃,
    show 2 * Real.pi * (T + j) = 2 * Real.pi * T + j * (2 * Real.pi) by ring]
  exact congrArg Q.surgery (congrArg Knot.stereoInv (spacePoint_add_int_mul q _ j))

/-- **The free sides go by the formula of the sheets.** -/
theorem bookPlace_sheet
    (c : Fin P.graph.coupons) (b : Bool) {y : page Q.slots × Icc (0 : ℝ) 1}
    (ht : (y.2 : ℝ) = sheetTime b) {z : ℂ} (hz : z ∈ couponPage (P.graph.size c))
    (he : ((cond b (pageMonodromy Q.word y.1) y.1 : page Q.slots) : ℂ) =
      (P.firstSlot Q.segments c : ℂ) + z) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) = rimPoint P.graph c b z := by
  have hX : turnedPoint Q.word y = ((Q.layout.first c : ℂ) + z, (sheetTime b : ℝ)) := by
    cases b
    · rw [turnedPoint_zero (by simpa [sheetTime] using ht)]
      exact Prod.ext he (by simp [sheetTime])
    · rw [turnedPoint_one (by simpa [sheetTime] using ht)]
      exact Prod.ext he (by simp [sheetTime])
  rw [bookPlace_cutQuot]
  have hp := Q.layout.coe_pushedPoint y
  rw [hX] at hp
  have hsub : ∀ j : Fin (Q.layout.size c),
      (Q.layout.first c : ℂ) + z - (Q.layout.slot ⟨c, j⟩).val = z - (j : ℕ) := fun j => by
    rw [Q.layout.coe_slot ⟨c, j⟩]
    ring
  have hcoupon : ∀ v : ℂ × ℝ, couponBox (P.graph.size c) v ∈ box →
      ∀ (a : Q.layout.linkPage) (j : ℤ),
      (a : ℂ × ℝ) = ((Q.layout.first c : ℂ) + v.1, v.2 + j) →
        linkPlace Q a = P.graph.coupon c (couponBox (P.graph.size c) v) := fun v hv a j ha => by
    rw [linkPlace_eq_spacePoint Q ha (Q.layout.mem_fullSet_of_couponBox c hv j),
      Q.coupon_eq c _ hv, drawnCoupon_couponBox (P.graph.size_pos c)]
    rfl
  by_cases hn : ∃ j : Fin (P.graph.size c), ‖z - (j : ℕ)‖ ≤ 1 / 16
  · obtain ⟨j, hj⟩ := hn
    rcases le_or_gt ‖z - (j : ℕ)‖ (1 / 20 + stripWidth / 2) with h | h
    · rw [rimPoint_of_tube P.graph c b h]
      obtain ⟨hT, i, hi⟩ := Q.layout.pushMove_opened_tube b ⟨c, j⟩ (q := (Q.layout.first c : ℂ) + z)
        (by erw [hsub]; exact hz.2.2 j) (by erw [hsub]; exact h)
      rw [hi] at hp
      have hbox := tubeBox_mem b (hz.2.2 j) h
      rw [Q.arc_eq _ _ hbox, drawnArc_tubeBox]
      erw [hsub] at hp
      set T := arcTime (Q.layout.turns (Q.layout.endArc b ⟨c, j⟩))
        (2 * -sheetSign b * (‖z - (j : ℕ)‖ - 1 / 20) / stripWidth)
      refine (linkPlace_eq_spacePoint Q hp ?_).trans ?_
      · refine Q.layout.fullSet_add_int
          (x := (strandAt Q.word (Q.layout.slot (Q.layout.endArc b ⟨c, j⟩)) T +
            squared (z - (j : ℕ)), T))
          (Or.inr ⟨Q.layout.slot (Q.layout.endArc b ⟨c, j⟩), Q.layout.slot_mem_arcSlots _, ?_⟩) i
        show strandAt Q.word (Q.layout.slot (Q.layout.endArc b ⟨c, j⟩)) T + squared (z - (j : ℕ)) -
          strandAt Q.word (Q.layout.slot (Q.layout.endArc b ⟨c, j⟩)) T ∈ square (1 / 8)
        have h₀ : 0 < ‖z - (j : ℕ)‖ := lt_of_lt_of_le (by norm_num) (hz.2.2 j)
        have hn : ‖((1 / 20 : ℝ) / ‖z - (j : ℕ)‖) • (z - (j : ℕ))‖ = 1 / 20 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            div_mul_cancel₀ _ h₀.ne']
        rw [add_sub_cancel_left, ← squared_smul (t := (1 / 20 : ℝ) / ‖z - (j : ℕ)‖) (by positivity),
          ← squareMove_eq_squared hn]
        exact (squareMove_mem_square_iff _).2 hn.le
      · have ea : Q.layout.endArc b ⟨c, j⟩ = sideArc P.graph c b j := by cases b <;> rfl
        rw [ea, Q.layout_slot]
        rfl
    · rw [rimPoint_of_port P.graph c b hj h]
      have hq := Q.layout.pushMove_opened_port b ⟨c, j⟩ (q := (Q.layout.first c : ℂ) + z)
        ((congrArg norm (hsub j)).ge.trans' h.le) ((congrArg norm (hsub j)).le.trans hj)
      erw [hsub j] at hq
      rw [hq] at hp
      exact hcoupon _ (couponBox_portPush_mem (P.graph.size_pos c) b j h.le hj) _ _ hp
  · push Not at hn
    rw [rimPoint_of_far P.graph c b hn]
    rw [Q.layout.pushMove_opened_far (c := c) (q := (Q.layout.first c : ℂ) + z)
      (Q.layout.mem_rect_first_add.2 ⟨hz.1, hz.2.1⟩) b
          (fun j => (congrArg norm (hsub j)).ge.trans_lt' (hn j)),
      add_sub_cancel_left] at hp
    exact hcoupon _ (couponBox_farPush_mem (P.graph.size_pos c) b hz) _ _ hp

end FieldTheoryResults.CutExterior

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.RowLabels
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.ViewedGauge
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.LowerSheet

/-!
# The sheet at the start of the cut book

The first page of the cut book of a presentation is, over the rectangle of a coupon, the sheet of
the inputs of the coupon: the ends of the slits are the corners at the arcs, and the long
sides of the rectangle are inner points, none of them a vertex of a row.

## Main results

* `FurtherProofs.HQFTComparison.bookPlace_pageFront`: the sheet.
* `FurtherProofs.HQFTComparison.bookPlace_pageFront_end`: the ends of the slits of the coupons.
* `FurtherProofs.HQFTComparison.bookPlace_pageFront_edge`: the long sides of a coupon.
* `FurtherProofs.HQFTComparison.pageFront_ne_edge`, `pageBack_ne_edge`: no vertex of a row is on
  one.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT.OpenBook
open Complex (I)

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- A vertex of the row is on the boundary of the page. -/
theorem rowPoint_notMem_pageInterior {n : ℕ} (v : Model.Vertex n) :
    rowPoint v ∉ pageInterior n := by
  have hrim : ∀ j, rowPoint (Model.rimPair n j).1 ∉ pageInterior n := fun j h =>
    h.1.ne (norm_rowPoint_rimPair j)
  have hend : ∀ (k : Fin n) b,
      rowPoint (bif b then .rightEnd k else .leftEnd k) ∉ pageInterior n := fun k b => by
    rw [rowPoint_end]
    exact slot_add_notMem_pageInterior k (norm_endOffset b)
  cases v with
  | top => exact hrim 0
  | leftUp => exact hrim 1
  | leftDown => exact hrim 2
  | bottom => exact hrim 3
  | rightDown => exact hrim 4
  | rightUp => exact hrim 5
  | leftEnd k => exact hend k false
  | rightEnd k => exact hend k true

/-- An inner point at one time is not a point of the boundary. -/
theorem cutQuot_ne_of_innerPage {n : ℕ} {w : List (Fin (n - 1) × Bool)} {R : Set (page n)}
    {y z : page n × Icc (0 : ℝ) 1} (hy : y.1 ∉ innerPage n) (hz : z.1 ∈ innerPage n) :
    cutQuot w R y ≠ cutQuot w R z := fun e => by
  rcases (eqvGen_glueOff_iff w R).1 ((cutQuot_eq_iff w R).1 e) with h | ⟨-, -, h, -⟩ |
    ⟨-, -, h, -⟩ | ⟨-, h, -⟩
  · exact hy (h ▸ hz)
  · refine hy ((monodromy_mem_pageInterior_iff w).1 ?_)
    rw [show monodromy w (y.1 : ℂ) = (z.1 : ℂ) from congrArg Subtype.val h]
    exact hz
  · exact hy (h ▸ (monodromy_mem_pageInterior_iff w).2 hz)
  · exact h hz

/-- Near a hole the way back to the page is radial. -/
theorem exists_toPage_near_hole {n : ℕ} (k : Fin n) {v : ℂ} (hv₀ : v ≠ 0) (hv : ‖v‖ ≤ 1 / 2)
    {p : punctured n} (hp : (p : ℂ) = k.val + v) :
    ∃ t : ℝ, 0 < t ∧ (toPage n p : ℂ) = k.val + t • v ∧ 1 / 20 ≤ ‖t • v‖ ∧
      ‖t • v‖ ≤ max (1 / 20) ‖v‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv₀
  rcases le_total ‖v‖ (1 / 20) with h | h
  · refine ⟨1 / 20 / ‖v‖, by positivity, ?_, ?_⟩
    · rw [coe_toPage_of_near k hv₀ h hp, Complex.real_smul]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
      exact ⟨le_rfl, le_max_left _ _⟩
  · refine ⟨1, one_pos, ?_, by simpa using h, by simp⟩
    rw [toPage_of_mem (hp ▸ slot_add_mem_page k h hv), hp, one_smul]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The first slot and the size of a coupon within the slots. -/
theorem firstSlot_add_size_le (c : Fin P.graph.coupons) :
    (P.firstSlot Q.segments c : ℝ) + P.graph.size c ≤ Q.slots := by
  exact_mod_cast Q.layout.first_add_le c

/-- **Over the rectangle of a coupon the first page is the sheet of its inputs.** -/
theorem bookPlace_pageFront (c : Fin P.graph.coupons) {p : punctured Q.slots} {z : ℂ}
    (hp : (toPage Q.slots p : ℂ) = (P.firstSlot Q.segments c : ℂ) + z)
    (hz : z ∈ couponPage (P.graph.size c)) :
    bookPlace Q (pageFront Q.word Q.layout.rects p) = rimPoint P.graph c false z :=
  bookPlace_sheet Q c false (y := (toPage Q.slots p, ⟨0, le_rfl, zero_le_one⟩))
    (by simp [sheetTime]) hz hp

/-- The points near a slot of a coupon, seen from its first slot. -/
theorem add_mem_couponPage {r : ℕ} (j : Fin r) {v : ℂ} (h₁ : 1 / 20 ≤ ‖v‖) (h₂ : ‖v‖ ≤ 1 / 8) :
    ((j : ℕ) : ℂ) + v ∈ couponPage r := by
  have hj : (j.val : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  obtain ⟨a, b⟩ := abs_le.1 ((Complex.abs_re_le_norm v).trans h₂)
  refine ⟨⟨?_, ?_⟩, ?_, fun l => ?_⟩
  · simp; linarith
  · simp; linarith
  · simpa using (Complex.abs_im_le_norm v).trans h₂
  · rcases eq_or_ne l j with rfl | hl
    · simpa using h₁
    · have := norm_sub_slot_ge (p := ((j : ℕ) : ℂ) + v) (k := j.val) (δ := 1 / 8)
        (by simpa using h₂) (j := l.val) fun e => hl (Fin.ext e)
      linarith

theorem coe_slot (a : P.graph.Arc) :
    ((Q.slot a).val : ℂ) = (P.firstSlot Q.segments a.1 : ℂ) + ((a.2 : ℕ) : ℂ) := by
  rw [Q.slot_eq, Nat.cast_add]

/-- **The ends of the slits of the coupons are the corners at the arcs.** -/
theorem bookPlace_pageFront_end (a : P.graph.Arc) (b : Bool) :
    bookPlace Q (pageFront Q.word Q.layout.rects (endPt (Q.slot a) b)) =
      rimVertex P.graph (.inr (a, b)) := by
  have hp : (endPt (Q.slot a) b : ℂ) ∈ page Q.slots :=
    slot_add_mem_page _ (norm_endOffset b).ge (by rw [norm_endOffset]; norm_num)
  rw [bookPlace_pageFront Q a.1 (z := ((a.2 : ℕ) : ℂ) + endOffset b)
    ((toPage_of_mem hp).trans (by simp [endPt, coe_slot, add_assoc]))
    (add_mem_couponPage a.2 (norm_endOffset b).ge (by rw [norm_endOffset]; norm_num)),
    rimPoint_of_tube P.graph a.1 false (j := a.2)
      (by rw [add_sub_cancel_left, norm_endOffset]; norm_num [stripWidth])]
  refine congrArg (P.graph.arc a) ?_
  rw [add_sub_cancel_left, tubeBox, squared_endOffset, norm_endOffset]
  cases b <;> simp [endBox, sheetSign] <;> norm_num

/-- A point of a long side of the rectangle of a coupon on the page. -/
def edgePoint (c : Fin P.graph.coupons) (u z : ℝ) : ℂ :=
  ((P.firstSlot Q.segments c : ℝ) - 3 / 8 + u * ((P.graph.size c : ℝ) - 1 / 4) : ℝ) -
    (z / 8 : ℝ) * I

theorem im_edgePoint (c : Fin P.graph.coupons) (u z : ℝ) :
    (edgePoint Q c u z).im = -z / 8 := by
  simp [edgePoint]
  ring

/-- The long sides of the rectangle are inner points of the page. -/
theorem edgePoint_mem_pageInterior (c : Fin P.graph.coupons) {u z : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : |z| = 1) :
    edgePoint Q c u z ∈ pageInterior Q.slots := by
  have h := firstSlot_add_size_le Q c
  have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
  have h₀ : (0 : ℝ) ≤ P.firstSlot Q.segments c := Nat.cast_nonneg _
  have him : |(edgePoint Q c u z).im| = 1 / 8 := by
    rw [im_edgePoint, abs_div, abs_neg, hz]
    norm_num
  refine ⟨norm_add_nine_lt_of_safe ?_ ?_ (by rw [him]; norm_num), fun l =>
    lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)⟩
  · simp [edgePoint]
    nlinarith [hu.1, hu.2]
  · simp [edgePoint]
    nlinarith [hu.1, hu.2]
  · simp [him]
    norm_num

/-- **The long sides of the rectangle are those of the box.** -/
theorem bookPlace_pageFront_edge (c : Fin P.graph.coupons) {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : |z| = 1) {p : punctured Q.slots} (hp : (p : ℂ) = edgePoint Q c u z) :
    bookPlace Q (pageFront Q.word Q.layout.rects p) = P.graph.coupon c (u, 1 / 2, z) :=
  bookPlace_edge Q c (y := (toPage Q.slots p, ⟨0, le_rfl, zero_le_one⟩)) rfl hu hz
    ((toPage_of_mem (hp ▸ pageInterior_subset_page _ (edgePoint_mem_pageInterior Q c hu hz))).trans
      hp)

/-- No vertex of the row at the start is on a long side of a coupon. -/
theorem pageFront_ne_edge (v : Model.Vertex Q.slots) (c : Fin P.graph.coupons) {u z : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : |z| = 1) :
    bookPlace Q (pageFront Q.word Q.layout.rects (vertexPt v)) ≠
      P.graph.coupon c (u, 1 / 2, z) := by
  have hi := edgePoint_mem_pageInterior Q c hu hz
  refine fun h => cutQuot_ne_of_innerPage (z := (⟨_, pageInterior_subset_page _ hi⟩,
    ⟨0, le_rfl, zero_le_one⟩)) (fun hv => rowPoint_notMem_pageInterior v ?_) hi
    (bookPlace_injective Q (h.trans (bookPlace_edge Q c (y := (⟨_, pageInterior_subset_page _ hi⟩,
      ⟨0, le_rfl, zero_le_one⟩)) rfl hu hz rfl).symm))
  have hp : (toPage Q.slots (vertexPt v) : ℂ) = rowPoint v := toPage_of_mem (rowPoint_mem_page v)
  exact hp ▸ (hv : (toPage Q.slots (vertexPt v) : ℂ) ∈ pageInterior Q.slots)

/-- No vertex of the row at the end is on a long side of a coupon. -/
theorem pageBack_ne_edge (v : Model.Vertex Q.slots) (c : Fin P.graph.coupons) {u z : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : |z| = 1) :
    bookPlace Q (pageBack Q.word Q.layout.rects (vertexPt v)) ≠
      P.graph.coupon c (u, 1 / 2, z) := by
  have hi := edgePoint_mem_pageInterior Q c hu hz
  refine fun h => cutQuot_ne_of_innerPage (z := (⟨_, pageInterior_subset_page _ hi⟩,
    ⟨0, le_rfl, zero_le_one⟩)) (fun hv => rowPoint_notMem_pageInterior v ?_) hi
    (bookPlace_injective Q (h.trans (bookPlace_edge Q c (y := (⟨_, pageInterior_subset_page _ hi⟩,
      ⟨0, le_rfl, zero_le_one⟩)) rfl hu hz rfl).symm))
  have hp : (pageMonodromy Q.word ((pageMonodromyHomeo Q.word).symm
      (toPage Q.slots (vertexPt v))) : ℂ) = rowPoint v :=
    (congrArg Subtype.val (pageMonodromy_symm_apply Q.word _)).trans
      (toPage_of_mem (rowPoint_mem_page v))
  exact hp ▸ (monodromy_mem_pageInterior_iff Q.word).2 hv

end FurtherProofs.HQFTComparison

end

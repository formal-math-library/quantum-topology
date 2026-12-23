/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Book
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LegGauge

/-!
# The book of a layout cut along its segments

The coupons of a layout lie in the segments of their slots.  So the turned book squeezed off these
segments into the book cut along the rectangles of the coupons is the book cut along the triangles
of the segments.

## Main definitions

* `FieldTheoryResults.CutExterior.Layout.rects`, `segments`: the open rectangles and segments on the page.
* `FieldTheoryResults.CutExterior.Layout.cutTriangles`: the triangles of the last stage over the segments.

## Main results

* `FieldTheoryResults.CutExterior.Layout.isCutMap`: the cut book of a layout.
* `FieldTheoryResults.CutExterior.Layout.inBand_rects`, `holesInCut_rects`: the cut lies about the inputs
  and holds their circles.
-/

open Set Complex DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.CutExterior.Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- The open rectangles of the coupons on the page. -/
def rects : Set (page n) :=
  {x | ∃ c, (x : ℂ) ∈ L.openRect c}

/-- The open segments of the coupons on the page. -/
def segments : Set (page n) :=
  ⋃ c, segmentOpen w (L.first c) (L.size c)

/-- The triangles of the last stage of the turned layering over the segments. -/
def cutTriangles : Set (Fin (turnedLayering w).size) :=
  {i | ∃ c, (turnedLayering w).closing i ∈ segmentTriangles n (L.first c) (L.size c)}

theorem isOpen_rects : IsOpen L.rects := by
  have e : L.rects = ⋃ c, ((↑) : page n → ℂ) ⁻¹' L.openRect c := by
    ext x
    simp [rects]
  rw [e]
  exact isOpen_iUnion fun c => (isOpen_Ioo.reProdIm isOpen_Ioo).preimage continuous_subtype_val

/-- The rectangles lie in the segments. -/
theorem rects_subset_segments : L.rects ⊆ L.segments := fun _ ⟨c, hre, him⟩ =>
  mem_iUnion.2 ⟨c, mem_segmentOpen_of_rect w (L.first_add_le c) (Ioo_subset_Icc_self hre)
    (abs_le.2 ⟨(mem_Ioo.1 him).1.le, (mem_Ioo.1 him).2.le⟩)⟩

/-- The segments meet the boundary of the page only inside the rectangles. -/
theorem mem_rects_of_notMem_innerPage {x : page n} (hx : x ∈ L.segments)
    (hb : x ∉ innerPage n) : x ∈ L.rects := by
  obtain ⟨c, hc⟩ := mem_iUnion.1 hx
  obtain ⟨k, ⟨h₁, h₂⟩, hk⟩ := exists_circle_of_mem_segmentOpen w hc hb
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hk.le)
  have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hk.le)
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    sub_zero] at hre him
  have e₁ : (L.first c : ℝ) ≤ k.val := by exact_mod_cast h₁
  have e₂ : (k.val : ℝ) + 1 ≤ L.first c + L.size c := by exact_mod_cast h₂
  refine ⟨c, ?_, ?_⟩ <;> constructor <;> linarith [hre.1, hre.2, him.1, him.2]

/-- An open triangle of the first stage is in the segments exactly if the triangle of the last
stage carried to it is over them. -/
theorem tri_closing_mem_segments_iff (i : Fin (turnedLayering w).size)
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    (turnedLayering w).tri 0 ((turnedLayering w).closing i) q ∈ L.segments ↔
      i ∈ L.cutTriangles :=
  mem_iUnion.trans (exists_congr fun _ => tri_mem_segmentOpen_iff w hq)

/-- **The turned book of a layout cut along its segments**, for any depth of the squeeze that
vanishes exactly off them. -/
theorem isCutMap {d : C(page n, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
    (hd₀ : ∀ p, d p = 0 ↔ p ∉ L.segments) :
    (turnedLayering w).IsCutMap L.cutTriangles (turnedBook w)
      (cutBookMap w L.rects d (bookSchedule w).isotopy) :=
  isCutMap_turnedLayering w hd hd₀ L.rects_subset_segments
    (fun _ hx hb => L.mem_rects_of_notMem_innerPage hx hb)
    fun i _ hq => L.tri_closing_mem_segments_iff i hq

/-- **The rectangles lie in the band about the inputs.** -/
theorem inBand_rects : InBand L.rects (range L.slot) := by
  rintro p ⟨c, hre, him⟩
  refine ⟨abs_lt.2 ⟨(mem_Ioo.1 him).1, (mem_Ioo.1 him).2⟩, ?_⟩
  set u : ℝ := (p : ℂ).re - L.first c with hu
  obtain ⟨h₁, h₂⟩ : -(3 / 8) < u ∧ u < (L.size c : ℝ) - 5 / 8 :=
    ⟨by linarith [(mem_Ioo.1 hre).1], by linarith [(mem_Ioo.1 hre).2]⟩
  set j : ℕ := ⌊u + 1 / 2⌋₊ with hj
  have h₃ := Nat.floor_le (show 0 ≤ u + 1 / 2 by linarith)
  have h₄ := Nat.lt_floor_add_one (u + 1 / 2)
  rw [← hj] at h₃ h₄
  have hlt : j < L.size c := by
    have : (j : ℝ) < L.size c := by linarith
    exact_mod_cast this
  refine ⟨L.slot ⟨c, j, hlt⟩, ⟨_, rfl⟩, ?_⟩
  rw [show ((L.slot ⟨c, j, hlt⟩).val : ℝ) = (L.first c : ℝ) + j by simp [slot], abs_le]
  constructor <;> linarith

/-- **The rectangles hold the circles of the inputs.** -/
theorem holesInCut_rects : HolesInCut L.rects (range L.slot) := by
  rintro _ ⟨⟨c, j⟩, rfl⟩ p hp
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hp.le)
  have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hp.le)
  have hj : (j.val : ℝ) + 1 ≤ L.size c := by exact_mod_cast j.isLt
  have hj₀ : (0 : ℝ) ≤ j.val := j.val.cast_nonneg
  simp [slot] at hre him
  refine ⟨c, ?_, ?_⟩ <;> constructor <;> linarith [hre.1, hre.2, him.1, him.2]

end FieldTheoryResults.CutExterior.Layout

end

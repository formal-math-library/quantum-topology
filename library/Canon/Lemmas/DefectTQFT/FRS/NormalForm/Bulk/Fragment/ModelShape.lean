/-
The shape of the model of a fragment in the plane of a frame.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Models

/-!
# The shape of a model fragment

In the plane of a frame the fragment with one exit is continued: the middle line comes from the
lower side along the graph of a bend, and the ribbon that replaces the line above the field goes
on to the upper side.  Of the two vertical ribbons only the last pieces of their projections are
drawn.

## Main definitions

* `DefectTQFT.FRS.IsBend`: the bends.
* `DefectTQFT.FRS.ExitRibbon.modelPlace`, `DefectTQFT.FRS.ExitRibbon.modelSpan`: the graphs.

## Main results

* `DefectTQFT.FRS.ExitRibbon.modelPlace_apart`, `DefectTQFT.FRS.ExitRibbon.modelPlace_avoid`:
  they meet neither each other nor, away from their ends, a rectangle of the fragment.
-/

open Set
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- A smooth path over the levels at the right of `2`, at `36 / 5` next to the field and above. -/
structure IsBend (a : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ a
  mem : ∀ y, a y ∈ Icc (2 : ℝ) 8
  high : ∀ y, 1 - 53 / 10 * chartEps ≤ y → a y = 36 / 5

namespace ExitRibbon

/-- The first coordinate in a frame, with the bend for the ribbon from below and straight
projections for the two vertical ribbons. -/
def modelPlace (a : ℝ → ℝ) : ExitRibbon → ℝ → ℝ
  | left => fun y => columnSlot true * y
  | right => fun y => columnSlot false * y
  | into => a
  | r => r.place

/-- The levels of a ribbon of the model. -/
def modelSpan : ExitRibbon → ℝ × ℝ
  | left => (1 - chartEps, 1)
  | right => (1 - chartEps, 1)
  | into => (-10, 49 / 10)
  | out => (63 / 20, 8)
  | r => r.levels

theorem modelSpan_lt (r : ExitRibbon) : r.modelSpan.1 < r.modelSpan.2 := by
  have := chartEps_pos
  have := chartEps_le
  cases r <;> simp only [modelSpan, levels] <;> linarith

/-- A ribbon ends where it ends in the sketch, save the line continued to the upper side. -/
theorem modelSpan_snd {r : ExitRibbon} (h : r ≠ out) : r.modelSpan.2 = r.levels.2 := by
  cases r <;> first | rfl | exact absurd rfl h

variable {a : ℝ → ℝ} (ha : IsBend a)
include ha

theorem contDiff_modelPlace (r : ExitRibbon) : ContDiff ℝ ∞ (r.modelPlace a) := by
  cases r
  exacts [contDiff_const.mul contDiff_id, ha.contDiff, contDiff_const.mul contDiff_id,
    contDiff_const, contDiff_const, contDiff_const, contDiff_exitPath, contDiff_const,
    contDiff_const, contDiff_fanPath]

/-- The graphs lie in the middle of the rectangle of a frame. -/
theorem modelPlace_mem (r : ExitRibbon) {y : ℝ} (hy : y ∈ Icc r.modelSpan.1 r.modelSpan.2) :
    r.modelPlace a y ∈ Icc (9 / 10 : ℝ) 8 := by
  have := chartEps_pos
  have := chartEps_le
  cases r <;> simp only [modelSpan, levels, mem_Icc] at hy <;>
    simp only [modelPlace, place, mem_Icc, columnSlot, Bool.false_eq_true, if_false, if_true] <;>
    try (constructor <;> linarith)
  · exact ⟨by linarith [(ha.mem y).1], (ha.mem y).2⟩
  · exact ⟨by linarith [(exitPath_mem y).1], by linarith [(exitPath_mem y).2]⟩
  · obtain ⟨h1, h2⟩ := fanPath_mem (y := y) ⟨by linarith, hy.2⟩
    constructor <;> linarith

/-- At its ends a ribbon is at the place it has in the sketch. -/
theorem modelPlace_snd {r : ExitRibbon} (h : r ≠ out) :
    r.modelPlace a r.levels.2 = r.place r.levels.2 := by
  have := chartEps_pos
  cases r <;> first
    | rfl
    | exact absurd rfl h
    | (simp [modelPlace, place, levels, warpedPath_one]; done)
    | (simp only [modelPlace, place, levels]
       rw [ha.high _ (by linarith [chartEps_le]), intoPath_of_ge (by linarith [chartEps_le])])

/-- The graphs do not meet. -/
theorem modelPlace_apart (r r' : ExitRibbon) {y : ℝ} (hy : y ∈ Icc r.modelSpan.1 r.modelSpan.2)
    (hy' : y ∈ Icc r'.modelSpan.1 r'.modelSpan.2) (h : r.modelPlace a y = r'.modelPlace a y) :
    r = r' := by
  have := chartEps_pos
  have := chartEps_le
  have hA := ha.mem y
  have hE := exitPath_mem y
  cases r <;> cases r' <;> simp only [modelSpan, levels, mem_Icc] at hy hy' <;>
    simp only [modelPlace, place, columnSlot, Bool.false_eq_true, if_false, if_true] at h <;>
    first
      | rfl
      | (exfalso; linarith [hy.1, hy.2, hy'.1, hy'.2, hA.1, hA.2])
      | (exfalso; rw [ha.high y (by linarith)] at h
         linarith [hy.1, hy.2, hy'.1, hy'.2, hE.1, hE.2])
      | (exfalso; rw [exitPath_of_ge (by linarith)] at h; linarith)
      | (exfalso; obtain ⟨h1, h2⟩ := fanPath_mem (y := y) ⟨by linarith, by linarith⟩
         linarith [ha.high y (by linarith), hE.1, hE.2])

/-- Apart from its legs no graph meets a rectangle. -/
theorem modelPlace_avoid (r : ExitRibbon) (c : ExitCoupon) {y : ℝ}
    (hy : y ∈ Icc r.modelSpan.1 r.modelSpan.2) (hc : y ∈ Icc c.rect.2.1 c.rect.2.2)
    (hp : r.modelPlace a y ∈ Icc c.rect.1.1 c.rect.1.2) :
    (r ∈ c.below ∧ y = r.modelSpan.2) ∨ (r ∈ c.above ∧ y = r.modelSpan.1) := by
  have := chartEps_pos
  have := chartEps_le
  have hE := exitPath_mem y
  cases r <;> cases c <;>
    simp only [modelSpan, levels, modelPlace, place, ExitCoupon.rect, mem_Icc, columnSlot,
      Bool.false_eq_true, if_false, if_true] at hy hc hp <;>
    first
      | (exfalso; linarith [hy.1, hy.2, hc.1, hc.2])
      | exact Or.inl ⟨by simp [ExitCoupon.below], le_antisymm hy.2 hc.1⟩
      | exact Or.inr ⟨by simp [ExitCoupon.above], le_antisymm hc.2 hy.1⟩
      | (exfalso; rw [ha.high y (by linarith)] at hp; linarith [hp.1, hp.2])
      | (exfalso; rw [exitPath_of_ge (by linarith)] at hp; linarith [hp.1, hp.2])
      | (exfalso; obtain ⟨h1, h2⟩ := fanPath_mem (y := y) ⟨by linarith, by linarith⟩
         linarith [hp.1, hp.2])

end ExitRibbon

end DefectTQFT.FRS

/-
The straight data at the triangles of a dual drawing.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Sites
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Values

/-!
# The data at the triangles

At a positive triangle stands the square of the comultiplication or, filled, its fragment of a
vertex and an edge; at a negative one the square of the multiplication or its fragment of a vertex
and two edges.  Both have the three sides of the triangle as lines at the same places.

## Main definitions

* `FieldTheoryResults.RTDefect.siteData`: the data, filled or not.
* `FieldTheoryResults.RTDefect.siteLine`: the lines of the sides.

## Main results

* `FieldTheoryResults.RTDefect.isSubstitute_siteData`: the square may become the fragment.
-/

open Set CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT.RTDefect
open RibbonGraphB (level)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The data at a triangle, filled or not, positive or negative. -/
@[reducible] def siteData : Bool → Bool → StraightData A
  | false, true => comulSquare A (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  | false, false => mulSquare A (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  | true, true => comulFragment A (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  | true, false => mulFragment A (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- The lines of the sides of a triangle in its data. -/
def siteLine : ∀ (full pos : Bool), Fin 3 → (siteData A full pos).Ribbon
  | false, true => ![ComulLine.inp, ComulLine.left, ComulLine.right]
  | false, false => ![MulLine.out, MulLine.left, MulLine.right]
  | true, true => ![ComulRibbon.inp, ComulRibbon.left, ComulRibbon.right]
  | true, false => ![MulRibbon.out, MulRibbon.left, MulRibbon.right]

/-- The lines are different. -/
theorem siteLine_injective (full pos : Bool) : Function.Injective (siteLine A full pos) := by
  intro i j h
  cases full <;> cases pos <;> fin_cases i <;> fin_cases j <;> first | rfl | simp [siteLine] at h

/-- The places of the lines. -/
theorem place_siteLine (full pos : Bool) (i : Fin 3) :
    (siteData A full pos).place (siteLine A full pos i) = sidePlace pos i := by
  cases full <;> cases pos <;> fin_cases i <;>
    simp [siteData, siteLine, sidePlace] <;> norm_num

/-- The heights of the lines. -/
theorem levels_siteLine (full pos : Bool) (i : Fin 3) :
    if sideEnd pos i then ((siteData A full pos).levels (siteLine A full pos i)).1 = -2 ∧
      ((siteData A full pos).levels (siteLine A full pos i)).2 ∈ Ioo (0 : ℝ) 1
    else ((siteData A full pos).levels (siteLine A full pos i)).1 ∈ Ioo (0 : ℝ) 1 ∧
      ((siteData A full pos).levels (siteLine A full pos i)).2 = 3 := by
  cases full <;> cases pos <;> fin_cases i <;> simp [siteData, siteLine, sideEnd] <;> norm_num

/-- The other ribbons are inside. -/
theorem levels_of_notMem (full pos : Bool) (r : (siteData A full pos).Ribbon)
    (h : ∀ i, siteLine A full pos i ≠ r) :
    ((siteData A full pos).levels r).1 ∈ Ioo (0 : ℝ) 1 ∧
      ((siteData A full pos).levels r).2 ∈ Ioo (0 : ℝ) 1 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  cases full <;> cases pos <;> cases r <;>
    simp [siteData, siteLine] at h0 h1 h2 ⊢ <;> norm_num

/-- Ribbons starting inside start on a rectangle. -/
theorem attached_start_siteData (full pos : Bool) (r : (siteData A full pos).Ribbon)
    (h : ((siteData A full pos).levels r).1 ∈ Ioo (0 : ℝ) 1) :
    ∃ c, r ∈ (siteData A full pos).above c := by
  cases full <;> cases pos <;> cases r <;> first
    | (exfalso; simp at h; done)
    | (exfalso; simp at h; norm_num at h; done)
    | (refine ⟨(), ?_⟩; simp [siteData])
    | (refine ⟨.fan, ?_⟩; simp [siteData])

/-- Ribbons ending inside end on a rectangle. -/
theorem attached_finish_siteData (full pos : Bool) (r : (siteData A full pos).Ribbon)
    (h : ((siteData A full pos).levels r).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ c, r ∈ (siteData A full pos).below c := by
  cases full <;> cases pos <;> cases r <;> first
    | (exfalso; simp at h; done)
    | (exfalso; simp at h; norm_num at h; done)
    | (refine ⟨(), ?_⟩; simp [siteData])
    | (refine ⟨.edge, ?_⟩; simp [siteData])
    | (refine ⟨.edgeLeft, ?_⟩; simp [siteData]; done)
    | (refine ⟨.edgeRight, ?_⟩; simp [siteData])

/-- The rectangles are inside. -/
theorem rect_mem_siteData (full pos : Bool) (c : (siteData A full pos).Coupon) :
    0 < ((siteData A full pos).rect c).2.1 ∧ ((siteData A full pos).rect c).2.2 < 1 := by
  cases full <;> cases pos <;> cases c <;> simp <;> norm_num

/-- The square is the rectangle of the triangle. -/
theorem rect_siteData_square (pos : Bool) (c : (siteData A false pos).Coupon) :
    (siteData A false pos).rect c = (rectSides pos, (1 / 3, 2 / 3)) ∧
      Arrow.mk ((siteData A false pos).morph c) =
        if pos then Arrow.mk Δ[A] else Arrow.mk μ[A] := by
  cases pos <;> simp [siteData, rectSides] <;> norm_num <;> rfl

section Substitute

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (A : C) [FrobeniusObj A]

/-- **A square may become its fragment.** -/
theorem isSubstitute_siteData (pos : Bool) :
    IsSubstitute hθ (siteData A false pos).sketch (siteData A true pos).sketch := by
  cases pos
  exacts [isSubstitute_mul hθ A (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num),
    isSubstitute_comul hθ A (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)]

end Substitute

end FieldTheoryResults.RTDefect

end

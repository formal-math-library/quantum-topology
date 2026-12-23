/-
Substitutions at the squares of a dual drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SketchColumn
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.ComulSketch
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.MulSketch

/-!
# Substitutions at the squares of a dual drawing

A square of a dual drawing and its fragment of a network show the same points at both ends of a
column and have one value, so one may be substituted for the other.

## Main definitions

* `FieldTheoryResults.RTDefect.IsSubstitute`: two sketches of which one may replace the other in a column.

## Main results

* `FieldTheoryResults.RTDefect.isSubstitute_mul`, `FieldTheoryResults.RTDefect.isSubstitute_comul`: the two
  substitutions.
* `FieldTheoryResults.RTDefect.IsSubstitute.exists_diagram`: the two drawings in one column.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set DefectTQFT.FRS
open DefectTQFT.RT (drawingColumn)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- Two sketches over the heights from `0` to `1`, still for one length below and above, with the
same points at both ends and one value. -/
structure IsSubstitute (S S' : GraphSketch C) : Prop where
  window : S.IsWindow 0 1
  window' : S'.IsWindow 0 1
  still : S.IsStill (-1) 0 ∧ S.IsStill 1 2
  still' : S'.IsStill (-1) 0 ∧ S'.IsStill 1 2
  low : (S'.row 0 window'.low).pts = (S.row 0 window.low).pts
  high : (S'.row 1 window'.high).pts = (S.row 1 window.high).pts
  value : ∃ (w w' : List (C × Bool))
    (φ : Autonomous.listObj TangleB.RibbonCat.signedObj w ⟶
      Autonomous.listObj TangleB.RibbonCat.signedObj w'),
    S.ReadsAs hθ 0 1 φ ∧ S'.ReadsAs hθ 0 1 φ

variable {hθ} in
/-- **The two drawings in one column**: the second is read between the points of the first. -/
theorem IsSubstitute.exists_diagram {S S' : GraphSketch C} (h : IsSubstitute hθ S S') :
    ∃ d : Diagram (S.row 0 h.window.low) (S.row 1 h.window.high),
      (∀ c, ∀ q ∈ unitSquare, (d.plaque c q).1 = 1 / 2 ∧
        ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d.plaque c) q (0, 1) = (0, 0, s)) ∧
      (S.diagram h.window).presentedVal hθ (S.isCentred_row 0 h.window.low)
          (S.isCentred_row 1 h.window.high) =
        d.presentedVal hθ (S.isCentred_row 0 h.window.low) (S.isCentred_row 1 h.window.high) ∧
      drawingColumn (S.row 0 h.window.low) (S.row 1 h.window.high) d.figure =
        drawingColumn (S'.row 0 h.window'.low) (S'.row 1 h.window'.high)
          (S'.diagram h.window').figure := by
  obtain ⟨w, w', φ, hS, hS'⟩ := h.value
  have gen : ∀ {X Y : Boundary C}, X = S'.row 0 h.window'.low → Y = S'.row 1 h.window'.high →
      ∃ d : Diagram X Y, d.figure = (S'.diagram h.window').figure ∧
        (∀ c, ∀ q ∈ unitSquare, (d.plaque c q).1 = 1 / 2 ∧
          ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d.plaque c) q (0, 1) = (0, 0, s)) ∧
        drawingColumn X Y d.figure =
          drawingColumn (S'.row 0 h.window'.low) (S'.row 1 h.window'.high)
            (S'.diagram h.window').figure := by
    rintro X Y rfl rfl
    exact ⟨_, rfl, fun c q _ => plaque_diagram_upright S' h.window' c q, rfl⟩
  obtain ⟨d, hd, hup, hcol⟩ :=
    gen (Boundary.eq_of_pts_eq h.low.symm) (Boundary.eq_of_pts_eq h.high.symm)
  refine ⟨d, hup, ?_, hcol⟩
  obtain ⟨e, e', h1⟩ := hS.presentedVal_eq hθ (S.isCentred_row 0 h.window.low)
    (S.isCentred_row 1 h.window.high) h.window rfl rfl (D := S.diagram h.window) rfl
  obtain ⟨_, _, h2⟩ := hS'.presentedVal_eq hθ (S.isCentred_row 0 h.window.low)
    (S.isCentred_row 1 h.window.high) h.window' h.low.symm h.high.symm hd
  rw [h1, h2]

variable (A : C) [FrobeniusObj A]

/-- **A square of the multiplication may become a vertex and two edges.** -/
theorem isSubstitute_mul (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IsSubstitute hθ (mulSquare A a b ha hab hb).sketch (mulFragment A a b ha hab hb).sketch where
  window := isWindow_mulSquare A a b ha hab hb
  window' := isWindow_mulFragment A a b ha hab hb (by simp [mulLevels]) (by simp [mulLevels])
    zero_lt_one
  still := by
    constructor <;> refine StraightData.isStill _ fun r => ?_ <;> cases r <;> norm_num
  still' := by
    constructor <;> refine StraightData.isStill _ fun r => ?_ <;> cases r <;> norm_num
  low := by
    rw [StraightData.row_pts, StraightData.row_pts]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩ <;> cases r <;>
      (try norm_num at h1) <;> (try norm_num at h2)
    exacts [⟨.left, by constructor <;> norm_num, rfl⟩, ⟨.right, by constructor <;> norm_num, rfl⟩,
      ⟨.left, by constructor <;> norm_num, rfl⟩, ⟨.right, by constructor <;> norm_num, rfl⟩]
  high := by
    rw [StraightData.row_pts, StraightData.row_pts]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩ <;> cases r <;>
      (try norm_num at h1) <;> (try norm_num at h2)
    exacts [⟨.out, by constructor <;> norm_num, rfl⟩, ⟨.out, by constructor <;> norm_num, rfl⟩]
  value := ⟨_, _, _, readsAs_mulSquare A a b ha hab hb hθ, readsAs_mulFragment A a b ha hab hb hθ⟩

/-- **A square of the comultiplication may become a vertex and an edge.** -/
theorem isSubstitute_comul (y z : ℝ) (hy : 0 < y) (hyz : y < z) (hz : z < 1) :
    IsSubstitute hθ (comulSquare A y z hy hyz hz).sketch
      (comulFragment A y z hy hyz hz).sketch where
  window := isWindow_comulSquare A y z hy hyz hz
  window' := isWindow_comulFragment A y z hy hyz hz (by simp [comulLevels]) (by simp [comulLevels])
    zero_lt_one
  still := by
    constructor <;> refine StraightData.isStill _ fun r => ?_ <;> cases r <;> norm_num
  still' := by
    constructor <;> refine StraightData.isStill _ fun r => ?_ <;> cases r <;> norm_num
  low := by
    rw [StraightData.row_pts, StraightData.row_pts]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩ <;> cases r <;>
      (try norm_num at h1) <;> (try norm_num at h2)
    exacts [⟨.inp, by constructor <;> norm_num, rfl⟩, ⟨.inp, by constructor <;> norm_num, rfl⟩]
  high := by
    rw [StraightData.row_pts, StraightData.row_pts]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩ <;> cases r <;>
      (try norm_num at h1) <;> (try norm_num at h2)
    exacts [⟨.left, by constructor <;> norm_num, rfl⟩, ⟨.right, by constructor <;> norm_num, rfl⟩,
      ⟨.left, by constructor <;> norm_num, rfl⟩, ⟨.right, by constructor <;> norm_num, rfl⟩]
  value := ⟨_, _, _, readsAs_comulSquare A y z hy hyz hz hθ,
    readsAs_comulFragment A y z hy hyz hz hθ⟩

end FieldTheoryResults.RTDefect

end

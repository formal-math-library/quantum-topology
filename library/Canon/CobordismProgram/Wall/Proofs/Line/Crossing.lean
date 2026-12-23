import Canon.CobordismProgram.Wall.Proofs.Continuous.LineSide
import Canon.CobordismProgram.Wall.Proofs.Overlap.Crossing
import Canon.CobordismProgram.Wall.Proofs.Strands.ClassPoint
import Canon.CobordismProgram.Wall.Proofs.Strands.Slice

/-!
# The crossing interval as a strand

In dimension one the crossing interval is a family of strands with one sheet, of class one: below
the wall at the first cut and above it at the last.  Its slice at the middle is the point at zero.

## Main definitions

* `CobordismProgram.Line.crossingStrand`: the crossing interval among the strands.

## Main results

* `CobordismProgram.Line.mem_part_middleSlice_classCurves`: its slice, labelled by classes.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.value)
open CobordismProgram.Strands

noncomputable section

namespace CobordismProgram.Line

/-- The crossing interval with its frame, in dimension one. -/
abbrev crossingFamily : StructuredFamily (fieldStructure (frameType 1 1)) 1
    (fun i ↦ ((Wall.crossingIndex 0).2.unop i).len) ⦋0⦌ :=
  (Wall.sideCrossing 0).1

/-- The frame is the diagonal. -/
theorem frameVec_crossingFamily (p : crossingFamily.family.total) :
    frameVec crossingFamily p = (Pi.single 0 1, Pi.single 0 1) :=
  (congrFun (Wall.value_sideCrossing 0 p) 0).trans (Wall.crossingVec_last 0)

/-- **The crossing interval is a family of strands.** -/
theorem isStrandFamily_crossingFamily : IsStrandFamily crossingFamily where
  increasing p := by simp [frameVec_crossingFamily]
  inward p _ := by simp [frameVec_crossingFamily]
  offCuts y p hp :=
    ((Wall.isAdmissible_wallSide_zero_iff crossingFamily).1 (Wall.sideCrossing 0).2).2 0 y p hp

/-- The crossing interval among the strands. -/
def crossingStrand : (strandSub.toDiagram.obj (Wall.crossingIndex 0)) _⦋0⦌ :=
  ⟨(Wall.sideCrossing 0).1, mem_strandSub_iff.2 isStrandFamily_crossingFamily⟩

/-- The height of the crossing interval over a time. -/
theorem height_crossingFamily (f : Sheet crossingFamily) {q : ℝ × TopologicalSimplex 0}
    (hq : q ∈ Strands.span crossingFamily.family.intervals) :
    onPlane f.1 q = Pi.single 0 (q.1 - 1 / 2) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (f.2.sheetPoint_mem hq)
  exact ((Wall.mem_part_sideCrossing 0).1 hβ).1

/-- The sheet crosses between the cuts. -/
theorem sheetClass_crossingFamily (f : Sheet crossingFamily) :
    (sheetClass crossingFamily f.1).val = 1 := by
  set s := stdSimplex.vertex (S := ℝ) (X := Fin 1) 0
  have key : ∀ j : Fin 2, ((crossingFamily.family.intervals 0).mid j s) - 1 / 2 < 0 ↔
      j.val < (sheetClass crossingFamily f.1).val := fun j ↦ by
    refine Iff.trans ?_ (isStrandFamily_crossingFamily.height_mid_neg_iff_lt f.2 (s := s) j)
    change _ ↔ onPlane f.1 ((crossingFamily.family.intervals 0).mid j s, s) 0 < 0
    rw [height_crossingFamily f (mid_mem_span _ j s), Pi.single_eq_same]
  have h0 : (crossingFamily.family.intervals 0).mid (0 : Fin 2) s = ((0 : ℝ) + 1 / 4) / 2 := rfl
  have h1 : (crossingFamily.family.intervals 0).mid (1 : Fin 2) s = ((3 / 4 : ℝ) + 1) / 2 := rfl
  have hlt : 0 < (sheetClass crossingFamily f.1).val := (key 0).1 (by rw [h0]; norm_num)
  have hle : ¬ 1 < (sheetClass crossingFamily f.1).val := fun h ↦ by
    have := (key 1).2 h
    rw [h1] at this
    norm_num at this
  omega

/-- The middle of the box is one half. -/
theorem centre_crossingFamily (s : TopologicalSimplex 0) :
    centre crossingFamily.family.intervals s = 1 / 2 := by
  change ((0 : ℝ) + 1) / 2 = _
  norm_num

/-- **The slice of the crossing at the middle**, labelled by classes, is the point at zero with
class one. -/
theorem mem_part_middleSlice_classCurves {k₀ : Fin 0 → ℕ}
    {β : Fin (1 * (((Wall.crossingIndex 0).2.unop 0).len + 2))} {p : Point 0 0} :
    p ∈ (middleSlice (Curves.isIncreasing_family
        (classCurves isStrandFamily_crossingFamily)) k₀).family.part β ↔
      p.1.1 = 0 ∧ β = finProdFinEquiv ((0 : Fin 1), ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩) := by
  refine (mem_part_middleSlice_iff _).trans ?_
  have hc := centre_mem_span crossingFamily.family.intervals p.2
  change sheetPoint (fun _ ↦ p.1.1) (centre crossingFamily.family.intervals p.2, p.2) ∈
    (classCurves isStrandFamily_crossingFamily).bordism.part β ↔ _
  rw [Curves.mem_part_iff]
  constructor
  · rintro ⟨-, f, hf, e⟩
    refine ⟨?_, hf.symm.trans (congrArg finProdFinEquiv (Prod.ext (Subsingleton.elim _ _)
      (Fin.ext (sheetClass_crossingFamily f))))⟩
    rw [show p.1.1 = onPlane f.1 (centre crossingFamily.family.intervals p.2, p.2) from e.symm,
      height_crossingFamily f hc, centre_crossingFamily, sub_self, Pi.single_zero]
  · rintro ⟨h0, rfl⟩
    have hmem : (((0 : ℕ → ℝ), fun _ : Fin 1 ↦ (1 / 2 : ℝ)), p.2) ∈
        crossingFamily.family.part (0 : Fin 1) :=
      (Wall.mem_part_sideCrossing 0).2 ⟨by simp, fun i ↦ by norm_num⟩
    obtain ⟨f, e⟩ := exists_sheet isStrandFamily_crossingFamily.increasing
      (crossingFamily.family.mem_total_of_mem_part hmem)
    refine ⟨hc, f, congrArg finProdFinEquiv (Prod.ext (Subsingleton.elim _ _)
      (Fin.ext (sheetClass_crossingFamily f))), ?_⟩
    change onPlane f.1 (centre crossingFamily.family.intervals p.2, p.2) = p.1.1
    rw [centre_crossingFamily, h0]
    exact e

end CobordismProgram.Line

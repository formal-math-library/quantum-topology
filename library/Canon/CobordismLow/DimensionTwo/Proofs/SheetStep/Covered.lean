import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Cover

/-!
# Families covered by sheet boxes

A family is covered by sheet boxes when every critical point lies in the interior of a compact set
at whose critical points all is framed, or in the core of a box over parameters without zero
coordinate.  Covered by no box, all its critical points are framed.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.IsSheetCovered`: covered by a number of boxes.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_isSheetCovered`: families in position are covered.
* `CobordismLow.DimensionTwo.Framed.IsSheetCovered.hasCriticalPointsIn`: no box is left.
-/

open Set Canon.Bordism
open CobordismLow.Generic (IsChartBound atParam)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- Every critical point is in the interior of a compact set of framed critical points or in the
core of one of `j` sheet boxes over parameters without zero coordinate. -/
def IsSheetCovered (x : StructuredFamily (fieldStructure labelType) m k b) (N j : ℕ) : Prop :=
  IsChartBound x.family N ∧
    ∃ (W : Set (Coords N × Canon.TopologicalSimplex b.len))
      (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N),
      IsFrameExtension x W f ∧ criticalSet x N ⊆ W ∧
      ∃ (S : Set (Coords N × Canon.TopologicalSimplex b.len)) (B : Fin j → SheetBox x W f),
        IsCompact S ∧ (∀ q ∈ criticalSet x N, q ∈ S → ∀ h : inclPoint N q ∈ x.family.total,
          IsCriticalIn CriticalData.IsFramed x ⟨inclPoint N q, h⟩) ∧
        (∀ i, ∀ p ∈ (B i).params, ∀ l, p l ≠ 0) ∧
        criticalSet x N ⊆ interior S ∪ ⋃ i, (B i).core

variable {x : StructuredFamily (fieldStructure labelType) m k b}

/-- A family valid along orbits, framed over the boundary and at the critical points where the
Hessian vanishes on the second vector, is covered by sheet boxes. -/
theorem exists_isSheetCovered (hx : IsOrbitValidOver x N univ)
    (hbd : ∀ s : Canon.TopologicalSimplex b.len, (∃ l, s l = 0) →
      HasCriticalPointsIn CriticalData.IsFramed (atParam x s))
    (hzero : HasCriticalPointsIn (fun J ↦ J.hessVV = 0 → J.IsFramed) x) :
    ∃ j, IsSheetCovered x N j := by
  obtain ⟨hN, W, f, hf⟩ := hx
  obtain ⟨S, hS, hfr, j, B, hB, hcov⟩ := exists_sheetCover hN hf hbd hzero
  exact ⟨j, hN, W, f, hf.1, hf.2.1, S, B, hS, hfr, hB, hcov⟩

/-- **No box is left.** A family covered by no sheet box has framed critical points. -/
theorem IsSheetCovered.hasCriticalPointsIn (h : IsSheetCovered x N 0) :
    HasCriticalPointsIn CriticalData.IsFramed x := by
  obtain ⟨hN, W, f, -, -, S, B, -, hfr, -, hcov⟩ := h
  refine (hasCriticalPointsIn_iff_forall_criticalSet hN).2 fun q hq ↦ hfr q hq ?_
  refine (hcov hq).elim (fun h ↦ interior_subset h) fun h ↦ ?_
  obtain ⟨i, -⟩ := mem_iUnion.1 h
  exact i.elim0

end CobordismLow.DimensionTwo.Framed

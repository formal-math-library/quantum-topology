import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCoords
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.PositiveBirths
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitBox

/-!
# Families covered by lips boxes

A family valid along orbits is covered by boxes away from the boundary of the simplex when every
critical point has a positive birth or lies in the core of a box.  Covered by no box, it has all
its critical points with vanishing Hessian on the second vector framed.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.HasPositiveBirthAt`: the condition at a point in coordinates.
* `CobordismLow.DimensionTwo.Framed.IsLipsCovered`: covered by a number of boxes.

## Main results

* `CobordismLow.DimensionTwo.Framed.IsLipsCovered.hasCriticalPointsIn`: no box is left.
-/

open Set Canon.Bordism
open CobordismLow.Generic (IsChartBound)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- A point in coordinates, where it lies on a member, has a positive birth if it is critical. -/
def HasPositiveBirthAt (x : StructuredFamily (fieldStructure labelType) m k b)
    (q : Coords N × Canon.TopologicalSimplex b.len) : Prop :=
  ∀ h : inclPoint N q ∈ x.family.total,
    IsCriticalIn CriticalData.HasPositiveBirth x ⟨inclPoint N q, h⟩

/-- Every critical point has a positive birth or lies in the core of one of `j` boxes over
parameters inside the simplex, and the family is valid along orbits. -/
def IsLipsCovered (x : StructuredFamily (fieldStructure labelType) m k b) (N j : ℕ) : Prop :=
  IsChartBound x.family N ∧ ∃ W f, IsValidExtensionOver x (N := N) W f univ ∧
    ∃ B : Fin j → OrbitBox x W f, (∀ i, ∀ p ∈ (B i).params, ∀ l, p l ≠ 0) ∧
      ∀ q ∈ criticalSet x N, HasPositiveBirthAt x q ∨ ∃ i, q ∈ (B i).core

/-- **No box is left.** A family covered by no box has all critical points with vanishing Hessian
on the second vector framed. -/
theorem IsLipsCovered.hasCriticalPointsIn {x : StructuredFamily (fieldStructure labelType) m k b}
    (h : IsLipsCovered x N 0) :
    IsOrbitValidOver x N univ ∧
      HasCriticalPointsIn (fun J ↦ J.hessVV = 0 → J.IsFramed) x := by
  obtain ⟨hN, W, f, hf, B, -, hcov⟩ := h
  exact ⟨⟨hN, W, f, hf⟩, hasCriticalPointsIn_isFramed_of_hasPositiveBirth hN hf
    ((hasCriticalPointsIn_iff_forall_criticalSet hN).2 fun q hq ↦
      (hcov q hq).resolve_right fun ⟨i, _⟩ ↦ i.elim0)⟩

end CobordismLow.DimensionTwo.Framed

import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily

/-!
# Families of labelled surfaces in good position for framed functions

In coordinates of a chart bound the critical points of the last time form the set where the time
components of both vectors of the frame vanish.  A family is in position over a set of parameters
when one extension of the frame, smooth along fibres, covers all critical points and, at those
over the set, the time component of the second vector with the label on it is valid along the
orbits of that vector.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.criticalSet`: the coordinates of the critical points.
* `CobordismLow.DimensionTwo.Framed.IsValidExtensionOver`: a given extension covers them and is
  valid along orbits over a set.
* `CobordismLow.DimensionTwo.Framed.HasExtendedFrame`: some extension covers the critical points.
* `CobordismLow.DimensionTwo.Framed.IsOrbitValidOver`: some extension is valid along orbits over a
  set.
-/

open Canon.Bordism Set
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- The coordinates of the critical points of the last time on the members. -/
def criticalSet (x : StructuredFamily (fieldStructure labelType) m k b) (N : ℕ) :
    Set (Coords N × Canon.TopologicalSimplex b.len) :=
  {q | ∃ h : inclPoint N q ∈ x.family.total,
    ∀ i, ((value x ⟨inclPoint N q, h⟩).1 i).2 1 = 0}

/-- An extension of the frame which covers the critical points and is, at those over a set of
parameters, valid along the orbits of the second vector. -/
def IsValidExtensionOver (x : StructuredFamily (fieldStructure labelType) m k b) {N : ℕ}
    (W : Set (Coords N × Canon.TopologicalSimplex b.len))
    (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N)
    (A : Set (Canon.TopologicalSimplex b.len)) : Prop :=
  IsFrameExtension x W f ∧ criticalSet x N ⊆ W ∧
    ∀ q ∈ criticalSet x N, q.2 ∈ A → ∀ h : inclPoint N q ∈ x.family.total,
      IsGoodJet 0 (orbitSecond f q) (orbitThird f q) (value x ⟨inclPoint N q, h⟩).2.2

/-- One extension of the frame covers the critical points. -/
def HasExtendedFrame (x : StructuredFamily (fieldStructure labelType) m k b) (N : ℕ) : Prop :=
  Generic.IsChartBound x.family N ∧ ∃ W f, IsFrameExtension x (N := N) W f ∧ criticalSet x N ⊆ W

/-- One extension of the frame covers the critical points and is valid along orbits over a set of
parameters. -/
def IsOrbitValidOver (x : StructuredFamily (fieldStructure labelType) m k b) (N : ℕ)
    (A : Set (Canon.TopologicalSimplex b.len)) : Prop :=
  Generic.IsChartBound x.family N ∧ ∃ W f, IsValidExtensionOver x (N := N) W f A

end CobordismLow.DimensionTwo.Framed

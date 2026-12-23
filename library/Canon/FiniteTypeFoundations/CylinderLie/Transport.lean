/-
The `Y`-part of the LMO invariant of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization

/-!
# The LMO invariant `Z̃^Y` of homology cylinders

A homology cylinder is read as a Lagrangian cobordism with the left-bracketed word at both ends.
The part without struts of its normalised LMO invariant is the series `Z̃^Y` of Jacobi diagrams
on the colours `i⁺`, `i⁻`; `SymplecticJacobi.Series.chiInverseSPhi` carries it to `H₁(F_g; ℚ)`.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.IsYValue Φ x u`: `u` is a value of `Z̃^Y` of the cylinder `x`.
-/

open StrandChord

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

/-- The series `u` is a **value of `Z̃^Y`** of the homology cylinder `x` for the associator `Φ`:
it is the `Y`-part, the part without struts, of a value of the normalised LMO invariant of `x`
with the left-bracketed word at both ends.

See more: chm-functorial-lmo-invariant p.43, Z̃^Y
Convention: the colour i⁺ is `Sum.inl i` and i⁻ is `Sum.inr i`; A^Y(g⁺ ∪ g⁻) is read as the image of the projection `JacobiSeries.yPart`. A relation, as existence and uniqueness of values are theorems. -/
def IsYValue {g : ℕ} (Φ : CompletedChordAlgebra ℚ (Fin 3)) (x : Cylinder g)
    (u : JacobiSeries ℚ (Fin g ⊕ Fin g)) : Prop :=
  ∃ z : TsA ℚ g g,
    IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z ∧
      u = JacobiSeries.yPart ℚ (Fin g ⊕ Fin g) z.1

end FiniteTypeFoundations.CylinderLie

end

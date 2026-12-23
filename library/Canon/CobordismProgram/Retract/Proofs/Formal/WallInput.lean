import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismProgram.Powers.Proofs.CoherentTransfer
import Canon.CobordismProgram.Retract.Proofs.Formal.Rows
import Canon.CobordismProgram.Retract.Proofs.Formal.Sides

/-!
# The crossing interval, as a restriction map

If evaluation at the crossing interval is a weak equivalence on the field theories with a domain
wall, then maps of diagrams into the replacement of the target see the map of the crossing
interval out of the arrow as an equivalence.

## Main definitions

* `CobordismProgram.Retract.crossingMap n`: the crossing interval out of the arrow.

## Main results

* `CobordismProgram.Retract.isEquivFor_crossingMap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- The map out of the arrow given by the crossing interval. -/
def crossingMap (n : ℕ) : row n 1 ⦋1⦌ ⟶ wallDiagram n :=
  CobordismLow.Slices.elementMap (F := wallDiagram n) (d := rowIndex n 1 ⦋1⦌)
    (PBordFrWallGamma.crossing n)

/-- If evaluation at the crossing is a weak equivalence, so is restriction along its map. -/
theorem isEquivFor_crossingMap (hC : IsSymmetricMonoidalComplete C)
    (h : IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C)) :
    IsEquivFor C (crossingMap n) := by
  obtain ⟨E, hE, hEeval⟩ := Powers.exists_coreToCoherentNat (A := PBordFrWallGamma n (n + 1))
    (𝟙 (wallDiagram n)) C (fun d => isWeakEquivalence_of_isIso _) hC
  have h' := h.of_homotopyClass_eq (hEeval _ (PBordFrWallGamma.crossing n))
  exact (CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).1
    ((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp _).1
      (IsWeakEquivalence.of_comp_left hE h'))

end CobordismProgram.Retract

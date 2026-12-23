import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismLow.DimensionOne.Proofs.Evaluation
import Canon.CobordismProgram.Powers.Proofs.CoherentTransfer
import Canon.CobordismProgram.Wall.Proofs.Continuous.Comparison

/-!
# Evaluation at the crossing from a model of the bordisms with a domain wall

Field theories with a domain wall are coherent transformations out of the continuous framed
families with the side condition of the wall.  So evaluation at the interval that crosses the
wall is a weak equivalence as soon as it is one on a diagram over these families which has a map
into it whose composite is local: only a right inverse up to local maps is needed.

## Main definitions

* `CobordismProgram.Wall.crossingIndex n`: the index of the 1-morphisms.
* `CobordismProgram.Wall.sideCrossing n`: the crossing interval as a continuous family.

## Main results

* `CobordismProgram.Wall.isWeakEquivalence_evalCrossing_of_isLocal_comp`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open CobordismLow (Local.IsLocal Opens.fieldBord)
open CobordismProgram.Excision (sideSub)

noncomputable section

namespace CobordismProgram.Wall

variable (n : ℕ)

/-- The index `(⟨1⟩, (1, 0, …, 0))` of the 1-morphisms. -/
abbrev crossingIndex : CobordismLow.Powers.Index (n + 1) :=
  ((1 : ℕ), op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))

/-- The interval that crosses the wall once, as a continuous family with the side condition of
the wall. -/
def sideCrossing : ((sideSub (wallSide n)).toDiagram.obj (crossingIndex n)) _⦋0⦌ :=
  ((toWallSide n).app (crossingIndex n)).app (op ⦋0⦌) (PBordFrWallGamma.crossing n)

/-- **Evaluation at the crossing from a right inverse up to local maps.** Let `φ` map a diagram
`X` to the continuous families with the side condition of the wall and let `ψ` map `Y` to `X`
with a local composite, some element `y` of `Y` going into the component of the crossing.  If
evaluation at the image of `y` in `X` is a weak equivalence on the maps from `X` to `C`,
evaluation at the crossing is one on the field theories with a domain wall with values in `C`. -/
theorem isWeakEquivalence_evalCrossing_of_isLocal_comp
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (hC : IsSymmetricMonoidalComplete C)
    {X Y : CobordismLow.Powers.Diagram (n + 1)} {φ : X ⟶ (sideSub (wallSide n)).toDiagram}
    {ψ : Y ⟶ X} (hloc : Local.IsLocal (ψ ≫ φ)) (y : (Y.obj (crossingIndex n)) _⦋0⦌)
    (hy : SSet.π₀.mk (((ψ ≫ φ).app (crossingIndex n)).app (op ⦋0⦌) y) =
      SSet.π₀.mk (sideCrossing n))
    (heval : IsWeakEquivalence (coherentNat.evalAt (F := X) (G := Functor.uncurry.obj C)
      (crossingIndex n) ((ψ.app (crossingIndex n)).app (op ⦋0⦌) y))) :
    IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C) := by
  obtain ⟨E, hE, hEeval⟩ := Powers.exists_coreToCoherentNat (toWallSide n) C
    (isWeakEquivalence_toWallSide_app n) hC
  refine (hE.comp ?_).of_homotopyClass_eq (hEeval _ (PBordFrWallGamma.crossing n)).symm
  have hrs := hloc C (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  rw [← coherentNat.precomp_evalAt ψ] at heval
  rw [coherentNat.precomp_comp] at hrs
  have := CobordismGeneral.Assembly.isWeakEquivalence_comp_comp hrs heval
  rw [← coherentNat.precomp_comp, coherentNat.precomp_evalAt] at this
  exact this.of_homotopyClass_eq
    (CobordismLow.DimensionOne.evalAt_eq_of_π₀_mk_eq (crossingIndex n) hy)

end CobordismProgram.Wall

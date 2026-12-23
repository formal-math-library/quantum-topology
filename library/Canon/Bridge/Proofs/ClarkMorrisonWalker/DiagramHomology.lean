/-
The homology of the disoriented complex of a diagram of a link.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.HomologyFinite
import Canon.ClarkMorrisonWalker.MovieClass

/-!
# The bigraded homology of a record with a frame

For a record that a link shows, the homology of the disoriented complex is the sum of its parts,
finitely many of which are non-zero, each finitely generated, with the unnormalized Jones
polynomial as graded Euler characteristic.

## Main results

* `ClarkMorrisonWalker.recordHomology_bigraded`.
-/

noncomputable section

open BarNatan (OrientedTangleDiagram)

namespace ClarkMorrisonWalker

/-- **The bigraded homology of a diagram and its Euler characteristic.** -/
theorem recordHomology_bigraded
    (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) :
    (∀ r, DirectSum.IsInternal fun j =>
        homologyPart (recordComplex GaussianInt gaussianI X)
          (recordShifts GaussianInt gaussianI X) r j) ∧
      {p : ℤ × ℤ | homologyPart (recordComplex GaussianInt gaussianI X)
        (recordShifts GaussianInt gaussianI X) p.1 p.2 ≠ ⊥}.Finite ∧
      (∀ r j, Module.Finite GaussianInt
        (homologyPart (recordComplex GaussianInt gaussianI X)
          (recordShifts GaussianInt gaussianI X) r j)) ∧
      Module.gradedEulerChar GaussianInt (fun r j =>
          homologyPart (recordComplex GaussianInt gaussianI X)
          (recordShifts GaussianInt gaussianI X) r j) =
        LinkPoly.unnormalizedJones X.toCode.1 X.toCode.2 :=
  ⟨fun r => Diagram.PD.isInternal_homologyPart F r,
    Diagram.PD.finite_setOf_homologyPart_ne_bot F,
    fun r j => Diagram.PD.finite_homologyPart F r j,
    gradedEulerChar_eq_unnormalizedJones F
      (X.toCode.1.isChainComparison_disorientedComplex X.toCode.2)
      (Diagram.PD.hasHomogeneousEdges_toLinkDiagram F)⟩

end ClarkMorrisonWalker

end

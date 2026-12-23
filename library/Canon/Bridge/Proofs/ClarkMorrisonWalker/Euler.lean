import Canon.Bridge.Proofs.ClarkMorrisonWalker.HomologyTransfer
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.KnotPolynomial.UnnormalizedJones
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Proofs

/-!
# The graded Euler characteristic of disoriented Khovanov homology

Over the Gaussian integers with parameter `i` the homology of an oriented code with a frame has
finitely many non-zero bidegree parts, and its graded Euler characteristic is the unnormalized
Jones polynomial, once its chains are identified with those of the translated code.

## Main results

* `ClarkMorrisonWalker.gradedEulerChar_eq_unnormalizedJones`;
* `ClarkMorrisonWalker.finite_nontrivial_homologyPart`.
-/

noncomputable section

open Canon.ClarkMorrisonWalker (HasHomogeneousEdges gaussianUnitI
  disorientedKhovanov_functorial_proved)

namespace ClarkMorrisonWalker

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
  {C : CochainComplex (CategoryTheory.Mat_ (DisCob GaussianInt gaussianI)) ℤ}
  {s : ∀ r, (C.X r).ι → ℤ}
  {Ψ : ∀ r, Chains C r ≃ₗ[GaussianInt]
    Canon.ClarkMorrisonWalker.KhChains GaussianInt gaussianI (X.1.toLinkDiagram X.2) r}
  (e : IsChainComparison C s (X.1.toLinkDiagram X.2) Ψ)
  (hD : HasHomogeneousEdges GaussianInt gaussianI (X.1.toLinkDiagram X.2))

include F e hD

/-- The graded Euler characteristic is the unnormalized Jones polynomial. -/
theorem gradedEulerChar_eq_unnormalizedJones :
    Module.gradedEulerChar GaussianInt (fun r j => homologyPart C s r j) =
      LinkPoly.unnormalizedJones X.1 X.2 :=
  (e.gradedEulerChar_eq hD).trans
    ((disorientedKhovanov_functorial_proved.2.2.2.2.1 F.drawnDiagram).2.trans
      (X.1.unnormalizedJones_toLinkDiagram X.2))

/-- Only finitely many bidegree parts are non-zero. -/
theorem finite_nontrivial_homologyPart :
    {p : ℤ × ℤ | Nontrivial (homologyPart C s p.1 p.2)}.Finite :=
  e.finite_setOf_nontrivial hD (disorientedKhovanov_functorial_proved.2.2.2.2.1 F.drawnDiagram).1

end ClarkMorrisonWalker

end

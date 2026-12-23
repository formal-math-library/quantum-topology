import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedClasses

/-!
# Components of the cycles of a dg point

A dg point carries a semifree dg algebra presenting the animated algebra of the point under it,
so a cycle of degree zero of the dg algebra gives a point of that animated algebra and with it an
element of the ring of the point.

## Main definitions

* `DerivedGeometry.Prestack.dgPoints.cycleComponent v a`: the element of the ring of the point
  under `v` that the cycle `a` gives.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The component of a cycle `a` of degree zero of the algebra `A` of a dg point: the class in
`π₀` of the map from one variable to `A` that sends it to `a`, read in the ring of the point,
whose animated algebra is that of `A`.

See more: standard textbooks -/
def dgPoints.cycleComponent (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (a : zeroCycles (algebraOf ((dgPoints.algebra Y).app _ v)).1) :
    pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ v) :=
  cast
    (congrArg (fun z => ((nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) z) :
        CommAlgCat.{u} k) : Type u))
      (show (toAnimated k).app _ ((dgPoints.algebra Y).app _ v) =
        Y.proj.app _ ((dgPoints.point Y).app _ v) from v.2.symm))
    (π₀.mk (componentPoint (a := (⟨1⟩ : PolynomialAlgebraCat k))
        (MvPolynomial.aeval fun _ => a)) :
      π₀ (pointsSpace (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟨1⟩))

end DerivedGeometry.Prestack

end

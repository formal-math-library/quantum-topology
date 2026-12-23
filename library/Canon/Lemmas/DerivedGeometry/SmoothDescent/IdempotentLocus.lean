import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCoCartesian

/-!
# The algebras on which an idempotent becomes one

For a semifree algebra `R` and an element `r` of `H₀ R`, the arrows out of `R` that send `r` to
one are the objects under `R` of one part of the decomposition of `R` by an idempotent.

## Main definitions

* `DerivedGeometry.idempotentLocus R r`: these arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The arrows out of `R` that send `r` to one on `H₀`. -/
def idempotentLocus (R : (semifreeAlgebras k).Obj)
    (r : pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R)) :
    Set ((altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌) :=
  {a | (pointMap (dgAlgebraPiZero k) (𝟙 _) (slicePointEdge a)).hom r = 1}

end DerivedGeometry

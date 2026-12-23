import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.Homology

/-!
# The value of a class over the ground ring

## Main definitions

* `DerivedGeometry.DGExamples.groundValue k`: a class of `H₀` of the ground algebra, as an element
  of `k`.
-/

universe u

namespace DerivedGeometry.DGExamples

/-- A class of `H₀` of the ground algebra, read in the ground ring: it has no boundaries. -/
noncomputable def groundValue (k : Type u) [CommRing k] :
    CommDGAlgCat.zeroHomology (groundAlgebra k) →+* k :=
  Ideal.Quotient.lift (CommDGAlgCat.zeroBoundaries (groundAlgebra k))
    (CommDGAlgCat.zeroCycles (groundAlgebra k)).val.toRingHom
    fun x ⟨_, _, e⟩ => (show (0 : k) = x.1 from e).symm

end DerivedGeometry.DGExamples

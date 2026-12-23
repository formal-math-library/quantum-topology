import Canon.AlgebraicTopology.TQFT.Invertible.HermitianLine
import Mathlib.Topology.Algebra.Module.FiniteDimension

universe u

namespace HermitianSpace

/-- Every object of `fVect_ℂ^pos` is complete (a finite-dimensional complex Hilbert space), and
the underlying type of the object `of V` is `V`.
Catalogue: qt-def-category-of-finite-dimensional-hilbert-spaces-hermitian-inne. -/
theorem completeSpace_and_coe_of :
    (∀ X : HermitianSpace.{u}, CompleteSpace X) ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V],
        (of V : Type u) = V :=
  ⟨fun X => FiniteDimensional.complete ℂ X, fun _ _ _ _ => rfl⟩

end HermitianSpace

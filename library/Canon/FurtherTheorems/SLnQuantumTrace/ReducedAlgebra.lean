/-
The algebra structure of the reduced SLn skein algebra.
-/
import Canon.FurtherTheorems.SLnQuantumTrace

/-!
# The algebra structure of the reduced `SLₙ` skein algebra

The reduced `SLₙ` skein algebra is a quotient of the stated one by a two-sided ideal, so it is an
algebra over the ground ring.  The instances are named here: statements about the reduced algebra
then do not mention the ideal.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace.ReducedSLnSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (n : ℕ) (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R]
  (v : Rˣ)

/-- The reduced `SLₙ` skein algebra is a semiring, with the operations of the quotient. -/
instance instSemiring : Semiring (ReducedSLnSkein n o R v) :=
  inferInstance

/-- The reduced `SLₙ` skein algebra is an algebra over the ground ring, as a quotient of the stated
one. -/
instance instAlgebra : Algebra R (ReducedSLnSkein n o R v) :=
  inferInstance

end FurtherTheorems.SLnQuantumTrace.ReducedSLnSkein

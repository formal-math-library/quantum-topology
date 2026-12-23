/-
The four-form `tr (F ∧ F)` of a connection over a four-manifold.
-/
import Canon.Gauge.MatrixBundle
import Canon.Manifold.Dolbeault
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The form `tr (F ∧ F)`

For a connection on an `SU(N)`-bundle over a four-manifold the curvatures in two trivialisations
are conjugate, so `tr (F ∧ F)` is a four-form on the manifold.

## Main definitions

* `Gauge.MatrixBundle.Connection.traceFormSq`: the form `tr (F ∧ F)`.
-/

open Set Module
open scoped Manifold ContDiff Bundle Matrix.Norms.L2Operator

noncomputable section

universe w

namespace Gauge.MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : ℕ}
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}

/-- The four-form `tr (F ∧ F)` of a connection, read at each point in one trivialisation around
it; another gives the same, the trace being invariant under conjugation. -/
def Connection.traceFormSq (A : P.Connection) :
    (x : M) → TangentSpace (𝓡 4) x [⋀^Fin (2 + 2)]→L[ℝ] ℝ := fun x =>
  (Complex.reCLM.comp
      (LinearMap.toContinuousLinearMap
        (Matrix.traceLinearMap (Fin N) ℝ ℂ))).compContinuousAlternatingMap
    (Manifold.wedgeForms (J := 𝓡 4) (A.curvature (P.exists_mem x).choose)
      (A.curvature (P.exists_mem x).choose) x)

end Gauge.MatrixBundle

end

/-
Spaces with charts are locally path connected.
-/
import Canon.Lemmas.Covering.IntegralCover

/-!
# Spaces with charts are locally path connected

* `AlgebraicTopology.locallyPathConnectedSpace_of_forall_exists_chart`: a space in which every point
  lies in the source of a chart with values in `ℝⁿ` is locally path connected.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-! ### The orientation covering -/

section Covering

variable [T2Space M]

variable {e : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [T2Space M] in
/-- A space in which every point lies in the source of a chart with values in `ℝⁿ` is locally
path connected. -/
theorem locallyPathConnectedSpace_of_forall_exists_chart
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    LocallyPathConnectedSpace M :=
  letI := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin n)) M hM
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M

end Covering

end AlgebraicTopology

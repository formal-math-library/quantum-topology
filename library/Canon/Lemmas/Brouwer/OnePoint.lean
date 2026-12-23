import Canon.Lemmas.Brouwer.Sphere
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# One-point compactifications of finite-dimensional spaces are not contractible

The one-point compactification of a finite-dimensional real vector space `V` is homeomorphic to
the unit sphere of a Euclidean space of dimension `dim V + 1`
(`onePointEquivSphereOfFinrankEq`), so by `Brouwer.not_contractibleSpace_sphere`:

* `Brouwer.not_contractibleSpace_onePoint`: `OnePoint V` is not contractible;
* `Brouwer.not_nullhomotopic_id_onePoint`: the identity map of `OnePoint V` is not null-homotopic.
-/

open Metric

namespace Brouwer

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- The one-point compactification of a finite-dimensional real vector space is not
contractible. -/
theorem not_contractibleSpace_onePoint : ¬ ContractibleSpace (OnePoint V) := by
  intro h
  have e : OnePoint V ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (Fintype.card_fin _).symm
  exact not_contractibleSpace_sphere e.symm.contractibleSpace

/-- The identity map of the one-point compactification of a finite-dimensional real vector space
is not null-homotopic. -/
theorem not_nullhomotopic_id_onePoint : ¬ (ContinuousMap.id (OnePoint V)).Nullhomotopic :=
  fun h => not_contractibleSpace_onePoint V ((contractible_iff_id_nullhomotopic _).2 h)

end Brouwer

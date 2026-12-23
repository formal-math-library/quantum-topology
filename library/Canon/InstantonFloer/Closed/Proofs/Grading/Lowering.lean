/-
The differential of a generic perturbation lowers the degree by one.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexOne
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs

/-!
# The degree of the differential

A generic perturbation has finitely many classes, so a shift, and the grading drops by one along a
trajectory of index one.  So the differential lowers the degree by one.

## Main results

* `FarTopology.InstantonClosed.map_differential_degreePart_le_of_isGeneric`: the degree `-1`.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The differential of a generic perturbation lowers the degree by one.** -/
theorem map_differential_degreePart_le_of_isGeneric (hπ : IsGeneric P π)
    (d : OrientationData P π) (j : ZMod 8) :
    (degreePart d (j + 1)).map (differential d) ≤ degreePart d j := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.1 A hA
  exact map_differential_degreePart_le_of_grades d (exists_hasDegree P π)
    (fun _ hα hirr _ hβ hirr' _ hA hone _ _ hi hj =>
      grade_eq_add_one_of_hasIndexOne P π ⟨hα, hirr⟩ ⟨hβ, hirr'⟩ hA hone hδ hi hj) j

end FarTopology.InstantonClosed

end

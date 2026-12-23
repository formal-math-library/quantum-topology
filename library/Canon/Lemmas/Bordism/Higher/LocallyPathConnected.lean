import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts

/-!
# Submanifolds are locally path connected

* `HigherBord.IsSubmanifold.locallyPathConnectedSpace`
-/

namespace HigherBord

/-- A submanifold is locally path connected. -/
theorem IsSubmanifold.locallyPathConnectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {L : Set E} (h : IsSubmanifold d L) :
    LocallyPathConnectedSpace L := by
  obtain ⟨_, -⟩ := exists_chartedSpace_of_isSubmanifold (ι := ((↑) : L → E)) .subtypeVal
    (by rwa [Subtype.range_coe])
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) L

end HigherBord

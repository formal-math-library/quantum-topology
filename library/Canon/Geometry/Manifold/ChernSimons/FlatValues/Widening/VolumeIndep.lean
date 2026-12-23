import Canon.Geometry.Manifold.ChernSimons.FlatValues
import Canon.Lemmas.ChernSimons.VolumeIndependence

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace ChernSimons.VolumeIndep

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}

section Borel

variable [BorelSpace M] [CompactSpace M]

/-- Under the added hypothesis `[BorelSpace M]`: the Chern–Simons functional does not depend
on the oriented volume. -/
theorem chernSimonsFunctional_eq_of_volume_of_borel {𝔤 ι : Type*} [LieRing 𝔤]
    [LieAlgebra ℝ 𝔤] [Fintype ι] (tr : GaugeTrace 𝔤 ι) (V V' : OrientedVolume M o)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) :
    (OrientedVolume.integral V fun x u v z ↦
      ((csForm tr ⟨A, 0⟩ x u v z).re : ℂ)).re / (8 * Real.pi ^ 2) =
    (OrientedVolume.integral V' fun x u v z ↦
      ((csForm tr ⟨A, 0⟩ x u v z).re : ℂ)).re / (8 * Real.pi ^ 2) := by
  unfold OrientedVolume.integral
  rw [integral_eq V' V]

end Borel

end ChernSimons.VolumeIndep

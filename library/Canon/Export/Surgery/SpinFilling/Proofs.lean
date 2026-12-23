import Canon.Bridge.Proofs.Export.Surgery.SpinNullBordism
import Canon.Export.Surgery.SpinFilling.Statements

/-!
# Spin fillings of 3-manifolds: proof
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- A connected spin three-manifold bounds a connected spin four-manifold.

Route: Kirby's theorem that three-dimensional spin bordism vanishes is the older
`Canon.ClosedOrientedManifold.exists_spinFilling` (an even surgery presentation whose trace
carries the structure), carried over by `Export.exists_isBoundaryOf_connected`: spin structures
correspond by `Manifold.SpinStructureB.otherEquiv`, and the collared filling becomes a spin
boundary by `Manifold3.isRokhlinInvariant_of_isSpinExtension`, whose signature value is discarded. -/
theorem exists_connected_spinFilling_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle oM)
    (σ : Manifold.SpinStructureB oM p₀) :
    IsSpinNullBordant σ :=
  exists_isBoundaryOf_connected oM p₀ σ

end Export

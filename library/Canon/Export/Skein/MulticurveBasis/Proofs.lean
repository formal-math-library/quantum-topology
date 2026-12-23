import Canon.Export.Skein.MulticurveBasis.Statements
import Canon.Lemmas.Export.Skein.FlatLift
import Mathlib.Data.Set.Prod

/-!
# The multicurve basis of a skein algebra: proof

Flat lifts are rotated about their centre lines to vertical bands, for which the library has the
basis by the isotopy classes of smooth multicurves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

-- Mathlib has two structures of a smooth manifold on `ℝ`; the statement uses the additive one.
attribute [local instance 2000] ContMDiffAdd.toIsManifold
attribute [local instance 0] TopCat.of.chartedSpace

/-- The flat lifts of multicurves form a basis of the skein algebra.

Route: Przytycki's theorem is the library's basis of vertically framed multicurves
`Skein.exists_basis_curveClass_smoothMulticurveClass` (general position, diagram map and its kernel
are proved beneath it); flat lifts exist by `Export.exists_flat_framedLink` (annular neighbourhoods
`Skein.exists_isBandFamily_range_eq`) and have the vertical class by
`Export.mk_eq_curveClass_of_flat`.  Departures: the theorem
`exists_basis_flatLift_of_isFiniteTypeSurface` of the older part of the library is not used, and the finite type
of the surface is not needed. -/
theorem exists_basis_flatLift_multicurve_proved {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    [BoundarylessManifold (𝓡∂ 2) F] (hF : Surface.IsFiniteType F)
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    (∀ C : Set F, Surface.IsSmoothMulticurve C →
      ∃ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), L.IsFlatLift C (1 / 2)) ∧
    Module.Free R (Skein.SkeinModule (Skein.thickenedOrientation o) R A) ∧
    ∃ b : Module.Basis (Surface.SmoothMulticurveClass F) R
        (Skein.SkeinModule (Skein.thickenedOrientation o) R A),
      ∀ (c : Surface.SmoothMulticurveClass F) (C : Set F), C ∈ c →
        ∀ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
          L.IsFlatLift C (1 / 2) →
          b c = Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L := by
  obtain ⟨b, hb⟩ := exists_basis_flat o R A (1 / 2)
  refine ⟨fun C hC => ?_, Module.Free.of_basis b, b, fun c C hC L hL => ?_⟩
  · obtain ⟨L, hflat, hfr⟩ := exists_flat_framedLink o hC (1 / 2)
    exact ⟨L, by rwa [Set.prod_singleton], hflat⟩
  · obtain ⟨hfr, hflat⟩ := hL
    rw [Set.prod_singleton] at hfr
    exact hb c C hC L hflat hfr

end Export

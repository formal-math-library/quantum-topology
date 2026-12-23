/-
Essentiality of all-A state surfaces, proved.
-/
import Canon.Knot.StateSurface.Proofs.Model.Exterior
import Canon.Knot.StateSurface.Proofs.Universal
import Canon.Knot.StateSurface.Statements

/-!
# State surfaces of adequate diagrams, proved

## Main results

* `Knot.isEssential_allAStateSurface_proved`
-/

open scoped Manifold
open Metric

-- The statement is elaborated with `ℝ³` charted over itself, as without `TopCat.of.chartedSpace`.
attribute [local instance 2000] chartedSpaceSelf

namespace Knot

/-- **Ozawa's theorem.**

Route: the surface and an exterior adapted to it are built in boxes about the crossings by
`SkeinStructure.StateSurface.exists_adapted_drawing`. Departures: neither Ozawa's decomposition of
the surface into plumbed surfaces of alternating diagrams, with Gabai's theorem on Murasugi sums,
nor the polyhedral decomposition of Futer, Kalfagianni and Purcell, with the normal form of discs
and the absence of normal bigons in it, is used. Loops of the surface are read in Dehn's
presentation of the link group, where the labels of
`SkeinStructure.StateSurface.exists_dehnLabels` show that the surface is injective on fundamental
groups and that no power of a meridian is one of its loops; this passes to the exterior by
`SkeinStructure.isPi1Injective_exterior` and `SkeinStructure.eq_zero_of_homotopic_meridian`, and
gives both conditions on discs by `SkeinStructure.StateSurface.isEssentialByDiscs_of_graphs`. -/
theorem isEssential_allAStateSurface_proved {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K) (hc : P.IsConnected)
    (hA : P.IsAAdequate) :
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3)))
        (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F ∧
        L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) ∧
    ∀ (D : Diagram.PlaneDiagram n)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3))) (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      P.Presents o D → D.IsAllAStateSurface L F →
        L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E →
          Manifold3.IsEssentialByDiscs (Subtype.val ⁻¹' (stereoInv '' F) : Set E) :=
  ⟨SkeinStructure.StateSurface.exists_adapted_drawing K hK, fun _ _ _ _ hD hF hE =>
    SkeinStructure.StateSurface.isEssentialByDiscs_of_isAllAStateSurface hc hA hD hF hE⟩

end Knot

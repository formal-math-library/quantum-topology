/-
Proofs of the hyperbolization theorem for complements of knots in the 3-sphere.
-/
import Canon.Knot.Trichotomy.Statements
import Canon.Bridge.Proofs.Knot.HyperbolisationTrichotomy
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# Hyperbolization of knot complements: proofs

## Main results

* `Knot.exists_completeStructure_compl_of_not_isTorusKnot_of_not_isSatellite_proved`
-/

namespace Knot

/-- Thurston's hyperbolization theorem for knot complements, with two hypotheses on the knot.

Route: the exterior of such a knot is irreducible (`Knot.Tube.isIrreducible_exterior_other`) and its
torus is incompressible (`Knot.Tube.isPi1Injective_boundary_exterior_of_not_isUnknot`). It has no
essential torus, since `K` is not a satellite
(`Canon.exists_essentialTorus_iff_isSatelliteKnot_proved`), and its interior is not Seifert fibred,
since `K` is not a torus knot (`Manifold3.nonempty_seifertFibration_compl_iff_isTorusKnot_proved`).
So by the torus theorem (`TorusTheorem.isAtoroidal_of_isGeomAtoroidal`) it is atoroidal, and it is
not one of the two interval bundles. So Thurston's hyperbolisation of Haken manifolds bounded by
tori (`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`)
gives the structure (`Knot.exists_completeStructure_compl_of_hyperbolisation`). -/
theorem exists_completeStructure_compl_of_not_isTorusKnot_of_not_isSatellite_proved
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : IsTame K)
    (hT : ¬ IsTorusKnot K) (hS : ¬ IsSatellite K) :
    ∃ S : Hyperbolic.CompleteStructure ↥Kᶜ, S.volume < ⊤ :=
  exists_completeStructure_compl_of_hyperbolisation
    (fun M _ _ _ _ _ _ _ =>
      Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved M)
    hK hT hS

end Knot

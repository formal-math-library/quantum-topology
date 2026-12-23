/-
Proof of the hyperbolization theorem for complements of knots that are neither torus knots nor
satellite knots.
-/
import Canon.Knot.Trichotomy.Statements
import Canon.Bridge.Proofs.Knot.HyperbolisationTrichotomy
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# Hyperbolization of knot complements: the two exclusions at once

## Main results

* `Knot.exists_completeStructure_compl_of_not_isTorusKnot_or_isSatellite_proved`
-/

namespace Knot

/-- Thurston's hyperbolization theorem for knot complements.

Route: the two exclusions are taken apart, and Thurston's hyperbolisation of Haken manifolds
bounded by tori
(`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`)
applies to the exterior, with the torus theorem
(`Knot.exists_completeStructure_compl_of_hyperbolisation`). -/
theorem exists_completeStructure_compl_of_not_isTorusKnot_or_isSatellite_proved
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : IsTame K)
    (h : ¬ (IsTorusKnot K ∨ IsSatellite K)) :
    ∃ S : Hyperbolic.CompleteStructure ↥Kᶜ, S.volume < ⊤ :=
  exists_completeStructure_compl_of_hyperbolisation
    (fun M _ _ _ _ _ _ _ =>
      Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved M)
    hK (fun hT => h (Or.inl hT)) fun hS => h (Or.inr hS)

end Knot

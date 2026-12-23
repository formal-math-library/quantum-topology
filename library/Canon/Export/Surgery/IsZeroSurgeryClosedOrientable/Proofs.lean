/-
Zero surgery on a tame knot is a closed connected orientable 3-manifold: proof.
-/
import Canon.Export.Surgery.IsZeroSurgeryClosedOrientable.Statements
import Canon.Bridge.Proofs.Export.Surgery.ZeroSurgeryClosed

/-!
# Zero surgery on a knot: proof
-/

open Metric

namespace Export

-- the scalar instances on `ℂ` under which the statement is read
attribute [local instance 10000] NormedField.toNormedCommRing

/-- Zero surgery on a tame knot gives a closed connected orientable 3-manifold.

Route: the tube is halved, which keeps the surgery (`Knot.isDehnSurgery_halved`); a motion makes
it smooth (`Canon.IsTube.exists_knot_openTube`) and, after a conjugation of the disc, oriented
(`Canon.isOrientedTube_or_discConj`); surgery there is a smooth closed oriented manifold
(`Canon.IsFramedLinkTubes.exists_isFramedSurgery`, `Canon.IsFramedSurgeryGluing.isLinkSurgery`),
unique up to homeomorphism (`Canon.IsDehnFilling.nonempty_homeomorph`), and connected as exterior
and solid torus are and meet (`Canon.IsTube.pathConnectedSpace_knotExterior`), as in
`Canon.IsZeroSurgery.closedOrientable`. Departure: only integrality of the framing is used, not
that the longitude is null-homologous, so the knot need not first be replaced by a smooth one
with its Seifert framing. -/
theorem isZeroSurgery_closedOrientable_proved (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : Knot.IsTube K ν)
    (hlong : (AlgebraicTopology.singularHomologyB ℤ 1).map (TopCat.ofHom
      (hν.boundaryTorus.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)))) =
        0)
    (W : Type) [TopologicalSpace W] (hW : Manifold3.IsDehnSurgeryAlong ν 0 1 W)
    (N : Type) [TopologicalSpace N] (h : Nonempty (N ≃ₜ W)) :
    TopManifold.IsClosedManifold 3 N ∧ ConnectedSpace N ∧
      Nonempty (TopManifold.Orientation 3 N) := by
  obtain ⟨e⟩ := h
  exact closedOrientable_of_longitudeSurgery (Knot.isTubeBridge_comp_solidTorusShrink hW.1 hW.2.1)
    (Knot.isDehnSurgery_halved hW isCoprime_one_right e.symm)

end Export

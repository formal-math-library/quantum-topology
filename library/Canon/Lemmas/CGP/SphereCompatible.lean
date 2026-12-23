/-
Compatibility of the unknot of the 3-sphere, drawn by the round annulus of the cube, with the
classes of the first cohomology of its complement.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# The unknot of the 3-sphere as a compatible triple

* `CGP.isCompatible_sphereRoundClass_iff`: the unknot of the 3-sphere drawn by the round annulus
  of the cube coloured by a weight module `X`, with the class that takes the value `a` on the
  loops winding once around it, is a compatible triple exactly when `X` is homogeneous of degree
  `a`, for the annulus directed as its parametrization, or `-a`, for the annulus directed
  against it.
-/

namespace CGP

open CategoryTheory MonoidalCategory Set Metric AlgebraicTopology RibbonGraphB
open scoped Manifold ContDiff Topology

/-- The unknot of the 3-sphere drawn by the round annulus coloured by `X`, with the class that
takes the value `a` on the loops winding once around it, is a compatible triple exactly when `X`
is homogeneous of degree `roundSign d • a`: all the meridians of the annulus carry this value. -/
theorem isCompatible_sphereRoundClass_iff {r : ℕ} [NeZero r]
    (X : QuantumGroup.UnrolledSl2.WeightModuleB r) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsCompatible r (sphereGraph (Diagram.roundAnnulus X d))
        (sphereRoundClass X d (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) a) ↔
      QuantumGroup.UnrolledSl2.WeightModuleB.hasDegree r (roundSign d • a) X := by
  constructor
  · intro hc
    obtain ⟨μ, hμ, -⟩ : ∃ μ : C(Circle, ↥((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ),
        (sphereGraph (Diagram.roundAnnulus X d)).IsMeridian
          ((sphereDrawing (Diagram.roundAnnulus X d)).edge (0 : Fin 1)) μ ∧ ∀ z : Circle,
          ((μ z : ↥((sphereGraph (Diagram.roundAnnulus X d)).support)ᶜ) :
            sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
            sphereChart (_ + (z : ℂ).re • _ + (z : ℂ).im • _) :=
      (sphereDrawing (Diagram.roundAnnulus X d)).exists_isMeridian_of_isMeridianDisc
        (Diagram.isMeridianDisc_roundAnnulus X d (0 : Fin 1)) (fun _ _ _ => mem_univ _)
    have h1 := hc _ _ ((sphereDrawing (Diagram.roundAnnulus X d)).isEdge (0 : Fin 1)) μ hμ
    rwa [evalLoop_sphereRoundClass_of_isMeridian X d a _ μ hμ] at h1
  · intro h e Y he μ hμ
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon (P := sphereDrawing (Diagram.roundAnnulus X d))
    rw [evalLoop_sphereRoundClass_of_isMeridian X d a _ μ hμ]
    exact h

end CGP

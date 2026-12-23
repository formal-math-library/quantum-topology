/-
Three Lagrangian lines of the torus, and the weights of the cylinders between them.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThreeLines

/-!
# Weights do not simply add up

On the torus take the lines of the two winding classes and of their sum.  The cylinders between
successive lines have the weight `0`, and so has the cylinder from the first line to the third; but
this is no gluing of the other two, whatever the maps: the Maslov index of the three lines is `-1`,
and a gluing has the weight `1`.

## Main result

* `Checks.TorusCylinderWeights.not_isGluing_cylinder_flatTorus`
-/

open AlgebraicTopology Manifold.FlatTorus

noncomputable section

namespace Checks.TorusCylinderWeights

open BordismB BordismB.ExtendedBordismB

/-- **The correction term counts.**  The cylinder of weight `0` over the torus between the lines of
the first winding class and of the sum of the two is not a gluing of the cylinders of weight `0`
through the line of the second winding class. -/
theorem not_isGluing_cylinder_flatTorus
    (h₁ : flatTorus.IsLagrangianB (Submodule.span ℝ {windingClassOne ℝ}))
    (h₂ : flatTorus.IsLagrangianB (Submodule.span ℝ {windingClassTwo ℝ}))
    (h₃ : flatTorus.IsLagrangianB (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}))
    (j₁ j₂ : (BordismB.cylinder flatTorus).carrier → (BordismB.cylinder flatTorus).carrier) :
    ¬ (cylinder flatTorus h₁ h₂).IsGluing (cylinder flatTorus h₂ h₃) (cylinder flatTorus h₁ h₃)
      j₁ j₂ := by
  rintro ⟨-, β, hβ, hw⟩
  obtain rfl : β = periodForm ℝ := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ
    (isIntersectionForm_flatTorus_periodForm ℝ)
  have h := BordismPresentation.SignatureLayer.maslovIndexB_threeLines (ω := periodForm ℝ)
    (a := windingClassOne ℝ) (b := windingClassTwo ℝ) (periodForm_self ℝ)
    (by rw [periodForm_windingClassOne_windingClassTwo]; exact one_ne_zero) 1 1
  rw [periodForm_windingClassTwo_windingClassOne, one_smul, one_smul] at h
  have e₁ : (BordismB.cylinder flatTorus).pushLagrangian (Submodule.span ℝ {windingClassOne ℝ}) =
      Submodule.span ℝ {windingClassOne ℝ} := map_comap_map_inEnd_cylinder flatTorus _
  have e₃ : (BordismB.cylinder flatTorus).pullLagrangian
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) =
      Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} :=
    map_comap_map_outEnd_cylinder flatTorus _
  have hw' : (0 : ℤ) = 0 + 0 - (periodForm ℝ).maslovIndexB
      ((BordismB.cylinder flatTorus).pushLagrangian (Submodule.span ℝ {windingClassOne ℝ}))
      (Submodule.span ℝ {windingClassTwo ℝ}) ((BordismB.cylinder flatTorus).pullLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) := hw
  rw [e₁, e₃] at hw'
  erw [h] at hw'
  norm_num at hw'

end Checks.TorusCylinderWeights

end

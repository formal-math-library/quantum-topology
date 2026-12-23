/-
The deformation of the normal operator of a holomorphic curve, at its two ends.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign

/-!
# The ends of the deformation of the normal operator

## Main results

* `SkeinCount.comp_normalOperator_zero`: it begins with the normal part of the linearised equation.
* `SkeinCount.normalOperator_one_comp`: at its end it commutes with the rotation.
-/

open scoped Manifold ContDiff

namespace SkeinCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}
  {I : S → E →L[ℝ] E}

/-- The derivative of the field `-w` along the curve. -/
theorem alongDeriv_neg (w : S → E) (p : S) :
    alongDeriv u (fun q => -w q) p = -alongDeriv u w p := by
  have h : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (-w q)) =
      -fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q) := funext fun q => map_neg _ _
  rw [alongDeriv, h]
  exact mfderiv_neg

/-- The linearised equation for the field `-w`. -/
theorem linearisedEquation_neg (w : S → E) (p : S) :
    linearisedEquation J u (fun q => -w q) p = -linearisedEquation J u w p := by
  simp only [linearisedEquation, alongDeriv_neg, map_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg]
  abel

/-- The deformation begins with the normal part of the linearised equation. -/
theorem comp_normalOperator_zero (hI : IsNormalRotation J u I) (w : S → E) (p : S) :
    (I p).comp (normalOperator J u I 0 w p) = (I p).comp (linearisedEquation J u w p) := by
  ext v
  simp [normalOperator, (hI.2 p _).2.1]

/-- The deformation ends with an operator that commutes with the rotation. -/
theorem normalOperator_one_comp (hI : IsNormalRotation J u I) {w : S → E}
    (hw : ∀ p, I p (I p (w p)) = -w p) (p : S) :
    normalOperator J u I 1 (fun q => I q (w q)) p = (I p).comp (normalOperator J u I 1 w p) := by
  have h : linearisedEquation J u (fun q => I q (I q (w q))) p = -linearisedEquation J u w p := by
    rw [funext hw, linearisedEquation_neg]
  ext v
  simp only [normalOperator, h]
  simp [(hI.2 p _).2.1]
  module

end SkeinCount

/-
A functional with a continuous kernel that is not smooth.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.DiscModel
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Integration against a kernel that is not smooth

On the circle of the disc, the integral of a one-form against the absolute value of the imaginary
part is a linear function of the boundary field.

## Main definitions

* `BVBFV.DiscModel.absTimes`: the field times the absolute value of the imaginary part.
* `BVBFV.DiscModel.absIntegral`: its integral.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.DiscModel

open Manifold

/-- A boundary one-form times the absolute value of the imaginary part. -/
def absTimes (a : formsOn disc disc.aPart 1) :
    (x : disc.N) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x => absHeight x • a.1 x

/-- It is continuous in charts. -/
theorem continuousInCharts_absTimes (a : formsOn disc disc.aPart 1) :
    ContinuousInCharts (𝓡 1) (absTimes a) := fun c v =>
  (continuous_absHeight.continuousOn).smul ((IsSmoothForm.continuousInCharts (𝓡 1) a.2.1) c v)

/-- The integral of a boundary one-form against the absolute value of the imaginary part. -/
def absIntegral : formsOn disc disc.aPart 1 →ₗ[ℝ] ℂ where
  toFun a := ((integral (𝓡 1) disc.boundaryOrientation (absTimes a) : ℝ) : ℂ)
  map_add' a b := by
    have h : absTimes (a + b) = fun x => absTimes a x + absTimes b x :=
      funext fun x => smul_add (absHeight x) (a.1 x) (b.1 x)
    rw [h, integral_add_of_continuousInCharts (𝓡 1) _ (continuousInCharts_absTimes a)
      (continuousInCharts_absTimes b) finrank_euclideanSpace_fin.symm, Complex.ofReal_add]
  map_smul' t a := by
    have h : absTimes (t • a) = t • absTimes a :=
      funext fun x => smul_comm (absHeight x) t (a.1 x)
    rw [h, LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm,
      Complex.ofReal_mul]
    rfl

end BVBFV.DiscModel

end

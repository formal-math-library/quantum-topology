import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Euler
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassOf
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.EulerClass

/-!
# The degree of a line bundle on the curve over a field and its class on the charts

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.hasLineDegree_iff`: a line bundle on `X × Spec K` has
  degree `d` exactly when the Euler characteristic of its class is that of the trivial class
  plus `d`.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- A line bundle on `X × Spec K` has degree `d` exactly when the Euler characteristic of its
class on the charts is that of the trivial class plus `d`. -/
theorem hasLineDegree_iff {K : Type u} [Field K] [Algebra k K]
    (L : (X ⊗ specOver k K).left.LineBundle) (d : ℤ) :
    Scheme.Modules.HasLineDegree (snd X (specOver k K)).left L.1 d ↔
      (C.bundleClass L).euler = (1 : C.toTwoChartCurve.BundleClass K).euler + d := by
  rw [bundleClass, TwoChartCurve.BundleClass.euler_mk, TwoChartCurve.BundleClass.euler_one]
  exact (C.model K).hasDegree_iff_euler_eq
    (fun r ↦ (C.model_e₀_tmul r 1).trans (by rw [map_one, mul_one]))
    (fun r ↦ (C.model_e₁_tmul r 1).trans (by rw [map_one, mul_one])) L.2

end ClassicalLanglands.Picard.TwoChartCover

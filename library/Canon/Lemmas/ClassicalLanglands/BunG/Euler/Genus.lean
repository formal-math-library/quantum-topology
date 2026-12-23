/-
The genus of a curve through two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TrivialDeterminant
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TwoChart
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# The genus of a curve through two charts

For two charts of a smooth projective connected curve `X` the dimension of `H¹(X, O)` is that of
the cokernel of the Čech map of their rings.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.finrank_cohomology_one_unit`.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet CurveField
open ClassicalLanglands.CurveBridge

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- **The genus through two charts.** -/
theorem TwoChartCover.finrank_cohomology_one_unit (D : TwoChartCover f) :
    Module.finrank k (Scheme.Modules.cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) =
      Module.finrank k (D.toTwoChartCurve.A ⧸ (LinearMap.range D.toTwoChartCurve.i₀.toLinearMap ⊔
        LinearMap.range D.toTwoChartCurve.i₁.toLinearMap)) := by
  have := CurveBridge.isIntegral f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have := D.nonempty_inf
  let _ : Algebra D.toTwoChartCurve.A X.functionField :=
    (X.germToFunctionField (D.U₀ ⊓ D.U₁)).hom.toAlgebra
  have : IsScalarTower k D.toTwoChartCurve.A X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f (D.U₀ ⊓ D.U₁) c).symm
  have : IsFractionRing D.toTwoChartCurve.A X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X (D.U₀ ⊓ D.U₁)
      (D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t)
  rw [← genus_eq_finrank_cohomology_one f,
    D.toTwoChartCurve.genus_eq_finrank_quotient X.functionField]

end ClassicalLanglands.Picard

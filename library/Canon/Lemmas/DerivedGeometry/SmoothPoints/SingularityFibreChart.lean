import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreOnCharts
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# The singularities of a quasi-smooth stack over its charts

Over an affine `Z` smooth over a quasi-smooth stack `Y` the singularities of `Y` are those of `Z`:
a point of `Sing(Y)` over a point of `Z` is the same as a point of `Sing(Z)` over it.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.5.

## Main results

* `DerivedGeometry.Prestack.IsQuasiSmoothStack.bijective_singularityFibre_chart`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}

/-- **The singularities of a quasi-smooth stack `Y` over an affine smooth over it are those of the
affine**: over a point `w` of the chart `c` the points of the singularities of `Y` are the
functionals of the algebra of `c`. -/
theorem IsQuasiSmoothStack.bijective_singularityFibre_chart (hY : IsQuasiSmoothStack Y)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
    (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
    (c : SmoothChartAt Y w) :
    Function.Bijective fun A : singularityFibre Y w ev => (onCharts A).1 c :=
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  (Prestack.bijective_singularityFibre_chart hT hft hY.isQuasiSmoothAlgebra ev c).comp
    (bijective_onCharts hT hft hY.isQuasiSmoothAlgebra ⟨c⟩)

end DerivedGeometry.Prestack

end

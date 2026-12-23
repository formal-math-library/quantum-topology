import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.OfBundle
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundleHom
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.PointClass
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint

/-!
# The class on the charts of a line bundle on `X × Spec R`

For a curve with two charts a line bundle on `X × Spec R` has a class among the bundles on the
charts over `R`; this classifies line bundles on `X × Spec R` up to isomorphism.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCover.bundleClass`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.bundleClass_eq_iff`, `bundleClass_surjective`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {R : Type u} [CommRing R] [Algebra k R]

/-- The class on the two charts of a line bundle on `X × Spec R`. -/
def bundleClass (L : (X ⊗ specOver k R).left.LineBundle) : C.toTwoChartCurve.BundleClass R :=
  TwoChartCurve.BundleClass.mk ((C.model R).toBundle L.1 L.2)

/-- Line bundles have the same class exactly when they are isomorphic. -/
theorem bundleClass_eq_iff (L L' : (X ⊗ specOver k R).left.LineBundle) :
    C.bundleClass L = C.bundleClass L' ↔ Nonempty (L.1 ≅ L'.1) := by
  rw [bundleClass, bundleClass, TwoChartCurve.BundleClass.mk_eq_mk_iff,
    (C.model R).nonempty_iso_iff L.2 L'.2]
  refine ⟨fun ⟨e⟩ ↦ ⟨e.toHom, e.equiv₀.bijective, e.equiv₁.bijective, e.equiv.bijective⟩,
    fun ⟨φ, h₀, h₁, h⟩ ↦ ⟨φ.toIso h₀ h₁ h⟩⟩

/-- Every class is that of a line bundle. -/
theorem bundleClass_surjective :
    Function.Surjective (C.bundleClass : (X ⊗ specOver k R).left.LineBundle → _) := fun a ↦ by
  obtain ⟨B, rfl⟩ := TwoChartCurve.BundleClass.mk_surjective a
  obtain ⟨L, hL, ⟨e⟩⟩ := (C.model R).exists_toBundle_iso B
  exact ⟨⟨L, hL⟩, TwoChartCurve.BundleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩

end ClassicalLanglands.Picard.TwoChartCover

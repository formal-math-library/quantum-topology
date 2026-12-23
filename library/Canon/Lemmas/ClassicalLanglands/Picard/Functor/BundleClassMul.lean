import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundleTensor
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassOf

/-!
# Classes on the charts of tensor products

The class on the charts of a line bundle on `X × Spec R` is multiplicative and sends the
structure sheaf to `1`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.bundleClass_tensorObj`, `bundleClass_unit`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open MonoidalCategory

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {R : Type u} [CommRing R] [Algebra k R]

/-- The class of a tensor product is the product of the classes. -/
theorem bundleClass_tensorObj (L L' : (X ⊗ specOver k R).left.LineBundle)
    (h : (Scheme.Modules.tensorObj L.1 L'.1).IsInvertible) :
    C.bundleClass ⟨_, h⟩ = C.bundleClass L * C.bundleClass L' := by
  obtain ⟨e⟩ := (C.model R).nonempty_toBundle_tensor_iso L.2 L'.2 h
  exact (TwoChartCurve.BundleClass.mk_eq_mk_iff.2 ⟨e.symm⟩).trans
    (TwoChartCurve.BundleClass.mk_tensor _ _)

/-- The class of the structure sheaf is `1`. -/
theorem bundleClass_unit
    (h : Scheme.Modules.IsInvertible
      (SheafOfModules.unit (X ⊗ specOver k R).left.ringCatSheaf :
        (X ⊗ specOver k R).left.Modules)) :
    C.bundleClass ⟨_, h⟩ = 1 := by
  obtain ⟨e⟩ := (C.model R).nonempty_toBundle_unit_iso h
  exact (TwoChartCurve.BundleClass.mk_eq_mk_iff.2 ⟨e.symm⟩).trans
    TwoChartCurve.BundleClass.mk_trivial

end ClassicalLanglands.Picard.TwoChartCover

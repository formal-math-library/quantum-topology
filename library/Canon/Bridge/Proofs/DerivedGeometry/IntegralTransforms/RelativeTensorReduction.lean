import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.QCExteriorProduct
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.TraceAssembly
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Sheaves on fibre products from one universal exterior product

The constant paths are an equivalence on sheaves and exterior products are unique up to natural
equivalence, so the theorem on sheaves on a fibre product only asks that some exterior product
exhibits the relative tensor product (Ben-Zvi–Francis–Nadler, Theorem 4.7).

## Main results

* `DerivedGeometry.Prestack.qc_fibreProduct_relativeTensor_of_exists`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- The conclusion of the theorem on sheaves on a fibre product, from one exterior product that
exhibits the relative tensor product. -/
theorem qc_fibreProduct_relativeTensor_of_exists (f : X ⟶ Y) (g : Z ⟶ Y)
    (h : ∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement g)))
        (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
        (qcMonoidalPullback (pathReplacement.proj g))
        (qcMonoidalPullback (fibreProduct.fst f g))
        (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcProj Y)) P ∧
      IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g))) P) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
          (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (associativeMonoidal (qcProj Y)) P) ∧
      ∀ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
            (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
            (qcMonoidalPullback (pathReplacement.proj g))
            (qcMonoidalPullback (fibreProduct.fst f g))
            (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
            (associativeMonoidal (qcProj Y)) P →
          IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
              (qcMonoidalPullback (pathReplacement.proj g))) P := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  obtain ⟨P₀, hP₀, hR₀⟩ := h
  exact ⟨⟨pathReplacement.incl_proj g, isEquivalence_qcMonoidalPullback_incl g⟩, ⟨P₀, hP₀⟩,
    fun P hP => hR₀.of_areNaturallyEquivalent
      (areNaturallyEquivalent_of_isExteriorProduct hq f g hP₀ hP)⟩

end DerivedGeometry.Prestack

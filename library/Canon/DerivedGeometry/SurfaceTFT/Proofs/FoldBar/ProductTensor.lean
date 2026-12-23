import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectStackInputs
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.RelativeTensorAssembly
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SquareBaseChange
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.StatementsAssembly
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Trace
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ExteriorTransport

/-!
# Sheaves on a stack that is a fibre product

If two maps out of a prestack `Z` to perfect stacks `A` and `B` over a perfect stack `S` show it as
the fibre product up to equivalence, the exterior product of the two pullbacks exhibits sheaves on
`Z` as the tensor product of those on `A` and on `B` over those on `S`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_isExteriorProduct_isStableRelativeTensor`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {A B S Z : Prestack k}

/-- Monoidal pullback along a map that is an equivalence of prestacks is an equivalence on
sheaves. -/
theorem isEquivalence_fibreMap_qcMonoidalPullback_of_isEquivalenceOver {U V : Prestack k}
    (e : U ⟶ V) (he : InfinityCat.IsEquivalenceOver U.obj.hom V.obj.hom e.hom.left) :
    InfinityCat.IsEquivalence
      (fibreMap (qcMonoidalPullback e) (qcMonoidalPullback_proj e) (NDelta.corolla 1)) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := animatedAlgebras.quasicategory k
  have := hq.1.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : InnerFibration (qcProj U) := innerFibration_familiesProj inferInstance
  have : InnerFibration (qcProj V) := innerFibration_familiesProj inferInstance
  have := quasicategory_nDelta_one.{u + 1}
  exact isEquivalence_fibreMap_qcMonoidalPullback hq e
    ((isEquivalence_qcPullback_of_fibrewise e fun a => he.isWeakEquivalence_onFibre (SSet.const a))
      |>.2.isEquivalence_baseChange (IsPullback.of_hasPullback _ _)
        (IsPullback.of_hasPullback _ _) (Limits.pullback.lift_fst _ _ _)
        (qcMonoidalPullback_proj _))

variable (hA : IsPerfectQC A) (hB : IsPerfectQC B) (hS : IsPerfectQC S) {a : A ⟶ S} {b : B ⟶ S}
  {fa : Z ⟶ A} {fb : Z ⟶ B} (h : fa ≫ a = fb ≫ b)
  (he : InfinityCat.IsEquivalenceOver Z.obj.hom (fibreProduct a b).obj.hom
    (fibreProduct.lift fa fb h).hom.left)

include hA hB hS he in
/-- **Sheaves on a stack that is a fibre product are the relative tensor product**, by the exterior
product of the pullbacks along the two maps out of it. -/
theorem exists_isExteriorProduct_isStableRelativeTensor :
    ∃ P, IsExteriorProduct (associativeMonoidal (qcProj A)) (associativeMonoidal (qcProj B))
        (associativeMonoidal (qcProj Z)) (qcMonoidalPullback a) (qcMonoidalPullback b)
        (qcMonoidalPullback fa) (qcMonoidalPullback fb) (associativeMonoidal (qcProj S)) P ∧
      IsStableRelativeTensor.{u} (associativeMonoidal (qcProj S))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj A)) (qcMonoidalPullback a))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj B)) (qcMonoidalPullback b))
        P := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hm : ∀ Y : Prestack k, IsDeltaMonoidal 1 (associativeMonoidal (qcProj Y)) := fun Y =>
    have := isSymmetricMonoidal_qcProj hq Y
    isDeltaMonoidal_associativeMonoidal _
  have hf {U V : Prestack k} (g : U ⟶ V) := isMonoidalFunctor_qcMonoidalPullback hq g
  obtain ⟨G, ⟨adj⟩, hG, hdet⟩ := exists_qcPushforward_detection hq hA hS a b
  obtain ⟨⟨-, hincl⟩, ⟨P₀, hP₀⟩, hR⟩ := qc_fibreProduct_relativeTensor_of hq
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj a b hA hS hB
    adj hG hdet (isExchangeEquivalence_qc_fst hq hS hB a b)
  obtain ⟨P, hP⟩ := IsExteriorProduct.exists_exteriorProduct (hm Z) (hf a) (hf b) (hf fa) (hf fb)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, h])
  refine ⟨P, hP, isStableRelativeTensor_of_equivalences (hm S) (hm A) (hm _) (hm B) (hm _) (hm Z)
    (hf (pathReplacement.incl b)) ?_ ?_ (hf (fibreProduct.lift fa fb h))
    (isEquivalence_fibreMap_qcMonoidalPullback_of_isEquivalenceOver _ he) hP₀ (hR P₀ hP₀) ?_ ?_ hP⟩
  · rw [← qcMonoidalPullback_comp, pathReplacement.incl_proj]
  · exact isEquivalence_fibreMap_qcMonoidalPullback hq _ hincl
  · rw [← qcMonoidalPullback_comp, fibreProduct.lift_fst]
  · rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.lift_comp_toPathReplacement]

end FieldTheoryResults.SurfaceTFT

end

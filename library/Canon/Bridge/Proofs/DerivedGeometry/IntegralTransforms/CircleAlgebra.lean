import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.ClassifyingAlgebra
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.BaseChangeColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.InfinityCat.CommutativeModules.Restriction
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# The algebra of sheaves under the algebra of the base

For a map `g : Y ⟶ S` of prestacks with `Y` perfect and an algebra `A` classifying the sheaves on
`S`, the sheaves on `Y` are classified by an algebra under `A`, by a map with pullback along `g`
for underlying functor, along which modules restrict.  The same algebra, map and restriction serve
for every prestack equivalent to `Y` compatibly with the pullbacks to it; with `Y` the loop stack
this gives the linear infinity-category at the circle (Ben-Zvi, Francis and Nadler, Section 6.2).

## Main results

* `DerivedGeometry.Prestack.exists_algebraUnder_qc`
* `DerivedGeometry.Prestack.algebraUnder_qc_of_isEquivalenceOver`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {S Y : Prestack k}
  {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
    SSet.{u + 2}) _⦋0⦌}
  {c : catElements (PrLTensor.algebraDiagram A) ⟶ (QCTensor S : SSet.{u + 1})}

/-- **Sheaves on a perfect stack over `S` are classified by an algebra under that of `S`**, by a
map with pullback for underlying functor, and modules restrict along it. -/
theorem exists_algebraUnder_qc
    (hedge : ∀ {A A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
          SSet.{u + 2}) _⦋0⦌} {X X' : SSet.{u + 1}} {q : X ⟶ NFin.{u + 1}}
        {q' : X' ⟶ NFin.{u + 1}} {c : catElements (PrLTensor.algebraDiagram A) ⟶ X}
        {c' : catElements (PrLTensor.algebraDiagram A') ⟶ X'} (g : X ⟶ X')
        (hg : IsSymMonFunctor q q' g),
        IsClassifyingEquivalence (PrLTensor.algebraDiagram A) q c →
        IsClassifyingEquivalence (PrLTensor.algebraDiagram A') q' c' →
        SSet.PreservesSmallColimits.{u} (fibreMap g hg.1 (NFin.pt.{u + 1} 1)) →
        ∃ h : SSet.Edge A A', AreNaturallyEquivalentOver q'
          (PrLTensor.algebraFunctor h ≫ PrLTensor.regularComparison A' c')
          (PrLTensor.regularComparison A c ≫ g))
    (hc : IsClassifyingEquivalence (PrLTensor.algebraDiagram A) (qcProj S) c)
    (g : Y ⟶ S) (hY : IsPerfectQC Y) :
    ∃ (A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
          SSet.{u + 2}) _⦋0⦌)
      (c' : catElements (PrLTensor.algebraDiagram A') ⟶ (QCTensor Y : SSet.{u + 1}))
      (h : SSet.Edge A A')
      (R : (InfinityCat.underlying (commutativeModulesOver.proj
            PrLTensor.proj.{u, u + 1} A') : SSet.{u + 2}) ⟶
          InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram A') (qcProj Y) c' ∧
        AreNaturallyEquivalentOver (qcProj Y)
          (PrLTensor.algebraFunctor h ≫ PrLTensor.regularComparison A' c')
          (PrLTensor.regularComparison A c ≫ qcPullback g) ∧
        IsModuleRestriction PrLTensor.proj.{u, u + 1} h R := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  obtain ⟨A', c', hc'⟩ := exists_classifyingAlgebra_qc hq
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj hY.compact.1
  obtain ⟨h, hh⟩ := hedge (qcPullback g) (isSymMonFunctor_qcPullback hq g) hc hc'
    (preservesSmallColimits_qcPullback_of_commRing g)
  obtain ⟨R, hR⟩ := commutativeModules.exists_isModuleRestriction h
  exact ⟨A', c', h, R, hc', hh, hR⟩

/-- An algebra under that of `S` for the sheaves on `Y`, by a map with pullback along `g` for
underlying functor, is one for every prestack equivalent to `Y`, compatibly with the pullbacks
from `S`. -/
theorem algebraUnder_qc_of_isEquivalenceOver {Y' : Prestack k} {g : Y ⟶ S} {g' : Y' ⟶ S}
    (e : Y' ⟶ Y) (he : IsEquivalenceOver Y'.obj.hom Y.obj.hom e.hom.left)
    (hg : AreNaturallyEquivalentOver (qcProj Y') (qcPullback g ≫ qcPullback e) (qcPullback g'))
    {A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌}
    {c' : catElements (PrLTensor.algebraDiagram A') ⟶ (QCTensor Y : SSet.{u + 1})}
    {h : SSet.Edge A A'}
    (hc' : IsClassifyingEquivalence (PrLTensor.algebraDiagram A') (qcProj Y) c')
    (hh : AreNaturallyEquivalentOver (qcProj Y)
      (PrLTensor.algebraFunctor h ≫ PrLTensor.regularComparison A' c')
      (PrLTensor.regularComparison A c ≫ qcPullback g)) :
    IsClassifyingEquivalence (PrLTensor.algebraDiagram A') (qcProj Y') (c' ≫ qcPullback e) ∧
      AreNaturallyEquivalentOver (qcProj Y')
        (PrLTensor.algebraFunctor h ≫ PrLTensor.regularComparison A' (c' ≫ qcPullback e))
        (PrLTensor.regularComparison A c ≫ qcPullback g') := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := animatedAlgebras.quasicategory k
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have hY' := (isSymmetricMonoidal_qcProj hq Y').isCoCartesianFibration
  have := hY'.1
  have he' := (isEquivalence_qcPullback_of_fibrewise e
    fun a => he.isWeakEquivalence_onFibre (SSet.const a)).2
  refine ⟨⟨hY', CatTransfer.isEquivalenceOver_comp (isCoCartesianFibration_catElementsProj _)
    hY' hc'.2 he'⟩, ?_⟩
  have h₁ :=
    CatTransfer.areNaturallyEquivalentOver_comp_right (qcPullback e) (qcPullback_proj e) hh
  simp only [PrLTensor.regularComparison, Category.assoc] at h₁ ⊢
  exact CatTransfer.areNaturallyEquivalentOver_trans hY' h₁
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ hg)

end DerivedGeometry.Prestack

import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ClassifyingAlgebra

/-!
# Quasi-coherent sheaves as an algebra among presentable infinity-categories

The symmetric monoidal infinity-category of quasi-coherent sheaves on a prestack, when it is
compactly generated, is classified by a commutative algebra among presentable infinity-categories.

See more: D. Ben-Zvi, J. Francis, D. Nadler, J. Amer. Math. Soc. 23 (2010),
Section 4.1; Lurie, *Higher algebra*, Remark 4.8.1.9.

## Main results

* `DerivedGeometry.Prestack.exists_classifyingAlgebra_qc`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

open InfinityCat

variable {k : Type u} [CommRing k]

/-- **Sheaves on a prestack are classified by an algebra among presentable infinity-categories**
when they are compactly generated. -/
theorem exists_classifyingAlgebra_qc (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
          (familyFibreProj (simplicialModuleFamilyProj k) A))
    {Y : Prestack k} (hY : InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1})) :
    ∃ (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
          SSet.{u + 2}) _⦋0⦌)
      (c : catElements (PrLTensor.algebraDiagram A) ⟶ (QCTensor Y : SSet.{u + 1})),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram A) (qcProj Y) c :=
  (qcMonoidal hq Y).exists_classifyingAlgebra
    (isPresentablySymmetricMonoidal_qc hq hmod hY)

end DerivedGeometry.Prestack

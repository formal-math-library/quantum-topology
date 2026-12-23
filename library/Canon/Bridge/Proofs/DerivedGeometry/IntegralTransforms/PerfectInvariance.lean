import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectFibreProduct
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.EquivalenceInvariance
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Perfection is invariant under equivalences of prestacks

A map of prestacks that is an equivalence over animated algebras identifies the quasi-coherent
sheaves and the diagonals, so one of them is a perfect stack exactly when the other is.

## Main results

* `DerivedGeometry.Prestack.IsPerfectQC.of_isEquivalenceOver`: the source of an equivalence.
* `DerivedGeometry.Prestack.IsPerfectQC.iff_of_isEquivalenceOver`: the invariance.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]
  (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  {W A : Prestack k}

include hmod in
/-- The source of an equivalence over animated algebras to a perfect stack is perfect. -/
theorem IsPerfectQC.of_isEquivalenceOver (e : W ⟶ A)
    (he : IsEquivalenceOver W.obj.hom A.obj.hom e.hom.left) (hA : IsPerfectQC A) :
    IsPerfectQC W := by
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
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  have : Quasicategory A.obj.left := quasicategory_of_leftFibrations A.property
  refine isPerfectQC_iff.2 ⟨HasAffineDiagonal.of_isEquivalence W.property A.property
    (Over.w e.hom) he.isEquivalence hA.1, ?_⟩
  exact qc_perfect_of_isEquivalence hq (preservesColimitsInEachVariable_qc hq hmod) e hA.compact
    (isEquivalence_underlyingMap_qcPullback e fun a => he.isWeakEquivalence_onFibre (SSet.const a))

include hmod in
/-- **Perfection is invariant under equivalences over animated algebras.** -/
theorem IsPerfectQC.iff_of_isEquivalenceOver (e : W ⟶ A)
    (he : IsEquivalenceOver W.obj.hom A.obj.hom e.hom.left) : IsPerfectQC W ↔ IsPerfectQC A := by
  refine ⟨fun hW => ?_, IsPerfectQC.of_isEquivalenceOver hmod e he⟩
  have := animatedAlgebras.quasicategory k
  obtain ⟨h, g, hg, h₁, h₂⟩ := he
  exact IsPerfectQC.of_isEquivalenceOver hmod (ObjectProperty.homMk (Over.homMk g hg))
    ⟨hg, e.hom.left, h,
      CatTransfer.areNaturallyEquivalentOver_symm
        (SSet.leftFibrations.isCoCartesianFibration A.property) h₂,
      CatTransfer.areNaturallyEquivalentOver_symm
        (SSet.leftFibrations.isCoCartesianFibration W.property) h₁⟩ hW

end DerivedGeometry.Prestack

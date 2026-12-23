import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.MonoidalOfAlgebra
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.SpectraPair
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnitTensor
import Canon.InfinityCat.SpectrumModules.Statements
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebraExistence

/-!
# Stable presentable infinity-categories as modules over spectra, from the stability of spectra

The sphere spectrum is an idempotent object of presentable infinity-categories, so its algebra
structures form a contractible space, each gives spectra a presentably symmetric monoidal
structure, and its modules are the local objects, which are the stable categories.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.18.

## Main results

* `InfinityCat.PrLTensor.isSymmetricMonoidal_proj_univ`
* `InfinityCat.stablePresentableCategories_spectrumModules_of_isStableCategory`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

open InfinityFoundations (spectra omegaInfinity)

/-- Presentable infinity-categories form a symmetric monoidal infinity-category. -/
theorem PrLTensor.isSymmetricMonoidal_proj_univ :
    IsSymmetricMonoidal PrLTensor.proj.{w, w + 1} :=
  PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{w, w + 1} hasUniversalObject.{w}

/-- The classification of stable presentable infinity-categories as modules over spectra, given
that spectra are stable. -/
theorem stablePresentableCategories_spectrumModules_of_isStableCategory
    (hst : SSet.IsStableCategory spectra.{w}) :
    ∃ (_ : SSet.Quasicategory spectra.{w}) (hSp : IsPresentable.{w} spectra.{w}),
      (∃ L, IsLeftAdjoint L omegaInfinity.{w}) ∧
      ∀ L, IsLeftAdjoint L omegaInfinity.{w} →
        SSet.PreservesSmallColimits.{w} L ∧
        IsIdempotentPresentable.{w} spectra.{w}
          (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}) ∧
        (∃ (D : SymmetricMonoidalInfinityCategory.{w + 1})
          (e : (underlying D.proj : SSet.{w + 1}) ⟶ spectra.{w})
          (x : (underlying D.proj : SSet.{w + 1}) _⦋0⦌),
          IsEquivalence e ∧ D.IsPresentablySymmetricMonoidal.{w} ∧ D.IsUnitObject x ∧
            SSet.VertexIso _ (e.app (op ⦋0⦌) x)
              (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) ∧
        SSet.IsContractible (algebrasWithUnit PrLTensor.proj.{w, w + 1}
          (PrLTensor.objectOperation hSp (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}))) ∧
        ∀ A : (operadAlgebras (𝟙 NFin.{w + 2}) PrLTensor.proj.{w, w + 1} :
            SSet.{w + 2}) _⦋0⦌,
          HasUnit PrLTensor.proj.{w, w + 1} A
            (PrLTensor.objectOperation hSp (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) →
          IsFullyFaithful (moduleForget PrLTensor.proj.{w, w + 1} A) ∧
            ∀ (C : SSet.{w + 1}) [C.Quasicategory] (hC : IsPresentable.{w} C),
              PrLTensor.underlyingObject hC ∈
                  (essentialImage (moduleForget PrLTensor.proj.{w, w + 1} A)).obj (op ⦋0⦌) ↔
                SSet.IsStableCategory C := by
  obtain ⟨hQ, hSp, hexL⟩ :=
    InfinityFoundations.exists_isPresentable_spectra_and_isLeftAdjoint.{w}
  have hB : HasUniversalBilinearMaps.{w, w + 1} := hasUniversalBilinearMaps.{w, w + 1}
  have hM := PrLTensor.isSymmetricMonoidal_proj_univ.{w}
  refine ⟨hQ, hSp, hexL, fun L hL => ?_⟩
  obtain ⟨hLc, hidem, hlocal⟩ := spectraPair hB hSp hst
    (fun L hL D _ hD hD' => InfinityFoundations.isEquivalence_evalAt_spectra hL D hD hD') L hL
  let S := L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}
  let M := PrLTensor.symmetricMonoidal hM
  have hidemObj : MonoidalCategory.IsIdempotentObject
      (Operators.nullaryUnitHom M (PrLTensor.objectOperation hSp S)) := by
    obtain ⟨T, b, hb⟩ := hB ⟨spectra.{w}, hQ, hSp⟩ ⟨spectra.{w}, hQ, hSp⟩
    have hP := isPresentableTensorProduct_of_universal T b hb
    exact PrLTensor.isIdempotentObject_nullaryUnitHom hM hSp S T.isPresentable b hP.2.1 hb
      (hidem.2.2 T.carrier b hP).1
  have hcontr := Operators.isContractible_algebrasWithUnit_of_idempotent hidemObj
  refine ⟨hLc, hidem, ?_, hcontr, fun A hA => ?_⟩
  · have : InnerFibration (Operators.projNerve M) := hM.isCoCartesianFibration.1
    have : Quasicategory (nullaryOperations PrLTensor.proj.{w, w + 1} : SSet.{w + 2}) :=
      quasicategory_fibre ((ihom (Δ[1] : SSet.{w + 2})).map M.proj) _
    obtain ⟨A, hA⟩ := exists_algebra_of_isContractible _ hcontr
    exact PrLTensor.exists_symmetricMonoidal_of_algebra hSp S A hA
  · obtain ⟨hff, himage⟩ :=
      Operators.isFullyFaithful_moduleForget_of_vertexIso (C := M) hidemObj hA
    refine ⟨hff, fun C _ hC => (himage (PrLTensor.underlyingObject hC)).trans ?_⟩
    obtain ⟨T, b, hb⟩ := hB ⟨spectra.{w}, hQ, hSp⟩ ⟨C, inferInstance, hC⟩
    have hP := isPresentableTensorProduct_of_universal T b hb
    exact (PrLTensor.isIso_nullaryUnitHom_whiskerRight_iff hM hSp hC T.isPresentable S b hP.2.1
      hb).trans (hlocal C T.carrier hC b hP).symm

end InfinityCat

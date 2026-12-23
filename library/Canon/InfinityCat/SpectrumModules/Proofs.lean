import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.Assembly
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraStable
import Canon.InfinityCat.SpectrumModules.Statements

/-!
# Stable presentable infinity-categories are modules over spectra: proof

## Main results

* `InfinityCat.stablePresentableCategories_spectrumModules_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

open InfinityFoundations (spectra omegaInfinity)

/-- Stable presentable infinity-categories are the modules over spectra.

Route: Higher algebra, proof of Proposition 4.8.2.18.  Propositions 4.8.2.4 and 4.8.2.10 together
are `InfinityCat.Operators.isFullyFaithful_moduleForget_of_vertexIso` (forgetting the action of an
idempotent algebra is fully faithful, onto the local objects), and Proposition 4.8.2.9 is
`InfinityCat.Operators.isContractible_algebrasWithUnit_of_idempotent`; both are applied through
`InfinityCat.PrLTensor.isIdempotentObject_nullaryUnitHom` and
`InfinityCat.PrLTensor.isIso_nullaryUnitHom_whiskerRight_iff`.  Corollary 1.4.4.5 is used for
spaces alone, where it is Corollary 1.4.4.6, `InfinityFoundations.isEquivalence_evalAt_spectra`,
and the stability of spectra is `InfinityFoundations.isStableCategory_spectra`.  Departure from
Example 4.8.1.23: the product with spectra is never identified with spectrum objects; it is stable
by `InfinityCat.isStableCategory_of_suspension`, and a category is stable exactly when tensoring
with the sphere is an equivalence by
`InfinityCat.isStableCategory_iff_isEquivalence_lift_const_comp`, which `InfinityCat.spectraPair`
gathers for spectra.  Corollary 4.8.2.19 is
`InfinityCat.PrLTensor.exists_symmetricMonoidal_of_algebra`. -/
theorem stablePresentableCategories_spectrumModules_proved :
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
                SSet.IsStableCategory C :=
  stablePresentableCategories_spectrumModules_of_isStableCategory
    InfinityFoundations.isStableCategory_spectra

end InfinityCat

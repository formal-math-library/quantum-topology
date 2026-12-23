import Canon.LanglandsStatement.RankOne.Statements
import Canon.Lemmas.LanglandsStatement.RankOne.GivenByKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ModelsAssembly
import Canon.Lemmas.StatementNotions.RankOneTransform.PicardMaps

/-!
# The Fourier transform in rank one, proved

The statement follows from the models of the local systems of rank one rigidified at a rational
point: the stack of the universal extension of the Jacobian and a derived point.  The lemmas
that only this proof needs stand under `Canon/Lemmas/SatakeTheory/RankOne`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Laumon,
*Transformation de Fourier généralisée*, §2, §3 and §6.

## Main results

* `LanglandsStatement.fourierTransform_rankOne_proved`
-/

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands

set_option maxHeartbeats 1000000 in
/-- **Crystals on the Picard stack**, proved.

Route: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, 1.5.2, quotes the
equivalence as known; it is assembled from Laumon, Transformation de Fourier généralisée, Theorem
3.2.1, through `SatakeTheory.RankOne.LanglandsSpectral.RK1.fourierTransform_rankOne_of_parts` and
`SatakeTheory.RankOne.LanglandsSpectral.RK1.fourierTransform_rankOne_of_models`.  A functor with a
Poincaré bundle as its kernel is compared with the value of an integral transform at this bundle
(`DerivedGeometry.Prestack.isTransformBy_of_isIntegralTransform`,
`DerivedGeometry.Prestack.IsTransformBy.areNaturallyEquivalent`).  At a rational point of the
curve the local systems are the product of `pt/𝔾ₘ`, the universal extension `W` of the dual Jacobian
and the self-intersection `O` of a point of the affine line
(`SatakeTheory.RankOne.LanglandsSpectral.exists_localSystems_model`,
`SatakeTheory.RankOne.LanglandsSpectral.exists_universalExtension_curve`,
`SatakeTheory.RankOne.LanglandsSpectral.exists_moduliModel`,
`SatakeTheory.RankOne.LanglandsSpectral.exists_deformationModel`), the deformations in positive
degrees being linear (`SatakeTheory.RankOne.LanglandsSpectral.exists_rankOne_shift`,
`SatakeTheory.RankOne.LanglandsSpectral.positiveComponents_of_linearComponents`) and `O` being mapped
by a non-zero class of degree two
(`SatakeTheory.RankOne.LanglandsSpectral.RK1.exists_derivedPointModels`).  This gives a perfect stack
(`SatakeTheory.RankOne.LanglandsSpectral.RK1.isPerfectArtinStack_localSystems_of_split`) and a
Poincaré bundle, the product of bundles on the factors
(`SatakeTheory.RankOne.LanglandsSpectral.exists_hasPoincareLaws_of_product`).  The weights of `pt/𝔾ₘ`
split the sheaves on the local systems by the degrees of the Picard stack
(`SatakeTheory.RankOne.LanglandsSpectral.RK1.isEquivalence_fourierTransform_of_degreeParts`,
`SatakeTheory.RankOne.LanglandsSpectral.RK1.exists_weight_shape_degreePiece`).  In degree `d` the
atlas is the translate of that of degree zero
(`SatakeTheory.RankOne.LanglandsSpectral.RK1.IsUniversal.exists_atlasTranslation`), which is additive
(`SatakeTheory.RankOne.LanglandsSpectral.RK1.pullbackClass_degreeAtlas_mul`), the kernel restricts on
the universal extension to Laumon's or to its inverse
(`SatakeTheory.RankOne.LanglandsSpectral.RankOne.pullbackClass_reductionPair_eq_poincare`), whose
transforms are equivalences
(`SatakeTheory.RankOne.LanglandsSpectral.RankOne.exists_lineClasses_isEquivalence_kernel`), and `O`
matches the `pt/𝔾ₘ` of the Picard stack
(`SatakeTheory.RankOne.LanglandsSpectral.RK1.isEquivalence_kernel_poincare`,
`SatakeTheory.RankOne.LanglandsSpectral.RK1.isEquivalence_kernel_component`).  The images of
skyscrapers are line bundles themselves and restrict to the local system of the point, not to its
inverse, so their shift is zero
(`SatakeTheory.RankOne.LanglandsStatement.fourierTransform_rankOne_of_inputs`).

Departures: no compact generators are matched; a component is compared by comonadic descent over the
sheaves on `W` (Lurie, Higher algebra, 4.7.3.5), the kernel being rigid along `O` by
multiplicativity (`SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint.exists_point_rigid`)
and non-split there by the class of the universal bundle on `O × X_dR`.  Every Poincaré bundle is
treated, none being assumed unique. -/
theorem fourierTransform_rankOne_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (_ : SatakeTheory.CanonicalSquareRoot X.hom) :
    (∃ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧
        ∃ L, Prestack.IsGeneratingLineBundle Z L) ∧
    ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
    ∀ L, Prestack.IsGeneratingLineBundle Z L →
      (∃ F, IsFourierTransform L (FurtherTheory.abelJacobi X) (FurtherTheory.picardTensor X) F) ∧
      ∀ F, IsFourierTransform L (FurtherTheory.abelJacobi X) (FurtherTheory.picardTensor X) F →
        ∃ hF : IsLinearFunctor (Prestack.pointMonoidal k)
            (Prestack.tensoredQCohAlgebra (localSystems X Z))
            (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F,
          InfinityCat.IsEquivalence hF.underlying ∧
          ∀ σ : Prestack.point k ⟶ localSystems X Z,
            (∃ s, Prestack.IsSkyscraper σ s) ∧
            ∀ s, Prestack.IsSkyscraper σ s →
              (∃ d, Prestack.IsImageOf F s d) ∧
              ∀ d, Prestack.IsImageOf F s d →
                ∃ (n : ℤ) (d' : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌),
                  InfinityCat.IsShift _ n d' d ∧ Prestack.IsLineBundle _ d' ∧
                  let r : (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌ :=
                    (Prestack.underlyingPullback
                      (ClassicalPrestack.deRhamMap (FurtherTheory.abelJacobi X))).app _ d'
                  Nonempty (hoObj r ≅ hoObj (bundleOfPoint L σ)) ∨
                    SatakeTheory.IsDualObject (Prestack.qcohProj (schemeDeRham X))
                      (bundleOfPoint L σ) r := by
  have := CurveBridge.isIntegral X.hom
  have hd : IsDiagonalMap (FurtherTheory.abelJacobi X) :=
    FurtherTheory.isAbelJacobiMap_abelJacobi X
  have hv : HasPointValues (FurtherTheory.abelJacobi X) := by
    obtain ⟨M, hM, e, i⟩ := hd
    exact IsAbelJacobiMap.hasPointValues ⟨⟨M, hM⟩, e, i⟩
  have hm : IsTensorMap (X := X) (FurtherTheory.picardTensor X) :=
    FurtherTheory.isTensorMap_picardTensor X
  obtain ⟨hZ, -, -, h⟩ :=
    SatakeTheory.RankOne.LanglandsSpectral.RK1.fourierTransform_rankOne_of_parts X
      fun Z ζ hζ p e hv _ hV _ hx hxB o =>
        SatakeTheory.RankOne.LanglandsSpectral.RK1.exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o
  refine ⟨hZ, fun Z η hη L hL => ?_⟩
  obtain ⟨⟨F₀, Φ, K₀, hΦ, hK₀, -⟩, hF⟩ :=
    h Z η hη L hL _ hv _ hm.hasTensorValues
  have hΦK := Prestack.isTransformBy_of_isIntegralTransform hΦ
  refine ⟨⟨_, η, _, hη,
    ⟨⟨ℤ, inferInstance, inferInstance, inferInstance, η, hη⟩, hL, hd, hm, hK₀⟩, hΦK K₀⟩,
    fun F ⟨_, P, _, hP, hFP⟩ => ?_⟩
  -- the value at `P` of the transform is equivalent to `F` on sheaves
  obtain ⟨K, rfl⟩ := Prestack.surjective_associativeUnderlying _ P
  obtain ⟨hlin', he, hsky⟩ := hF _ ⟨Φ, K, hΦ, hP.2.2.2.2, rfl⟩
  obtain ⟨hlin, -⟩ := id hFP
  have e := (hΦK K).areNaturallyEquivalent hlin' hlin hFP
  refine ⟨hlin, he.of_areNaturallyEquivalent e, fun σ => ⟨(hsky σ).1, fun s hs =>
    ⟨((hsky σ).2 s hs).1.imp fun _ => Prestack.isImageOf_of_areNaturallyEquivalent hlin' hlin e,
      fun d hd => ?_⟩⟩⟩
  obtain ⟨hl, hr⟩ := ((hsky σ).2 s hs).2 d (Prestack.isImageOf_of_areNaturallyEquivalent hlin hlin'
    (hFP.areNaturallyEquivalent hlin hlin' (hΦK K)) hd)
  exact ⟨0, d, ⟨Iso.refl _⟩, hl, Or.inl hr⟩

end LanglandsStatement

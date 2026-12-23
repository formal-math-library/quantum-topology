import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.QCNaturality
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionTransfer
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.RelativeTensorReduction
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.TransformEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.TransformExists
import Canon.DerivedGeometry.DerivedStack

/-!
# Integral kernels as linear functors, assembled

For maps `f : X ⟶ Y` and `g : X' ⟶ Y` of perfect stacks over a commutative ring, integral kernels
are the linear functors, naturally in `X'`, provided that tensor products of modules preserve
small colimits, that on the fibre product with the replacement pushforward preserves small
colimits and exterior products detect zero sheaves, and that base change holds (Ben-Zvi, Francis
and Nadler, Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.qc_fibreProduct_linearFunctors_of`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  {X X' Y : Prestack k} (f : X ⟶ Y) (g : X' ⟶ Y)

open CartesianMonoidalCategory (fst) in
open leftModuleOfFunctor in
include hq hmod in
/-- **Integral kernels are linear functors, naturally**, given pushforward and detection on the
fibre product with the replacement and base change. -/
theorem qc_fibreProduct_linearFunctors_of (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hX' : IsPerfectQC X')
    {G : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
      (fibreProduct.fst (pathReplacement.proj g) f))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W) →
      (∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W) →
      ∀ W, (∀ i j, Subsingleton
        ((colourMap (C := qcMonoidal hq (pathReplacement g))
            (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.fst (pathReplacement.proj g) f))).obj (m i) ⊗
          (colourMap (C := qcMonoidal hq X)
            (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.snd (pathReplacement.proj g) f))).obj (n j) ⟶ W)) →
          Limits.IsZero W)
    (hbc : ∀ {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
      (adjf : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
      {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g))}
      (adjc : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc),
      IsExchangeEquivalence adjf adjc
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)))
        (fst _ Δ[1] ≫ (underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
          underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g))).hom))
    (hBC : ∀ (X'' : Prestack k) (g' : X'' ⟶ Y) (v : X'' ⟶ X') (h : v ≫ g = g'),
      IsDerivedStack X''.obj ∧ IsPerfectQC X'' →
      ∀ c e, IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (qcMonoidalPullback_proj _) c e →
        IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
          (qcMonoidalPullback_proj _)
          ((qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)).app _ c)
          ((qcMonoidalPullback (fibreProduct.mapRight f v h)).app _ e)) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
          (associativeMonoidal (qcProj X))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (qcMonoidalPullback_proj _) Φ) ∧
      ∀ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (qcMonoidalPullback_proj _) Φ →
        InfinityCat.IsEquivalence Φ ∧
          ∀ (X'' : Prestack k) (g' : X'' ⟶ Y) (v : X'' ⟶ X') (h : v ≫ g = g'),
            IsDerivedStack X''.obj ∧ IsPerfectQC X'' →
            ∀ Φ', IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
                (associativeMonoidal (qcProj X))
              (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g'))
              (qcMonoidalPullback (fibreProduct.fst f g'))
              (qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
              (qcMonoidalPullback_proj _) Φ' →
              ∃ (S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
                    (qcMonoidalPullback (pathReplacement.proj g)) ⟶
                  leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g')))
                    (qcMonoidalPullback (pathReplacement.proj g')))
                (κ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) :
                    SSet.{u + 1}) ⟶
                  (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g'))) :
                    SSet.{u + 1})),
                IsInducedModuleMap _ _ _ _
                    (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S ∧
                  κ ≫ Subcomplex.ι _ =
                    Subcomplex.ι _ ≫ qcMonoidalPullback (fibreProduct.mapRight f v h) ∧
                  CommutesWithPostcomposition S κ Φ Φ' := by
  have hT' := preservesColimitsInEachVariable_qc hq hmod
  have hU := isPerfectQC_pathReplacement hq hT' g hX' hY.1
  have hT := isPerfectQC_fibreProduct_of_detection hq hT' f g hX hX' hY.1 adj hG hdet
  obtain ⟨Gf, adjf, hGf, -⟩ := exists_qcPushforward hq hmod f hX hY
  obtain ⟨Gc, adjc, hGc, hpf⟩ :=
    exists_qcPushforward hq hmod (fibreProduct.toPathReplacement f g) hT hU
  refine ⟨⟨pathReplacement.incl_proj g, ?_⟩,
    exists_isIntegralTransform_qc hq f g hmod hY hU hT, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · have := hq.1.1
    have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
      inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
    have := quasicategory_tensor
      (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
      (Y := InfinityCat.NFin.{u + 1})
    have : SSet.Quasicategory (simplicialModuleFamily k) :=
      quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
    exact isEquivalence_qcMonoidalPullback_incl g
  · exact isEquivalence_of_isIntegralTransform_qc hq f g hX hY
      (isPresentablySymmetricMonoidal_qc hq hmod hY.compact.1)
      (isPresentablySymmetricMonoidal_qc hq hmod hX.compact.1)
      (isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1)
      (isPresentablySymmetricMonoidal_qc hq hmod hT.compact.1) (qc_stable_cocomplete hq _).1
      (preservesSmallColimits_qcPullback_of_commRing _)
      (preservesSmallColimits_qcPullback_of_commRing _) adjf hGf adjc hGc hpf
      (fun {_} adjg {_} adjp h x =>
        isIso_exchangeMap_entryColours_qc hq f g adjf adjc (hbc adjf adjc) adjg adjp h x)
      (fun Z hZ => qc_isZero_of_exterior_products hq hT' f g hdet hX hU Z hZ) hΦ
  · exact fun X'' g' v h hX'' Φ' hΦ' => exists_commutesWithPostcomposition_pullback hq f v h
      (preservesSmallColimits_qcMonoidalPullback_of_commRing _) (hBC X'' g' v h hX'') hΦ hΦ'

end DerivedGeometry.Prestack

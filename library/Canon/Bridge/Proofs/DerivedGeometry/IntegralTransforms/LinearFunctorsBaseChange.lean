import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.LinearFunctorsReduction
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.MapRightValue
import Canon.DerivedGeometry.DerivedStack

/-!
# Integral kernels as linear functors, from pushforward, detection and base change

When for all perfect stacks over `Y` pushforward from fibre products with path replacements
preserves small colimits, exterior products detect zero sheaves and the strict squares over the
base satisfy base change, integral kernels on fibre products of perfect stacks are the linear
functors, naturally in the target factor (Ben-Zvi, Francis and Nadler, Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.qc_fibreProduct_linearFunctors_of_baseChange`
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
  (hpush : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y),
      ∃ (G : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
          underlyingQCat (qcMonoidal hq (pathReplacement g)))
        (_ : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.fst (pathReplacement.proj g) f))) G),
        SSet.PreservesSmallColimits.{u} G.hom)
  (hdet : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y) {ι κ : Type u}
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

variable (hbc : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y)
      {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
      (adjf : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
      {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g))}
      (adjc : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc),
      IsExchangeEquivalence adjf adjc
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)))
        (CartesianMonoidalCategory.fst _ Δ[1] ≫ (underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
          underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g))).hom))

include hq hmod hpush hdet hbc in
/-- **Integral kernels are linear functors, naturally**, given pushforward, detection and base
change for fibre products of perfect stacks. -/
theorem qc_fibreProduct_linearFunctors_of_baseChange {X Y X' : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hY : IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') (f : X ⟶ Y) (g : X' ⟶ Y) :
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
  obtain ⟨G, adj, hG⟩ := hpush hX hY hX' f g
  obtain ⟨hincl, hex, hall⟩ := qc_fibreProduct_linearFunctors_of hq hmod f g hX.2 hY.2 hX'.2 adj hG
    (hdet hX hY hX' f g) (hbc hX hY hX' f g) fun X'' g' v h hX'' _ _ he => by
      have hT := preservesColimitsInEachVariable_qc hq hmod
      obtain ⟨G', adj', hG'⟩ := hpush hX hY hX'' f g'
      exact isRightAdjointValue_qc_mapRight hq hmod f v h hX.2 hY.2
        (isPerfectQC_pathReplacement hq hT g hX'.2 hY.2.1)
        (isPerfectQC_fibreProduct_of_detection hq hT f g hX.2 hX'.2 hY.2.1 adj hG
          (hdet hX hY hX' f g))
        (isPerfectQC_pathReplacement hq hT g' hX''.2 hY.2.1)
        (isPerfectQC_fibreProduct_of_detection hq hT f g' hX.2 hX''.2 hY.2.1 adj' hG'
          (hdet hX hY hX'' f g'))
        (hdet hX hY hX' f g) (hbc hX hY hX' f g) (hbc hX hY hX'' f g') he
  exact ⟨hincl, hex, hall⟩

end DerivedGeometry.Prestack

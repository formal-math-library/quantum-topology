import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.RelativeTensorReduction
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.StableTensor
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionTransfer
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EntryExchange

/-!
# Sheaves on a fibre product of perfect stacks, assembled

For maps `f : X ⟶ Y` and `g : Z ⟶ Y` of perfect stacks over a commutative ring, sheaves on the
fibre product are the relative tensor product of those on `X` and on the path replacement of `g`,
provided that tensor products of modules preserve small colimits, that on the fibre product with
the replacement pushforward preserves small colimits and exterior products detect zero sheaves,
and that the strict square over `Y` satisfies base change (Ben-Zvi, Francis and Nadler,
Theorem 4.7).

## Main results

* `DerivedGeometry.Prestack.qc_fibreProduct_relativeTensor_of`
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

variable {X Y Z : Prestack k} (f : X ⟶ Y) (g : Z ⟶ Y)

open CartesianMonoidalCategory (fst) in
include hq hmod in
/-- **Sheaves on a fibre product of perfect stacks are the relative tensor product**, given
pushforward and detection on the fibre product with the replacement and base change. -/
theorem qc_fibreProduct_relativeTensor_of (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hZ : IsPerfectQC Z)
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
    (hbc : ∀ {Gp : underlyingQCat (qcMonoidal hq (pathReplacement g)) ⟶
        underlyingQCat (qcMonoidal hq Y)}
      (adjp : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))) Gp)
      {Gb : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq X)}
      (adjb : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))) Gb),
      IsExchangeEquivalence adjp adjb
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f))
        (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)))
        (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f) ≫
          underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).hom)) :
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
  have hT := preservesColimitsInEachVariable_qc hq hmod
  have hU := isPerfectQC_pathReplacement hq hT g hZ hY.1
  have hW := isPerfectQC_fibreProduct_of_detection hq hT f g hX hZ hY.1 adj hG hdet
  obtain ⟨P, hP⟩ := exists_isExteriorProduct_qc hq f g
  obtain ⟨Gp, adjp, -, -⟩ := exists_qcPushforward hq hmod (pathReplacement.proj g) hU hY
  obtain ⟨Gb, adjb, -, -⟩ := exists_qcPushforward hq hmod (fibreProduct.fst f g) hW hX
  exact qc_fibreProduct_relativeTensor_of_exists f g ⟨P, hP,
    isStableRelativeTensor_of_baseChange hq f g hmod hY hX hU hW
      (fun {_} adjg {_} adjD he => isIso_exchangeMap_entryColours_of_isExchangeEquivalence
        (A := qcMonoidal hq Y) (B := qcMonoidal hq (pathReplacement g)) (C := qcMonoidal hq X)
        (E := qcMonoidal hq (fibreProduct f g)) _ _
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) _
        (qcMonoidalPullback_proj (pathReplacement.proj g)) (qcMonoidalPullback_proj f)
        (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
        (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.toPathReplacement_proj])
        adjp adjb (hbc adjp adjb) adjg adjD he)
      (fun m n hm hn hmdet hndet W hW' =>
        qc_isZero_of_detection hq f g hdet m n hm hn hmdet hndet W hW') hP⟩

end DerivedGeometry.Prestack

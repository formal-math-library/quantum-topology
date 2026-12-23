import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EquivalenceOfPerfect
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfDualisables
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.BaseChangeColimits

/-!
# Existence of integral transforms of sheaves, over any commutative ring

For maps `f : X ⟶ Y` and `g : X' ⟶ Y` of prestacks, let `U` be the path replacement of `g`.
When `Y`, `U` and the fibre product are perfect, pushforward along the map to `U` preserves small
colimits and the tensor product of modules does so in each variable, so the integral transform
`K ↦ (M ↦ p₂_* (p₁^* M ⊗ K))` exists.

## Main results

* `DerivedGeometry.Prestack.exists_isIntegralTransform_qc`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X X' Y : Prestack k} (f : X ⟶ Y) (g : X' ⟶ Y)
  (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))

include hq hmod in
/-- **Integral transforms of sheaves on a fibre product of perfect stacks exist.** -/
theorem exists_isIntegralTransform_qc (hY : IsPerfectQC Y)
    (hU : IsPerfectQC (pathReplacement g)) (hT : IsPerfectQC (fibreProduct f g)) :
    ∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (qcMonoidalPullback_proj _) Φ := by
  have := isSymmetricMonoidal_qcProj hq X
  have := isSymmetricMonoidal_qcProj hq (pathReplacement g)
  have := isSymmetricMonoidal_qcProj hq (fibreProduct f g)
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal
    (qcProj (pathReplacement g))).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal
    (qcProj (fibreProduct f g))).isCoCartesianFibration.1
  have hU₀ : Quasicategory
      (deltaUnderlying 1 (associativeMonoidal (qcProj (pathReplacement g))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hT₀ : Quasicategory
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hUp := isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1
  have hTp := isPresentablySymmetricMonoidal_qc hq hmod hT.compact.1
  obtain ⟨Gc, adjc, hGc, -⟩ :=
    exists_qcPushforward hq hmod (fibreProduct.toPathReplacement f g) hT hU
  obtain ⟨⟨G, ⟨adj⟩, hG⟩, -⟩ := exists_rightAdjoint_fibreMap_corolla
    (C := qcMonoidal hq (pathReplacement g)) (D := qcMonoidal hq (fibreProduct f g))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    (qcMonoidalPullback_proj _) (Limits.pullback.lift_fst _ _ _) hUp.1.2 adjc hGc
  exact exists_isIntegralTransform_of_dualisables (A := qcMonoidal hq Y)
    (C := qcMonoidal hq (pathReplacement g)) (E := qcMonoidal hq (fibreProduct f g))
    hY.compact.1 (fun x hx => (hY.compact.2 x).1 hx) hUp hTp
    (isDeltaMonoidal_associativeMonoidal (qcProj X)) (isMonoidalFunctor_qcMonoidalPullback hq f)
    (isMonoidalFunctor_qcMonoidalPullback hq _) (isMonoidalFunctor_qcMonoidalPullback hq _)
    (isMonoidalFunctor_qcMonoidalPullback hq (fibreProduct.toPathReplacement f g))
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_proj])
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _)
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _) adj hG

end DerivedGeometry.Prestack

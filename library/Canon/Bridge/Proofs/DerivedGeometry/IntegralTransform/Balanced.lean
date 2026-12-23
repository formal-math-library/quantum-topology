import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.SymmetricTarget
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.DerivedGeometry.IntegralTransform
import Canon.InfinityCat.ExteriorProduct
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Exterior products of sheaves are balanced and preserve colimits in each variable

The underlying functor of monoidal pullback is pullback of sheaves.  So when pullback preserves
small colimits and the sheaves on the fibre product are presentably symmetric monoidal, every
exterior product on a fibre product is balanced and cocontinuous in each variable.

## Main results

* `DerivedGeometry.Prestack.preservesSmallColimits_fibreMap_monoidalPullback`
* `DerivedGeometry.Prestack.fibreProduct.isBalancedCocontinuous_of_isExteriorProduct`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Over the corolla monoidal pullback is pullback of sheaves. -/
theorem fibreMap_monoidalPullback_associativeUnderlying {X Y : Prestack k} (f : X ⟶ Y) :
    fibreMap (monoidalPullback f) (monoidalPullback_proj f) (NDelta.corolla.{u + 1} 1) ≫
        associativeUnderlying (qcohProj X) =
      associativeUnderlying (qcohProj Y) ≫ underlyingPullback f := by
  refine (cancel_mono (QCoh X).ι).1 ?_
  simp only [associativeUnderlying, underlyingPullback, fibreMap, Category.assoc,
    Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  rw [monoidalPullback_fst]

/-- When pullback of sheaves preserves small colimits, so does the underlying functor of
monoidal pullback. -/
theorem preservesSmallColimits_fibreMap_monoidalPullback [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)
    (hf : PreservesSmallColimits.{u} (underlyingPullback f)) :
    PreservesSmallColimits.{u}
      (fibreMap (monoidalPullback f) (monoidalPullback_proj f) (NDelta.corolla.{u + 1} 1)) := by
  have := isSymmetricMonoidal_qcohProj hq X
  have := isSymmetricMonoidal_qcohProj hq Y
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj X)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj Y)).isCoCartesianFibration.1
  have := isIso_associativeUnderlying (qcohProj X)
  have := isIso_associativeUnderlying (qcohProj Y)
  rw [← Category.comp_id (fibreMap _ _ _), ← IsIso.hom_inv_id (associativeUnderlying (qcohProj X)),
    ← Category.assoc, fibreMap_monoidalPullback_associativeUnderlying, Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso (associativeUnderlying (qcohProj Y))).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp hf
      (isEquivalence_of_isIso (inv (associativeUnderlying (qcohProj X)))).preservesSmallColimits)

namespace fibreProduct

variable [Quasicategory (DGAlgebra k)] {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)

/-- **An exterior product of sheaves on a fibre product is balanced and preserves colimits in
each variable.** -/
theorem isBalancedCocontinuous_of_isExteriorProduct
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hT : SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u}
      ⟨_, qcohProj (fibreProduct f g), isSymmetricMonoidal_qcohProj hq _⟩)
    (h₁ : PreservesSmallColimits.{u} (underlyingPullback (fibreProduct.fst f g)))
    (h₂ : PreservesSmallColimits.{u} (underlyingPullback (fibreProduct.toPathReplacement f g)))
    {P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P) :
    IsBalancedCocontinuous.{u} (associativeMonoidal (qcohProj Y))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X₁)) (monoidalPullback f))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (pathReplacement g)))
        (monoidalPullback (pathReplacement.proj g))) P := by
  have := isSymmetricMonoidal_qcohProj hq X₁
  have := isSymmetricMonoidal_qcohProj hq Y
  have := isSymmetricMonoidal_qcohProj hq (pathReplacement g)
  have := isSymmetricMonoidal_qcohProj hq (fibreProduct f g)
  obtain ⟨⟨hU₀, hU⟩, hTc⟩ := hT
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj (fibreProduct f g), isSymmetricMonoidal_qcohProj hq _⟩
  obtain ⟨T, hTT⟩ := C.exists_isTensorProduct_of_isPresentable
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut
    (IsPullback.of_hasPullback (qcohProj (fibreProduct f g)) (NDelta.cut.{u + 1} 1))
  exact hP.isBalancedCocontinuous (isDeltaMonoidal_associativeMonoidal _)
    (isDeltaMonoidal_associativeMonoidal _) (isDeltaMonoidal_associativeMonoidal _)
    (isDeltaMonoidal_associativeMonoidal _)
    (fun K hK => HasColimitsOfShape.of_iso e.symm (hU.hasColimitsOfShape hK))
    (preservesSmallColimits_fibreMap_monoidalPullback hq _ h₁)
    (preservesSmallColimits_fibreMap_monoidalPullback hq _ h₂)
    (exists_tensor_associativeMonoidal C hTT (hTc T hTT))

end fibreProduct

end DerivedGeometry.Prestack

import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.ExteriorProduct
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.StableTensor
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Transform
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.ValueGeneration
import Canon.InfinityCat.StableRelativeTensor

/-!
# Tensor products and integral transforms, assembled

A fibre product of perfect stacks over a perfect stack is perfect, the path replacement of a map
has the sheaves of its source, exterior products exist and are relative tensor products, and
integral transforms exist.  So the theorem on tensor products and integral transforms follows
once every integral transform is known to be an equivalence.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Section 4.

## Main results

* `DerivedGeometry.Prestack.fibreProduct_tensor_and_integral_transforms_of`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **Tensor products and integral transforms**, from the invertibility of transforms. -/
theorem fibreProduct_tensor_and_integral_transforms_of
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y)
    (g : X₂ ⟶ Y) (hX₁ : IsPerfectArtinStack X₁) (hX₂ : IsPerfectArtinStack X₂)
    (hY : IsPerfectArtinStack Y)
    (htransform : IsPerfectArtinStack (pathReplacement g) →
      IsPerfectArtinStack (fibreProduct f g) →
      ∀ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcohProj Y))
          (associativeMonoidal (qcohProj X₁)) (monoidalPullback f)
          (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
          (monoidalPullback (fibreProduct.toPathReplacement f g))
          (monoidalPullback_proj (fibreProduct.toPathReplacement f g)) Φ →
        InfinityCat.IsEquivalence Φ) :
    IsPerfectArtinStack (fibreProduct f g) ∧
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
      InfinityCat.IsEquivalence (monoidalPullback (pathReplacement.incl g))) ∧
    (∃ P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1}),
      InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P) ∧
    (∀ P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1}),
      InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
          (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
          (monoidalPullback (fibreProduct.toPathReplacement f g))
          (associativeMonoidal (qcohProj Y)) P →
        IsStableRelativeTensor.{u} (associativeMonoidal (qcohProj Y))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj X₁)) (monoidalPullback f))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj (pathReplacement g)))
            (monoidalPullback (pathReplacement.proj g))) P) ∧
    (∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcohProj Y))
      (associativeMonoidal (qcohProj X₁)) (monoidalPullback f)
      (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
      (monoidalPullback (fibreProduct.toPathReplacement f g))
      (monoidalPullback_proj (fibreProduct.toPathReplacement f g)) Φ) ∧
    ∀ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcohProj Y))
        (associativeMonoidal (qcohProj X₁)) (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (monoidalPullback_proj (fibreProduct.toPathReplacement f g)) Φ →
      InfinityCat.IsEquivalence Φ := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hst := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isStableCategory_moduleCategory R
  have hmod := fun (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) => isCompatibleWithColimitsOfShape_modProj R K hK
  have hadj := exists_adjunction_baseChange (k := k)
  have hU := pathReplacement.isPerfectArtinStack hq hsm hpres hst hmod hadj g hX₂ hY
  have hT := fibreProduct.isPerfectArtinStack hq f g hX₁ hX₂ hY
  exact ⟨hT, ⟨pathReplacement.incl_proj g, isEquivalence_monoidalPullback_incl hq g⟩,
    fibreProduct.exists_isExteriorProduct hq f g,
    fun P hP => fibreProduct.isStableRelativeTensor_of_isExteriorProduct hq hsm hpres hst hmod hadj
      f g hX₁ hX₂ hY hU hT
      (fun {_} adj {_} adj' =>
        isExchangeEquivalence_of_isPerfectArtinStack hq g hX₂ hY f adj adj') hP
      (fibreProduct.generatesUnderColimits_values hq f g
        (fibreProduct.isZero_of_exterior_products_pathReplacement hq f g hX₁ hY)
        hsm hpres hst hmod hadj hX₁ hU hT hP),
    fibreProduct.exists_isIntegralTransform hq hsm hpres hst hmod hadj f g hY hU hT,
    htransform hU hT⟩

end DerivedGeometry.Prestack

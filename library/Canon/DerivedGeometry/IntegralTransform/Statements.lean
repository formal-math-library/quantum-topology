import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.InfinityCat.ExteriorProduct
import Canon.InfinityCat.IntegralTransform

/-!
# Tensor products and integral transforms

For perfect stacks over a perfect stack the quasi-coherent sheaves on the fibre product are the
relative tensor product of those on the factors, and every colimit-preserving linear functor
between them is given by a unique kernel.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

/-- **Tensor products and integral transforms.**  Let `X₁` and `X₂` be perfect stacks with maps
`f` and `g` to a perfect stack `Y`.  Then

* the fibre product `X₁ ×_Y X₂` is perfect;
* an exterior product exists and every exterior product exhibits `QCoh(X₁ ×_Y X₂)` as the tensor
  product of `QCoh(X₁)` and `QCoh(X₂)` over `QCoh(Y)` in presentable stable
  infinity-categories;
* the integral transform `K ↦ (M ↦ p₂_*(p₁^* M ⊗ K))` exists and every such transform is an
  equivalence from `QCoh(X₁ ×_Y X₂)` to the infinity-category of `QCoh(Y)`-linear
  colimit-preserving functors from `QCoh(X₁)` to `QCoh(X₂)`.

Catalogue: qt-thm-w-gl-tensor-products-and-integral-transforms
First proved or stated (we believe): Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry.
See more: ben-zvi-francis-nadler-integral-transforms p.31
Convention: X₂ enters through the path replacement of g, over which the square commutes strictly; that X₂ maps to it over Y with equivalent sheaves is part of the conclusion; small means u-small and perfect stacks are perfect Artin stacks. -/
theorem fibreProduct_tensor_and_integral_transforms (k : Type u) [Field k] [CharZero k]
    (X₁ X₂ Y : Prestack k) (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)
    (hX₁ : IsPerfectArtinStack X₁) (hX₂ : IsPerfectArtinStack X₂) (hY : IsPerfectArtinStack Y) :
    IsPerfectArtinStack (fibreProduct f g) ∧
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
      IsEquivalence (monoidalPullback (pathReplacement.incl g))) ∧
    (∃ P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1}),
      IsExteriorProduct _ _ _ (monoidalPullback f) (monoidalPullback (pathReplacement.proj g))
        (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P) ∧
    (∀ P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1}),
      IsExteriorProduct _ _ _ (monoidalPullback f) (monoidalPullback (pathReplacement.proj g))
          (monoidalPullback (fibreProduct.fst f g))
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
      IsEquivalence Φ :=
  sorry

end DerivedGeometry.Prestack

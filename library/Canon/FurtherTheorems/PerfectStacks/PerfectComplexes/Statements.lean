import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.InfinityCat.ExteriorProduct
import Canon.FurtherTheorems.PerfectStacks.PerfectTransform
import Canon.FurtherTheorems.PerfectStacks.SmallTensor
import Canon.FurtherTheorems.PerfectStacks.SmoothProper

/-!
# Perfect complexes on a product of perfect stacks

Over any commutative ring, the perfect complexes on a product of perfect stacks are the tensor
product of those on the factors, and for a smooth and proper first factor they are the exact linear
functors between them.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- Perfect complexes on a product are a tensor product.  For perfect stacks `X` and `X'` over `k`
the exterior product `(F, G) ↦ p^* F ⊗ q^* G` of perfect complexes exists, and it exhibits the
perfect complexes on `X ×_k X'` as the tensor product of those on `X` and those on `X'`, in the
`k`-linear small stable idempotent complete infinity-categories.

Catalogue: qt-thm-w-part-bfn-integral-transforms-2
Convention: k-linear infinity-categories are modules over the perfect complexes on Spec k, over which the tensor product is formed; small means u-small. -/
theorem perf_product_relativeTensor {X X' : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') :
    (∃ P, IsExteriorProduct (associativeMonoidal (perfProj X)) (associativeMonoidal (perfProj X'))
        (associativeMonoidal (perfProj (fibreProduct (toPoint X) (toPoint X'))))
        (perfMonoidalPullback (toPoint X)) (perfMonoidalPullback (toPoint X'))
        (perfMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
        (perfMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
        (associativeMonoidal (perfProj (point k))) P) ∧
      ∀ P, IsExteriorProduct (associativeMonoidal (perfProj X)) (associativeMonoidal (perfProj X'))
          (associativeMonoidal (perfProj (fibreProduct (toPoint X) (toPoint X'))))
          (perfMonoidalPullback (toPoint X)) (perfMonoidalPullback (toPoint X'))
          (perfMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
          (perfMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
          (associativeMonoidal (perfProj (point k))) P →
        IsSmallStableTensor.{u} (associativeMonoidal (perfProj (point k)))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj X))
            (perfMonoidalPullback (toPoint X)))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj X'))
            (perfMonoidalPullback (toPoint X'))) P := sorry

/-- Perfect complexes on a product are functors.  For a smooth and proper perfect stack `X` and a
perfect stack `X'` over `k` the integral transform `K ↦ (F ↦ q_* (p^* F ⊗ K))` of perfect complexes
exists, and it is an equivalence from the perfect complexes on `X ×_k X'` to the exact `k`-linear
functors from perfect complexes on `X` to perfect complexes on `X'`.

Catalogue: qt-thm-w-part-bfn-integral-transforms-3
Convention: smooth and proper is asked of the k-linear infinity-category of perfect complexes on X, which is wider than for the stack itself; k-linear infinity-categories are modules over the perfect complexes on Spec k. -/
theorem perf_product_linearFunctors {X X' : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X ∧ IsSmoothProper X)
    (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') :
    (∃ Φ Ψ, IsPerfectTransform (toPoint X) (toPoint X') Φ Ψ) ∧
      ∀ Φ Ψ, IsPerfectTransform (toPoint X) (toPoint X') Φ Ψ →
        InfinityCat.IsEquivalence Ψ := sorry

end FurtherTheorems.PerfectStacks

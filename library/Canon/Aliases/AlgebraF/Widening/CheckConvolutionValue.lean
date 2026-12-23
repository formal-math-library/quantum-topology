import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

namespace Aliases.AlgebraF

open Coalgebra

/-- For every pair `f, g` in the dual of `K[ℤ]` and every basis element `u = single n 1`, which is
group-like, the convolution product takes the value `(f g)(u) = (f ⊗ g)(Δ u) = f(u) g(u)`.
Catalogue: qt-def-convolution-algebra-structure-on-the-linear-dual-of-a-hopf-a. -/
theorem convMul_single_groupLike (K : Type*) [Field K]
    (f g : WithConv (MonoidAlgebra K ℤ →ₗ[K] K)) (n : ℤ) :
    (f * g).ofConv (MonoidAlgebra.single n 1) =
      f.ofConv (MonoidAlgebra.single n 1) * g.ofConv (MonoidAlgebra.single n 1) := by
  show (f * g) (MonoidAlgebra.single n 1) =
    f (MonoidAlgebra.single n 1) * g (MonoidAlgebra.single n 1)
  rw [LinearMap.convMul_apply, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

/-- There are functionals `f, g` on `K[ℤ]`, both non-zero at the group-like element
`u = single 1 1`, with `(f g)(u) = f(u) g(u)`; the counit `f = g = ε` is one such pair.
Catalogue: qt-def-convolution-algebra-structure-on-the-linear-dual-of-a-hopf-a. -/
theorem convMul_single_one_exists (K : Type*) [Field K] :
    (let C := MonoidAlgebra K ℤ
    ∃ f g : WithConv (C →ₗ[K] K),
      f.ofConv (MonoidAlgebra.single 1 1) ≠ 0 ∧ g.ofConv (MonoidAlgebra.single 1 1) ≠ 0 ∧
      (f * g).ofConv (MonoidAlgebra.single 1 1) =
        f.ofConv (MonoidAlgebra.single 1 1) * g.ofConv (MonoidAlgebra.single 1 1)) := by
  refine ⟨WithConv.toConv counit, WithConv.toConv counit, ?_, ?_,
    convMul_single_groupLike K _ _ 1⟩ <;>
  simp [MonoidAlgebra.counit_single]

end Aliases.AlgebraF

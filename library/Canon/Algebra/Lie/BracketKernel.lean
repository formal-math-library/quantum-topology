import Canon.Algebra.Lie.FreeGraded
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The kernel of the bracket map of a free Lie algebra

For the free module `H` on a set `X` and the free Lie algebra `L(H)` on `X`, graded by bracket
length, the bracket `a ⊗ y ↦ ⁅a, y⁆` maps `H ⊗ L_k(H)` to `L_{k+1}(H)`. Its kernel `D_k(H)` is
the home of the first non-vanishing Milnor invariants of a string link.

## Main definitions

* `FreeLieAlgebra.bracketKernelB R X k`: the kernel `D_k(H)`, as a submodule of `H ⊗ L(H)`.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The linear map `H → L(H)` from the free module on `X` to the free Lie algebra on `X` that
sends the basis vector of `x` to the generator `x`. -/
def generators : (X →₀ R) →ₗ[R] FreeLieAlgebra R X :=
  Finsupp.linearCombination R (of R)

/-- The bracket map `H ⊗ M → L(H)`, `a ⊗ y ↦ ⁅a, y⁆`, on a submodule `M` of the free Lie
algebra `L(H)`. -/
def bracketMapB (M : Submodule R (FreeLieAlgebra R X)) :
    (X →₀ R) ⊗[R] M →ₗ[R] FreeLieAlgebra R X :=
  TensorProduct.lift
    ((((LieModule.toEnd R (FreeLieAlgebra R X) (FreeLieAlgebra R X) :
        FreeLieAlgebra R X →ₗ[R] Module.End R (FreeLieAlgebra R X)).comp
          (generators R X))).compl₂ M.subtype)

/-- The module `D_k(H)`: the kernel of the bracket map `H ⊗ L_k(H) → L_{k+1}(H)`,
`a ⊗ y ↦ ⁅a, y⁆`, where `H` is the free module on `X`, `L(H)` the free Lie algebra on `X` and
`L_k(H)` its part of bracket length `k`. It is carried into `H ⊗ L(H)` by the inclusion of
`L_k(H)`, so that the modules `D_k(H)` for all `k` lie in one space.

See more: Habegger–Masbaum, The Kontsevich integral and Milnor's invariants
Convention: the kernel is recorded by its image in `H ⊗ L(H)` under the inclusion of `L_k(H)` in `L(H)`, which is injective on `H ⊗ L_k(H)` because `H` is free; the target of the bracket map is taken to be `L(H)`, which has the same kernel. -/
def bracketKernelB (k : ℕ) : Submodule R ((X →₀ R) ⊗[R] FreeLieAlgebra R X) :=
  (LinearMap.ker (bracketMapB R X (gradedPart R X k))).map
    (LinearMap.lTensor (X →₀ R) (gradedPart R X k).subtype)

end FreeLieAlgebra

end

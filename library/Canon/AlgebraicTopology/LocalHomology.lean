import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Local homology of a space at a subset

For a topological space `X`, a subset `A` of `X`, an abelian group `G` and an integer `n`, the
local homology `H_n(X ‖ A; G)` is the relative singular homology `H_n(X, X − A; G)` of the pair
formed by `X` and the complement of `A`.

## Main definitions

* `AlgebraicTopology.localHomology G X A n`: the group `H_n(X ‖ A; G)`, as a `ℤ`-module.
-/

open CategoryTheory Limits

universe u v

namespace AlgebraicTopology

/-- The **local homology** `H_n(X ‖ A; G) = H_n(X, X − A; G)` of a topological space `X` at a
subset `A`, with coefficients in an abelian group `G`, in an integer degree `n`. For `n ≥ 0` it
is the `n`-th homology of the quotient of the complex of singular chains of `X` with
coefficients in `G` by the singular chains of the complement `X − A`: the cokernel of the chain
map induced by the inclusion of the complement, with its subspace topology. For `n < 0` it is the
zero group. The value is an abelian group, presented as a `ℤ`-module.

See more: standard textbooks
Convention: singular chains are Mathlib's, with coefficient object the `ℤ`-module `G` lifted to the universe of `X`; negative degrees give the zero module. -/
noncomputable def localHomology (G : Type v) [AddCommGroup G] (X : Type u) [TopologicalSpace X]
    (A : Set X) : ℤ → ModuleCat.{max u v} ℤ
  | Int.ofNat k =>
    (cokernel (((singularChainComplexFunctor (ModuleCat.{max u v} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} G))).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Aᶜ, X))))).homology k
  | Int.negSucc _ => ModuleCat.of ℤ PUnit

end AlgebraicTopology

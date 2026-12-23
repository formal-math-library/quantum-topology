import Canon.Lemmas.Bimod.Free
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The universal property of the free bimodule is linear

For algebras `A`, `B` of a `k`-linear monoidal category, the bijection
`Bimod.freeHomEquiv` between the morphisms of bimodules from the free bimodule `A ⊗ (X ⊗ B)` on
an object `X` to a bimodule `M` and the morphisms from `X` to the underlying object of `M` is
`k`-linear.  In particular the two spaces of morphisms have the same dimension.

## Main results

* `Bimod.freeHomLinearEquiv`: the linear equivalence.
* `Bimod.finrank_free_hom`: the equality of the dimensions.
-/

universe w v u

open CategoryTheory MonoidalCategory

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] (A B : Mon C)

/-- The universal property of the free bimodule as a linear equivalence: restriction along
`x ↦ 1 ⊗ x ⊗ 1` from the morphisms of bimodules `A ⊗ (X ⊗ B) ⟶ M` to the morphisms `X ⟶ M`. -/
def freeHomLinearEquiv (X : C) (M : Bimod A B) : (free A B X ⟶ M) ≃ₗ[k] (X ⟶ M.X) :=
  { freeHomEquiv A B X M with
    map_add' := fun f g => Preadditive.comp_add _ _ _ (freeUnit A B X) f.hom g.hom
    map_smul' := fun r f => Linear.comp_smul _ _ _ (freeUnit A B X) r f.hom }

/-- The morphisms of bimodules from the free bimodule on `X` to a bimodule `M` and the morphisms
from `X` to the underlying object of `M` have the same dimension. -/
theorem finrank_free_hom (X : C) (M : Bimod A B) :
    Module.finrank k (free A B X ⟶ M) = Module.finrank k (X ⟶ M.X) :=
  (freeHomLinearEquiv k A B X M).finrank_eq

end Bimod

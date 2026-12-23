/-
Categorical Morita equivalence of tensor categories.
-/
import Canon.TensorCat.Morita

/-!
# Categorical Morita equivalence

* `CategoryTheory.CategoricalMoritaEquivalent k C D`: the tensor categories `C` and `D` over
  the field `k` are categorically Morita equivalent.

Being a tensor category is the property `TensorCat.IsTensor` of a `k`-linear monoidal category,
an exact module category is `TensorCat.IsExactModuleCategory`, and the dual category of a
module category `M` over `C` is `TensorCat.ModuleEnd k C M`. The relation is
`TensorCat.IsMoritaEquivalent`, which asks the first category to be finite.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v₁ u₁ v₂ u₂

/-- Two `k`-linear monoidal categories `C` and `D` are categorically Morita equivalent when
both are tensor categories over `k`, `C` is finite, and there is an exact `C`-module category
`M` such that
`D` with the opposite tensor product is tensor equivalent to the dual category `C*_M` of `C`
with respect to `M`, the tensor category of `C`-module endofunctors of `M`. The equivalence is
written from `D` to the monoidal opposite of the dual category, which is the same thing. That
`C` and `D` are tensor categories and that `C` is finite is part of the condition.

Convention: `C` is a finite tensor category, as exact module categories and their duals presuppose; the module category `M` is taken in the universes of `C` (objects in that of the objects of `C`, morphisms in that of its morphisms); `C` acting on itself is such a module category.

See more: egno-tensor-categories p.174 -/
def CategoricalMoritaEquivalent (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    Prop :=
  TensorCat.IsMoritaEquivalent k C D

end CategoryTheory

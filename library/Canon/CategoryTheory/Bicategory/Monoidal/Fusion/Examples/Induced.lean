import Canon.TensorCat.Suspension.Basic

/-!
# The 2-category of module categories of a braided fusion category
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory

namespace CategoryTheory

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear

/-- **`Mod(C)`** for a braided fusion category `C`: the semisimple 2-category of finite semisimple
left `C`-module categories, which is the idempotent completion of the delooping `BC`, with its
monoidal structure. The braiding of `C` makes `BC` monoidal, and this structure extends to the
completion along the inclusion of `BC`, up to equivalence in one way. The product of two module
categories is their relative Deligne tensor product over `C`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
Convention: left module categories are right ones over `Cᴹᵒᵖ`; they are the completion of `BC` by separable algebras (proved); the structure is data, which exists for `k` algebraically closed of characteristic `0` and is then unique up to equivalence and fusion (proved). -/
structure BraidedModTwoCat (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [TensorCat.IsFusion k C] where
  /-- The monoidal structure of `Mod(C)`. -/
  monoidal : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Cᴹᵒᵖ)
  /-- It is induced from the monoidal structure that the braiding gives `BC`. -/
  extension : HigherFusion.DeloopingExtension monoidal
  /-- Its product is the relative Deligne tensor product over `C`. -/
  relativeDeligne : TensorCat.RelativeDeligneTensor monoidal

end CategoryTheory

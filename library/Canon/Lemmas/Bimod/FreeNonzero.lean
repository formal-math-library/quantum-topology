import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.TensorCat.NilpotentSubcategory

/-!
# The free bimodule on a non-zero object is non-zero

In a fusion category the tensor product of two non-zero objects is not zero
(`TensorCat.not_isZero_tensor_of_isFusion`). The underlying object of the free bimodule on `X`
over an algebra `B` is `B ⊗ (X ⊗ B)`, so it is not zero when `B` and `X` are not.

* `Bimod.not_isZero_free`: over a non-zero algebra of a fusion category, the free bimodule on a
  non-zero object is not zero.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

/-- Over a non-zero algebra `B` of a fusion category, the underlying object `B ⊗ (X ⊗ B)` of the
free bimodule on a non-zero object `X` is not zero, because the tensor product of two non-zero
objects of a fusion category is not zero. -/
theorem not_isZero_free (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [TensorCat.IsFusion k C] (B : Mon C) (hB : ¬ IsZero B.X) {X : C} (hX : ¬ IsZero X) :
    ¬ IsZero (Bimod.free B B X).X :=
  TensorCat.not_isZero_tensor_of_isFusion k hB (TensorCat.not_isZero_tensor_of_isFusion k hX hB)

end Bimod

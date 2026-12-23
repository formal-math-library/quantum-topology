import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The linear structure of the categories of module functors between semisimple module categories

The module transformations between two module functors are closed under sums and scalar
multiples, so the categories of 1-morphisms of `Mod(A)` are linear over the ground field. For
`A` the monoidal opposite of a linear monoidal category, whose linear structure is imported
here, these are left module categories.

## Main definitions

* `CategoryTheory.SemisimpleModuleCat.homPreadditive`, `CategoryTheory.SemisimpleModuleCat.homLinear`:
  the two structures.
-/

universe v u w v₁ u₁

namespace CategoryTheory.SemisimpleModuleCat

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {M N : SemisimpleModuleCat.{v, u} k A}

/-- The zero transformation is a module transformation. -/
theorem isRightLinear_zero (F G : M ⟶ N) :
    NatTrans.IsRightLinear A (0 : F.functor ⟶ G.functor) := fun m c => by
  have h : (0 : F.functor.obj m ⟶ G.functor.obj m) ⊵ᵣ c = 0 := by
    simpa using IsLinearRightAction.smul_actionHomLeft (k := k) (A := A) (0 : k)
      (0 : F.functor.obj m ⟶ G.functor.obj m) c
  change (0 : F.functor.obj m ⟶ G.functor.obj m) ⊵ᵣ c ≫ _ =
    _ ≫ (0 : F.functor.obj (m ⊙ᵣ c) ⟶ G.functor.obj (m ⊙ᵣ c))
  rw [h, Limits.zero_comp, Limits.comp_zero]

/-- A sum of module transformations is a module transformation. -/
theorem isRightLinear_add {F G : M ⟶ N} {η θ : F.functor ⟶ G.functor}
    (hη : NatTrans.IsRightLinear A η) (hθ : NatTrans.IsRightLinear A θ) :
    NatTrans.IsRightLinear A (η + θ) := fun m c => by
  rw [NatTrans.app_add, NatTrans.app_add, IsLinearRightAction.add_actionHomLeft (k := k),
    Preadditive.add_comp, Preadditive.comp_add, hη m c, hθ m c]

/-- A scalar multiple of a module transformation is a module transformation. -/
theorem isRightLinear_smul {F G : M ⟶ N} (r : k) {η : F.functor ⟶ G.functor}
    (hη : NatTrans.IsRightLinear A η) : NatTrans.IsRightLinear A (r • η) := fun m c => by
  rw [NatTrans.app_smul, NatTrans.app_smul, IsLinearRightAction.smul_actionHomLeft,
    Linear.smul_comp, Linear.comp_smul, hη m c]

/-- Module transformations are added pointwise. -/
instance homPreadditive (M N : SemisimpleModuleCat.{v, u} k A) : Preadditive (M ⟶ N) where
  homGroup F G :=
    ({ carrier := {η | NatTrans.IsRightLinear A η}
       zero_mem' := isRightLinear_zero F G
       add_mem' := isRightLinear_add
       smul_mem' := isRightLinear_smul } : Submodule k (F.functor ⟶ G.functor)).addCommGroup
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- Module transformations are multiplied by scalars pointwise. -/
instance homLinear (M N : SemisimpleModuleCat.{v, u} k A) : Linear k (M ⟶ N) where
  homModule F G :=
    ({ carrier := {η | NatTrans.IsRightLinear A η}
       zero_mem' := isRightLinear_zero F G
       add_mem' := isRightLinear_add
       smul_mem' := isRightLinear_smul } : Submodule k (F.functor ⟶ G.functor)).module
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

/-- The sum of two module transformations is their pointwise sum. -/
theorem add_val {F G : M ⟶ N} (s t : F ⟶ G) : (s + t).1 = s.1 + t.1 := rfl

/-- A scalar multiple of a module transformation is its pointwise multiple. -/
theorem smul_val {F G : M ⟶ N} (r : k) (t : F ⟶ G) : (r • t).1 = r • t.1 := rfl

end CategoryTheory.SemisimpleModuleCat

import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair.Defs

/-!
# Fusion 2-categories

A linear monoidal 2-category is a linear 2-category, one in which both compositions of
2-morphisms are bilinear, with a monoidal structure whose tensor product is linear in each
variable. It is a fusion 2-category when the underlying 2-category is finite semisimple, its
objects have left and right duals and its monoidal unit is simple.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalBicategory.IsLinear`: linear monoidal 2-categories.
* `CategoryTheory.Bicategory.IsFusionTwoCategory`: fusion 2-categories.
-/

universe w w' v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w', v} B] (k : Type w) [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- The value `η ⊗ θ` of the tensor product of a monoidal structure at two 2-morphisms. -/
abbrev MonoidalBicategory.tensorHom₂ (M : MonoidalBicategory B) {a b a' b' : B} {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (η : f ⟶ g) (θ : f' ⟶ g') : M.tensorHom f f' ⟶ M.tensorHom g g' :=
  M.tensor.map₂ (f := f ×ₘ f') (g := g ×ₘ g') (η ×ₘ θ)

/-- A monoidal 2-category `M` with vector spaces of 2-morphisms is a *linear monoidal
2-category* when the underlying 2-category is linear, with finite-dimensional spaces of
2-morphisms and bilinear compositions, and the tensor product is linear in each variable on
2-morphisms. Equivalently, for all objects `A` the 2-functors `A ⊗ −` and `− ⊗ A` are linear, by
`CategoryTheory.Bicategory.MonoidalBicategory.isLinear_iff_forall_object`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37, douglas-reutter-fusion-2-categories-4-manifolds p.11 -/
structure MonoidalBicategory.IsLinear (M : MonoidalBicategory B) : Prop extends
    LocallyLinear k B where
  /-- Tensoring on the left with a fixed 2-morphism is linear. -/
  map₂_add_smul_right {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g)
    (θ θ' : f' ⟶ g') (c : k) :
    M.tensorHom₂ η (θ + c • θ') = M.tensorHom₂ η θ + c • M.tensorHom₂ η θ'
  /-- Tensoring on the right with a fixed 2-morphism is linear. -/
  map₂_add_smul_left {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η η' : f ⟶ g)
    (θ : f' ⟶ g') (c : k) :
    M.tensorHom₂ (η + c • η') θ = M.tensorHom₂ η θ + c • M.tensorHom₂ η' θ

/-- A monoidal 2-category `M` with `k`-vector spaces of 2-morphisms is a *fusion 2-category* when
it is a linear monoidal 2-category, its underlying 2-category is finite semisimple, every object
has a left and a right dual, and the identity 1-morphism of the monoidal unit is a simple object.
Over an algebraically closed field the last condition says that the unit is a simple object in the
sense of the source, one whose subobjects are zero objects or equivalences:
`Checks.FusionTwoCategory.isFusionTwoCategory_iff_isSimple`. The finite semisimple module categories
of a braided fusion category form one
(`CategoryTheory.Bicategory.FusionTwoCategorySanity.exists_isFusionTwoCategory_modules`). Over an
algebraically closed field of characteristic zero, a linear monoidal 2-category that is monoidally
equivalent to a fusion 2-category is one too
(`HigherFusion.isFusionTwoCategory_of_areMonoidallyEquivalent`).

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37
Convention: any field `k` is allowed; duals come with invertible 2-cells for both zigzags, no equation between them being asked; a simple object is one with simple identity 1-morphism. -/
structure IsFusionTwoCategory (M : MonoidalBicategory B) : Prop where
  /-- The 2-category and its tensor product are linear. -/
  isLinear : M.IsLinear k
  /-- The underlying 2-category, linear by `isLinear`, is finite semisimple. -/
  isFiniteSemisimpleTwoCategory [LocallyLinear k B] : IsFiniteSemisimpleTwoCategory B k
  /-- Every object has a right dual. -/
  exists_rightDual (A : B) : ∃ P : M.DualPair, P.left = A
  /-- Every object has a left dual. -/
  exists_leftDual (A : B) : ∃ P : M.DualPair, P.right = A
  /-- The monoidal unit is simple. -/
  simple_unit : Simple (𝟙 M.tensorUnit.unit)

end CategoryTheory.Bicategory

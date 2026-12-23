/-
Adjoints of the doubling and halving maps of `ℤ`, as instances, and constant maps of `ℕ`.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.GaloisChain
import Canon.Lemmas.CategoryTheory.Bicategory.WhiskerAdjunction

/-!
# The chain of adjoints on `ℤ` and composition with it

The 1-cells `n ↦ 2 n + k` and `n ↦ ⌊(n - k) / 2⌋` of `Cat` on the ordered set `ℤ` have adjoints on
both sides.  This file records that as instances, so that composing with one of them, on either
side, is found to be a left adjoint functor.  It also holds the constant 1-cells of the ordered
set `ℕ`, and a 2-cell of `Cat` for every inequality between the maps of objects.

## Main definitions

* `CategoryTheory.Cat.hom₂OfLE`: the 2-cell between two 1-cells of ordered sets of which the
  first lies below the second.
* `CategoryTheory.Cat.natConst c`: the constant 1-cell of the ordered set `ℕ`.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Cat

variable {α β : Type u} [Preorder α] [Preorder β]

/-- The 2-cell of `Cat` between two 1-cells of preordered sets, the first of which lies below
the second on every object. -/
def hom₂OfLE {F G : Cat.of α ⟶ Cat.of β} (h : ∀ x, objMap F x ≤ objMap G x) : F ⟶ G :=
  NatTrans.toCatHom₂ (C := α) (D := β) (F := F.toFunctor) (G := G.toFunctor)
    { app := fun x => homOfLE (h x)
      naturality := fun a b _ =>
        Subsingleton.elim (α := (objMap F a : β) ⟶ (objMap G b : β)) _ _ }

/-- Two isomorphic 1-cells of `Cat` into a partially ordered set have the same map of
objects. -/
theorem objMap_eq_of_iso {γ : Type u} [PartialOrder γ] {F G : Cat.of α ⟶ Cat.of γ} (e : F ≅ G)
    (x : α) : objMap F x = objMap G x :=
  le_antisymm (objMap_le_of_hom₂ e.hom x) (objMap_le_of_hom₂ e.inv x)

/-- `n ↦ ⌊(n - k) / 2⌋` has the right adjoint `n ↦ 2 n + k + 1`. -/
instance isLeftAdjoint_intHalf (k : ℤ) : Bicategory.IsLeftAdjoint (intHalf k) :=
  .mk (intHalfAdjunction k)

/-- `n ↦ ⌊(n - k) / 2⌋` has the left adjoint `n ↦ 2 n + k`. -/
instance isRightAdjoint_intHalf (k : ℤ) : Bicategory.IsRightAdjoint (intHalf k) :=
  .mk (intDoubleAdjunction k)

/-- `n ↦ 2 n + k` has the right adjoint `n ↦ ⌊(n - k) / 2⌋`. -/
instance isLeftAdjoint_intDouble (k : ℤ) : Bicategory.IsLeftAdjoint (intDouble k) :=
  .mk (intDoubleAdjunction k)

/-- `n ↦ 2 n + k` has the left adjoint `n ↦ ⌊(n - (k - 1)) / 2⌋`. -/
instance isRightAdjoint_intDouble (k : ℤ) : Bicategory.IsRightAdjoint (intDouble k) :=
  .mk (intHalfPredAdjunction k)

/-- The constant 1-cell with value `c` of `Cat` from the ordered set `ℕ` to itself. -/
def natConst (c : ℕ) : Cat.of ℕ ⟶ Cat.of ℕ :=
  monotoneHom (monotone_const (c := c))

/-- The map of objects of `natConst c` is constant. -/
theorem objMap_natConst (c n : ℕ) : objMap (natConst c) n = c :=
  rfl

/-- The 1-cell of `Cat` on the ordered set `ℕ` which sends `0` to `0` and every other number
to `c`. -/
def natStep (c : ℕ) : Cat.of ℕ ⟶ Cat.of ℕ :=
  monotoneHom (f := fun n : ℕ => if n = 0 then 0 else c) fun a b h => by
    dsimp only
    split_ifs <;> omega

/-- `natStep c` sends `0` to `0`. -/
theorem objMap_natStep_zero (c : ℕ) : objMap (natStep c) 0 = 0 :=
  rfl

/-- `natStep c` sends `1` to `c`. -/
theorem objMap_natStep_one (c : ℕ) : objMap (natStep c) 1 = c :=
  rfl

/-- The map of objects of a composite of 1-cells is the composite of the maps of objects. -/
theorem objMap_comp {γ : Type u} [Preorder γ] (F : Cat.of α ⟶ Cat.of β) (G : Cat.of β ⟶ Cat.of γ)
    (x : α) : objMap (F ≫ G) x = objMap G (objMap F x) :=
  rfl

/-- The map of objects of the identity 1-cell is the identity. -/
theorem objMap_id (x : α) : objMap (𝟙 (Cat.of α)) x = x :=
  rfl

end CategoryTheory.Cat

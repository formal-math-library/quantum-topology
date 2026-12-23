import Mathlib.CategoryTheory.Category.Cat

/-!
# The walking arrow

The category with two objects and a single morphism that is not an identity, running from the
first object to the second. Its objects are the elements `0` and `1` of `Fin 2`, and the
relation `walkingArrow.Rel` lists the pairs of objects that are joined by a morphism.
`Sanity.lean` counts the objects and morphisms, compares the category with that of the linear
order on `Fin 2`, and proves that functors out of it are the morphisms of the target category.
-/

namespace CategoryTheory

/-- `walkingArrow.Rel i j` says that the walking arrow has a morphism from the object `i` to the
object `j`: it holds when `i = j`, for the identity, and when `i = 0` and `j = 1`, for the
arrow. -/
def walkingArrow.Rel (i j : Fin 2) : Prop :=
  i = j ∨ (i = 0 ∧ j = 1)

theorem walkingArrow.Rel.refl (i : Fin 2) : walkingArrow.Rel i i := by
  revert i
  unfold walkingArrow.Rel
  decide

theorem walkingArrow.Rel.trans {i j k : Fin 2} (hij : walkingArrow.Rel i j)
    (hjk : walkingArrow.Rel j k) : walkingArrow.Rel i k := by
  revert i j k
  unfold walkingArrow.Rel
  decide

/-- The walking arrow (interval category): its objects are `0` and `1`, the elements of `Fin 2`,
and there is exactly one morphism from `i` to `j` when `walkingArrow.Rel i j` holds and none
otherwise. So its morphisms are the identities of `0` and of `1` and one arrow from `0` to `1`,
and there is only one way to compose them.
See more: schommer-pries-dualizability-low-dimensional p.25
See more: schommer-pries-dualizability-low-dimensional p.55 -/
def walkingArrow : Cat.{0, 0} :=
  @Cat.of (Fin 2)
    { Hom := fun i j => PLift (walkingArrow.Rel i j)
      id := fun i => ⟨walkingArrow.Rel.refl i⟩
      comp := fun f g => ⟨f.down.trans g.down⟩ }

end CategoryTheory

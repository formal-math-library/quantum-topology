import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# The disjoint union as a symmetric monoidal structure on types

The category of types carries, besides its cartesian product, the monoidal structure whose
product is the disjoint union `a ⊕ b` and whose unit is the empty type.  It is symmetric.  It is
given here as a plain term, not as an instance, because the monoidal instance on types is the
cartesian product.
-/

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace TypeSum

/-- The additive monoidal structure on types: the disjoint union, with the empty type as unit. -/
@[instance_reducible]
def addMonoidal : MonoidalCategory (Type u) where
  tensorObj a b := a ⊕ b
  tensorUnit := PEmpty
  tensorHom f g := ↾(Sum.map f g)
  whiskerLeft _ _ _ g := ↾(Sum.map id g)
  whiskerRight f _ := ↾(Sum.map f id)
  associator a b c := (Equiv.sumAssoc a b c).toIso
  leftUnitor a := (Equiv.emptySum PEmpty a).toIso
  rightUnitor a := (Equiv.sumEmpty a PEmpty).toIso
  tensorHom_def := by
    intro a a' b b' f g
    ext (x | x) <;> rfl
  id_tensorHom_id := by
    intro a b
    ext (x | x) <;> rfl
  tensorHom_comp_tensorHom := by
    intro a a' a'' b b' b'' f g f' g'
    ext (x | x) <;> rfl
  whiskerLeft_id := by
    intro a b
    ext (x | x) <;> rfl
  id_whiskerRight := by
    intro a b
    ext (x | x) <;> rfl
  associator_naturality := by
    intro a b c a' b' c' f g h
    ext ((x | x) | x) <;> rfl
  leftUnitor_naturality := by
    intro a a' f
    ext (x | x)
    · exact x.elim
    · rfl
  rightUnitor_naturality := by
    intro a a' f
    ext (x | x)
    · rfl
    · exact x.elim
  pentagon := by
    intro a b c d
    ext (((x | x) | x) | x) <;> rfl
  triangle := by
    intro a b
    ext ((x | x) | x)
    · rfl
    · exact x.elim
    · rfl

/-- The symmetry of the disjoint union, exchanging the two summands. -/
@[instance_reducible]
def addSymm : @SymmetricCategory (Type u) _ addMonoidal :=
  @SymmetricCategory.mk (Type u) _ addMonoidal
    (@BraidedCategory.mk (Type u) _ addMonoidal (fun a b => (Equiv.sumComm a b).toIso)
      (by
        intro a b b' g
        ext (x | x) <;> rfl)
      (by
        intro a a' f b
        ext (x | x) <;> rfl)
      (by
        intro a b c
        ext ((x | x) | x) <;> rfl)
      (by
        intro a b c
        ext (x | (x | x)) <;> rfl))
    (by
      intro a b
      ext (x | x) <;> rfl)

end TypeSum

end CategoryTheory

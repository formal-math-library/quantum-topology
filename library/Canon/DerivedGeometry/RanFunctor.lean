import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite tuples and finite subsets of a set-valued functor

The combinatorial part of the Ran space. For a functor `P` to types, the tuples of points
indexed by the non-empty finite sets form a diagram of functors, contravariant along surjections
of the index sets, and taking the set of entries of a tuple is a cocone on it whose vertex
sends an object to the non-empty finite subsets of its value.

## Main definitions

* `DerivedGeometry.FiniteSurjections`: non-empty finite sets and surjective maps.
* `DerivedGeometry.powers P`: the diagram `I ↦ P ^ I` with the diagonals.
* `DerivedGeometry.finiteSubsets P`: the non-empty finite subsets of the values of `P`.
* `DerivedGeometry.powersCocone P`: the cocone given by the sets of entries.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace DerivedGeometry

/-- The category of non-empty finite sets and surjective maps between them.

See more: gaitsgory-outline-gl2 p.31
Convention: the finite sets are all the non-empty finite types of the universe `u`; a skeleton is not chosen. -/
structure FiniteSurjections : Type (u + 1) where
  /-- The underlying set. -/
  carrier : Type u
  [finite : Finite carrier]
  [nonempty : Nonempty carrier]

namespace FiniteSurjections

instance (I : FiniteSurjections.{u}) : Finite I.carrier := I.finite

instance (I : FiniteSurjections.{u}) : Nonempty I.carrier := I.nonempty

/-- A morphism is a surjective map of the underlying sets. -/
@[ext]
structure Hom (I J : FiniteSurjections.{u}) : Type u where
  /-- The underlying map. -/
  toFun : I.carrier → J.carrier
  surjective : Function.Surjective toFun

instance : Category.{u} FiniteSurjections.{u} where
  Hom := Hom
  id I := ⟨id, Function.surjective_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.surjective.comp f.surjective⟩

end FiniteSurjections

variable {C : Type w} [Category.{v} C]

/-- The diagram of the powers of a functor `P` to types: a non-empty finite set `I` is sent to
`S ↦ (I → P S)`, and a surjection `g : J → I` to the diagonal, precomposition of tuples with
`g`, from the `I`th power to the `J`th.

See more: gaitsgory-outline-gl2 p.31 -/
def powers (P : C ⥤ Type u) : FiniteSurjections.{u}ᵒᵖ ⥤ C ⥤ Type u where
  obj I :=
    { obj S := I.unop.carrier → P.obj S
      map f := ↾fun t i => P.map f (t i)
      map_id S := by ext t i; simp
      map_comp f g := by ext t i; simp }
  map g := { app := fun S => ↾fun t => t ∘ g.unop.toFun }

/-- The non-empty finite subsets of the values of a functor `P` to types, a map acting by taking
images.

See more: gaitsgory-outline-gl2 p.31 -/
def finiteSubsets (P : C ⥤ Type u) : C ⥤ Type u where
  obj S := {T : Set (P.obj S) // T.Finite ∧ T.Nonempty}
  map f := ↾fun T => ⟨P.map f '' T.1, T.2.1.image _, T.2.2.image _⟩
  map_id S := by ext T : 3; simp
  map_comp f g := by ext T : 3; simp [Set.image_image]

/-- The set of entries of a tuple, as a cocone on the powers of `P`: its component at `I` is the
natural map from the `I`th power of `P` to the non-empty finite subsets.

See more: gaitsgory-outline-gl2 p.31 -/
def powersCocone (P : C ⥤ Type u) : Cocone (powers P) where
  pt := finiteSubsets P
  ι :=
    { app := fun I =>
        { app := fun S => ↾fun t => ⟨Set.range t, Set.finite_range t, Set.range_nonempty t⟩
          naturality := fun S T f => by
            ext t
            exact Subtype.ext (Set.range_comp (P.map f) t) }
      naturality := fun I J g => by
        ext S t
        exact Subtype.ext (g.unop.surjective.range_comp t) }

end DerivedGeometry

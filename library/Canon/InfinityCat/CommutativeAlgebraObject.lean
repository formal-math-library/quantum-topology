import Canon.InfinityCat.LaxSymmetricMonoidalFunctor

/-!
# Commutative algebra objects of a symmetric monoidal infinity-category

A symmetric monoidal infinity-category is given with a coCartesian fibration from its total
space to the nerve of the category of pointed finite sets.  A section of this fibration
chooses an object over every pointed finite set.  If the section sends the inert edges to
coCartesian edges, the object that it chooses over `{*, 1, …, n}` is the family of `n` copies
of the object `A` chosen over `{*, 1}`, and the images of the other edges are maps between
tensor powers of `A`: the image of the edge that folds `{*, 1, 2}` onto `{*, 1}` is a
multiplication on `A`, and the image of the edge out of `{*}` is a unit.  Such a section is a
commutative algebra object.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsCommutativeAlgebraObject`: a map from the
  nerve of pointed finite sets to the total space is a commutative algebra object.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

/-- A map `E` from the nerve of the category of pointed finite sets to the total space of a
symmetric monoidal infinity-category `C` is a *commutative algebra object* of `C` if `E`
followed by the map of `C` to that nerve is the identity, so that `E` is a section, and `E`
sends every inert edge to an edge that is coCartesian for the map of `C`.  An edge of the
nerve is inert if it is given by a pointed map under which each point of the target other than
the base point has exactly one preimage.

See more: groth-short-course p.58
See more: groth-short-course p.57
See more: groth-short-course p.58
Convention: a functor is a map of simplicial sets, and the condition on a section is an equality of maps; the points of `{*, 1, …, n}` other than the base point are numbered from 0 in the code. -/
def IsCommutativeAlgebraObject (C : SymmetricMonoidalInfinityCategory.{u})
    (E : NFin.{u} ⟶ C.total) : Prop :=
  E ≫ C.proj = 𝟙 _ ∧
    ∀ e : NFin.{u} _⦋1⦌, NFin.IsInertEdge e → IsCoCartesianEdge C.proj (E.app _ e)

end SymmetricMonoidalInfinityCategory

end InfinityCat

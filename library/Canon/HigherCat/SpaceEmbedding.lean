/-
Embeddings of spaces.
-/
import Canon.HigherCat.HomotopyFiberProduct
import Canon.HigherCat.WeakEquivalence

/-!
# Embeddings of spaces

A map of spaces is an embedding when each of its fibres is empty or contractible.  Spaces are
Kan complexes, the fibres are homotopy fibres, and a space is contractible when its map to the
point is a weak homotopy equivalence.

## Main definitions

* `HigherCat.IsSpaceEmbedding f`: the map `f` of Kan complexes is an embedding of spaces.
-/

universe u

open CategoryTheory Simplicial CartesianMonoidalCategory

namespace HigherCat

variable {X Y : SSet.{u}}

/-- A map `f : X ⟶ Y` of spaces is an *embedding* when every fibre of `f` is empty or
contractible: for every point `y` of `Y`, the homotopy fibre of `f` over `y`, whose points are
the pairs of a point `x` of `X` and a path in `Y` from `f x` to `y`, either has no point or
maps to the point by a weak homotopy equivalence.  Every weak homotopy equivalence is an
embedding, and an embedding is injective on path components; a map between discrete spaces is an
embedding exactly when it is injective, and the map from a space to the point exactly when the
space is empty or contractible.

See more: gepner-heine-street-roberts p.9
See more: gepner-heine-street-roberts p.14
See more: gepner-heine-street-roberts p.9
Convention: of the page's list this is item (6), embeddings of spaces, its one term for maps of spaces; the other items fix notation or name properties of morphisms of categories and of functors. Spaces are Kan complexes, fibres are homotopy fibres, contractible means weakly equivalent to the point. -/
def IsSpaceEmbedding [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y) : Prop :=
  ∀ y : Y _⦋0⦌, IsEmpty ((hoFiber f y) _⦋0⦌) ∨ IsWeakEquivalence (toUnit (hoFiber f y))

end HigherCat

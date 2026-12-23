import Canon.DerivedGeometry.ComponentsInvariant
import Canon.DerivedGeometry.InvariantAlgebra

/-!
# The algebra of components of an animated algebra

The connected components of the space of an animated algebra at one variable form a commutative
algebra, functorially in the animated algebra.

## Main definitions

* `DerivedGeometry.animatedAlgebras.piZero k`: the functor `π₀`.
* `DerivedGeometry.animatedAlgebras.piZeroChain σ`: its values along a simplex.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable (k : Type u) [CommRing k]

/-- The functor `π₀` from animated `k`-algebras to commutative `k`-algebras: an animated algebra
goes to the connected components of its space at one variable, on which the polynomials act as
operations, and a map of animated algebras to the map of components. It is left adjoint to the
functor that sends a commutative algebra to its discrete animated algebra
(`DerivedGeometry.isLeftAdjoint_piZero`), so this property determines it up to equivalence. The
discrete animated algebra of an algebra `A` goes to `A`, naturally
(`DerivedGeometry.exists_piZero_ofAlgebraFunctor_iso`).

See more: standard textbooks -/
def piZero : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k) :=
  invariantAlgebra isProductInvariant_componentsFunctor

variable {k} {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)

/-- The algebras `π₀` of the animated algebras at the vertices of a simplex, with the maps between
them; for a vertex `A` this is the algebra `π₀ A`. Its elements are the components of the space at
one variable, on which the polynomials act through their maps of spaces
(`DerivedGeometry.animatedAlgebras.exists_piZeroChain_equiv`). The maps are those that the maps of
the spaces at one variable induce on their components
(`DerivedGeometry.animatedAlgebras.exists_map_classElement`).

See more: standard textbooks -/
abbrev piZeroChain : ComposableArrows (CommAlgCat.{u} k) m.unop.len :=
  (piZero k).app m σ

end DerivedGeometry.animatedAlgebras

end

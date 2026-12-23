import Mathlib.CategoryTheory.Category.Quiv

/-!
# The free category on a graph

A graph, in the sense of a directed multigraph, is a quiver: vertices, arrows, and a source and
a target for each arrow. Mathlib has the category `Quiv` of quivers, the forgetful functor
`Quiv.forget : Cat ⥤ Quiv`, its left adjoint `Cat.free : Quiv ⥤ Cat` and the adjunction
`Quiv.adj : Cat.free ⊣ Quiv.forget`.

## Main definitions

* `CategoryTheory.Quiv.freeCategory G`: the free category on the graph `G`, the value of
  `Cat.free` at `G`.
-/

universe v u

namespace CategoryTheory

/-- The free category `F(G)` on a graph `G`, that is, on a quiver: the value at `G` of the free
category functor `F = Cat.free : Quiv ⥤ Cat`, the left adjoint of the forgetful functor
`U = Quiv.forget : Cat ⥤ Quiv` that keeps the objects and morphisms of a category as vertices
and arrows and forgets composition and identities. This is Mathlib's `Cat.free.obj G` under
another name: its objects are the vertices of `G` and its morphisms are the paths of arrows.
See more: schommer-pries-dualizability-low-dimensional p.25 -/
abbrev Quiv.freeCategory (G : Quiv.{v, u}) : Cat.{max u v, u} :=
  Cat.free.obj G

end CategoryTheory

import Canon.Geometry.Manifold.WithInclusions
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# `F`-manifolds

For a stack `F` on the site `Man_d` of `d`-dimensional manifolds without boundary, their embeddings
and their open coverings, an `F`-manifold is an object of `F`: a `d`-manifold `M` together with an
`F`-structure on it, an object of the fibre of `F` over `M`.

* `FManifold`: the `F`-manifolds of a stack `F` on `ManifoldWithInclusions d`.
-/

universe w v u

open CategoryTheory Opposite

/-- An `F`-manifold, for a stack `F` on the site `Man_d` of the `d`-dimensional manifolds with empty
boundary, the embeddings between them and their open coverings: an object of `F`, that is, a pair
`(M, s)` of a `d`-manifold `M` with empty boundary and an object `s` of the fibre `F(M)` of `F` over
`M`, which is called an `F`-structure on `M`.

See more: schommer-pries-thesis-2d-extended-tqft p.229
Convention: the site `Man_d` is `ManifoldWithInclusions d` with its open-cover topology, whose manifolds are smooth, Hausdorff and second countable and whose embeddings are the open smooth embeddings; a stack is a pseudofunctor to categories with `CategoryTheory.Pseudofunctor.IsStack`, and its fibres need not be groupoids. -/
structure FManifold {d : ℕ}
    (F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{u} d)ᵒᵖ) Cat.{v, w})
    [F.IsStack (ManifoldWithInclusions.grothendieckTopology d)] where
  /-- The underlying `d`-manifold `M`. -/
  base : ManifoldWithInclusions.{u} d
  /-- The `F`-structure `s` on the underlying manifold, an object of the fibre `F(M)`. -/
  str : F.obj ⟨op base⟩

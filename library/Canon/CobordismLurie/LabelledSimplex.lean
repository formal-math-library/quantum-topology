import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Simplices with labelled vertices

For a set `O` a labelled simplex is a simplex `⦋N⦌` with an element of `O` at each vertex. A
morphism of labelled simplices is a monotone map of vertices that respects the labels. The small
labelled simplices and their edges are in `Canon.CobordismLurie.LabelledSimplex.Category`.

## Main definitions

* `CobordismLurie.LabelledSimplex O`: the labelled simplices.
* `CobordismLurie.LabelledSimplex.instCategory`: their category.
-/

universe u

open CategoryTheory Simplicial

namespace CobordismLurie

/-- A simplex `⦋len⦌` with an element of `O` at each vertex: an object of the category `Δ_O` of
simplices with vertices labelled in `O`, that is of the category of simplices of the nerve of the
indiscrete category on `O`.

See more: standard textbooks -/
structure LabelledSimplex (O : Type u) : Type u where
  /-- The dimension. -/
  len : ℕ
  /-- The label of each vertex. -/
  vert : Fin (len + 1) → O

namespace LabelledSimplex

variable {O : Type u}

/-- The category `Δ_O` of simplices with vertices labelled in `O`: a morphism is a map of simplices
that carries every vertex to a vertex with the same label.

See more: standard textbooks -/
instance instCategory : Category.{0} (LabelledSimplex O) where
  Hom s t := {θ : (⦋s.len⦌ : SimplexCategory) ⟶ ⦋t.len⦌ //
    ∀ i, t.vert (θ.toOrderHom i) = s.vert i}
  id s := ⟨𝟙 _, fun _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => (g.2 (f.1.toOrderHom i)).trans (f.2 i)⟩

end LabelledSimplex

end CobordismLurie

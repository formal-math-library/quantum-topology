/-
Surfaces cut into triangles with three colours of vertices.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Logic.Relation
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Flag complexes

A flag complex cuts a surface into triangles with one vertex of each of three colours, each
triangle having one neighbour across each of its edges, of the other sign.  The barycentric
subdivision of a pattern of triangles is one: the colour of a centre is its dimension.

## Main definitions

* `FieldTheoryResults.Orbifold.FlagComplex X F`: flag complexes on `X` with the triangles `F`.
* `FieldTheoryResults.Orbifold.FlagComplex.Around`: neighbours across the edges through a point.
-/

open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Triangles with one vertex of each colour, glued across the edge opposite each colour to a
triangle of the other sign, and to no others, so that a simplex is known by its vertices. -/
structure FlagComplex (X : Type) [TopologicalSpace X] (F : Type) where
  /-- The triangles. -/
  tri : F → C(stdSimplex ℝ (Fin 3), X)
  /-- The neighbour across the edge opposite a colour. -/
  adj : Fin 3 → F → F
  /-- The sign of a triangle. -/
  positive : F → Bool
  /-- Neighbours are mutual. -/
  adj_adj : ∀ j f, adj j (adj j f) = f
  /-- Neighbours have opposite signs. -/
  positive_adj : ∀ j f, positive (adj j f) = !positive f
  /-- The triangles cover the space. -/
  surjective : ∀ x, ∃ f y, tri f y = x
  /-- Points are identified across the edges that contain them, with their coordinates. -/
  eq_iff : ∀ f g y y', tri f y = tri g y' ↔
    y = y' ∧ EqvGen (fun a b => ∃ j, (y : Fin 3 → ℝ) j = 0 ∧ adj j a = b) f g
  /-- Triangles with the same vertices at a point agree there. -/
  simplicial : ∀ f g (y : stdSimplex ℝ (Fin 3)),
    (∀ a, y a ≠ 0 → tri f (stdSimplex.vertex a) = tri g (stdSimplex.vertex a)) →
      tri f y = tri g y

namespace FlagComplex

variable {X : Type} [TopologicalSpace X] {F : Type} (K : FlagComplex X F)

/-- Neighbours across one of the edges that contain a point with the given coordinates. -/
def Around (y : stdSimplex ℝ (Fin 3)) (f g : F) : Prop :=
  ∃ j, y j = 0 ∧ K.adj j f = g

/-- The points of two triangles agree exactly when the triangles are joined around them. -/
theorem tri_eq_tri_iff {f g : F} {y y' : stdSimplex ℝ (Fin 3)} :
    K.tri f y = K.tri g y' ↔ y = y' ∧ EqvGen (K.Around y) f g :=
  K.eq_iff f g y y'

end FlagComplex

end FieldTheoryResults.Orbifold

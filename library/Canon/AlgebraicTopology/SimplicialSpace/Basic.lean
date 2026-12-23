import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Simplicial spaces

A simplicial space is a simplicial object of the category of topological spaces: a functor from
the opposite of the category `Δ` of combinatorial simplices (objects `[n]` for `n ≥ 0`, morphisms
the nonstrictly increasing maps) to topological spaces and continuous maps.
-/

universe u

/-- A simplicial space: a simplicial object of the category `TopCat` of topological spaces and
continuous maps, that is, a functor `SimplexCategoryᵒᵖ ⥤ TopCat`, where `SimplexCategory` has the
objects `[n]`, `n ≥ 0`, and the nonstrictly increasing maps `{0 < ⋯ < m} → {0 < ⋯ < n}` as
morphisms `[m] ⟶ [n]`.
See more: lurie-classification-tft-cobordism-hypothesis p.27
See more: lurie-classification-tft-cobordism-hypothesis p.26 -/
abbrev SimplicialSpace : Type (u + 1) :=
  CategoryTheory.SimplicialObject TopCat.{u}

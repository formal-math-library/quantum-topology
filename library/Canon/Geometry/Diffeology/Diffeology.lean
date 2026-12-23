/-
Diffeologies on a set.
-/
import Mathlib.Geometry.Diffeology.Basic

/-!
# Diffeologies

A diffeology on a set `X` singles out, among the maps into `X` from open subsets of the spaces
`ℝⁿ`, a class of plots that contains the constant maps, is closed under composition with smooth
maps between such open subsets, and is determined locally.  Mathlib has this structure as
`DiffeologicalSpace`, recording only the plots defined on the whole of `ℝⁿ`, which determine the
others; this file names it.

## Main definitions

* `Diffeology`: the type of diffeologies on a set.
-/

universe u

/-- A diffeology on a set `X`: a class of maps from the spaces `ℝⁿ` to `X`, called plots, that
contains the constant maps, is closed under composition with smooth maps `ℝᵐ → ℝⁿ`, and contains
every map that is locally a plot.  A set with a diffeology is a diffeological space.

See more: schommer-pries-invertible-tft p.16
Convention: this is Mathlib's `DiffeologicalSpace X`, whose plots have the whole of `ℝⁿ`, in the form `EuclideanSpace ℝ (Fin n)`, as domain; a map `U → X` on an open subset `U` of `ℝⁿ` is a plot when its composites with the smooth maps `ℝᵐ → ℝⁿ` with values in `U` are plots, and the diffeology also records the topology on `X` that the plots determine. -/
abbrev Diffeology (X : Type u) : Type u :=
  DiffeologicalSpace X

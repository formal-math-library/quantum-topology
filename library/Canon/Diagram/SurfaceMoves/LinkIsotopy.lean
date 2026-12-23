/-
Isotopy of link diagrams on a surface.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Basic

/-!
# Isotopy of link diagrams on a surface

In a marked diagram the marked corner at a vertex says which of the two branches passes over.
The opposite corner says the same.  So two marked diagrams with the same curves, whose marked
corners are equal or opposite at every vertex, are one and the same link diagram.

This file states isotopy of link diagrams in terms of marked diagrams: isotopy of marked diagrams,
up to replacing marked corners by the opposite corners.

## Main definition

* `ComplementaryLemmas.LinkIsotopicVia`: an isotopy of the surface carries one link diagram onto
  another, matching their components by a given bijection.
-/

open scoped Manifold ContDiff

namespace ComplementaryLemmas

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' : ℕ}

/-- An isotopy of the surface `F` carries the link diagram given by the marked diagram `D` onto
the link diagram given by the marked diagram `D'`, the `i`-th component onto the `e i`-th
component: it carries the curves of `D` onto those of `D'`, and at every vertex the upper branch
onto the upper branch.

In terms of marked corners, the isotopy carries `D` onto a marked diagram `Z` which has the curves
of `D'` and at every vertex the marked corner of `D'` or the opposite corner. -/
def LinkIsotopicVia (D : MarkedDiagram J F n) (e : Fin n ≃ Fin n') (D' : MarkedDiagram J F n') :
    Prop :=
  ∃ Z : MarkedDiagram J F n', D.IsotopicVia e Z ∧ Z.FlipEquivalent D'

end ComplementaryLemmas

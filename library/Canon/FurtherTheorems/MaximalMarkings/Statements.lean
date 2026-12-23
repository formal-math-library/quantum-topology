/-
The Lego–Teichmüller game: connectedness for every surface.
-/
import Canon.FurtherTheorems.MaximalMarkings
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Lego–Teichmüller game on every surface

* `FurtherTheorems.MaximalMarkings.moves_connected`: the complex of maximal markings is connected, also
  for spheres with at most two holes and for the closed torus, and so is the part of it that
  consists of the subdivisions of a marking.
-/

open scoped Manifold ContDiff
open Surface

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Bakalov and Kirillov: connectedness for every surface.**  The complex of the maximal markings
of an e-surface, with the elementary moves as edges, is connected.  The surface may be any: a closed
torus, a sphere with at most two holes, or one with several components.

Moreover, any two maximal subdivisions of a marking `m`, maximal or not, are joined by a path of
Z-, F- and A-moves and their inverses that runs through maximal subdivisions of `m`.

Catalogue: qt-thm-w-part-moore-seiberg-modular-functor-1
See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: the complex is connected when its graph is, so cells are left out; the second claim is part 1 of the lemma on this page, by which the source proves the theorem. -/
theorem moves_connected (X : ESurface I S) : (SimpleGraph.fromEdgeSet (moves X)).Connected ∧
    ∀ m : subdivisionOrder X,
      ((SimpleGraph.fromEdgeSet (cutMoves X)).induce (subdivisions m)).Preconnected :=
  sorry

end FurtherTheorems.MaximalMarkings

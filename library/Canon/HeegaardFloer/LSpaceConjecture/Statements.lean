/-
L-spaces, orderable fundamental groups and taut foliations: statements.
-/
import Canon.Geometry.Manifold.Orientation
import Canon.HeegaardFloer.LSpace
import Canon.Manifold3.GraphManifold
import Canon.OrderedGroup.Orderable
import Canon.Topology.Pseudogroup.Taut.OneTransversal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Data.List.TFAE
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The L-space conjecture and its known cases

For a closed, connected, orientable three-manifold `Y` that is a rational homology sphere: the
conjecture of Boyer, Gordon and Watson, completed by Juhász, that for irreducible `Y` not being an
L-space, having a left-orderable fundamental group and having a co-orientable taut foliation are
equivalent; the theorem that a co-orientable taut foliation keeps `Y` from being an L-space; and
the two equivalences for graph manifolds.

Left-orderable asks here that the group be non-trivial.  The regularity of the foliations is the
one of each statement: smooth in the conjecture, `C¹` leaves with a continuous tangent plane
field in the obstruction, continuous for graph manifolds.

## Main statements

* `HeegaardFloer.lSpace_conjecture`
* `HeegaardFloer.not_isLSpace_of_isTaut`
* `HeegaardFloer.not_isLSpace_iff_leftOrderable_of_isGraphManifold`
* `HeegaardFloer.not_isLSpace_iff_topologicallyTaut_of_isGraphManifold`
-/

namespace HeegaardFloer

open scoped Manifold ContDiff
open Topology.Pseudogroup

universe u

/-- **The L-space conjecture.**  For a closed, connected, orientable, irreducible three-manifold
`Y` with finite first homology the following are equivalent: `Y` is not an L-space; the
fundamental group is non-trivial and left-orderable; `Y` has a smooth foliation of codimension
one with a transverse orientation and a closed curve transverse to the leaves that meets every
leaf.

Catalogue: qt-thm-w-l-space-conjecture-three-way-equivalence
First proved or stated (we believe): Boyer–Gordon–Watson (2013), On L-spaces and left-orderable fundamental groups; Juhász (2015), A survey of Heegaard Floer homology (foliation part). -/
theorem lSpace_conjecture (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hirr : Manifold3.IsIrreducible Y) (x : Y) :
    List.TFAE
      [¬ IsLSpace Y,
        Nontrivial (FundamentalGroup Y x) ∧ Group.LeftOrderable (FundamentalGroup Y x),
        ∃ F : CodimensionFoliation 3 1 Y, IsSmoothFoliation (𝓡 3) F ∧ IsCoorientable F ∧
          IsTautWithOneTransversal (𝓡 3) F] :=
  sorry

/-- **Co-orientable taut foliations obstruct L-spaces.**  Let `Y` be a closed, connected,
orientable three-manifold with finite first homology, irreducible or not, with a co-orientable
taut foliation of codimension one that has `C¹` leaves and a continuous tangent plane field.
Then `Y` has hat Heegaard Floer homology, each has dimension over the field with two elements
greater than `|H₁(Y; ℤ)|`, and `Y` is not an L-space.  No orientation of `Y` enters.

Catalogue: qt-thm-w-co-orientable-taut-foliations-obstruct-l-spaces
First proved or stated (we believe): Ozsváth–Szabó (2004), Holomorphic disks and genus bounds (smooth case); extended to C^0 foliations by Bowden (2016), Approximating C^0-foliations by contact structures, and independently Kazez–Roberts (2017), C^0 approximations of foliations. -/
theorem not_isLSpace_of_isTaut (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (F : CodimensionFoliation 3 1 Y) (hco : IsCoorientable F) (htaut : IsTaut (𝓡 3) F) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V) ∧
      (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V], IsHatHomology Y V →
        Manifold3.firstHomologyOrder Y < Module.finrank (ZMod 2) V) ∧
      ¬ IsLSpace Y :=
  sorry

/-- **Graph manifolds: left-orderability.**  A closed, connected, orientable, irreducible graph
manifold with finite first homology fails to be an L-space exactly when its
fundamental group is non-trivial and left-orderable.

Catalogue: qt-thm-w-graph-manifolds-non-l-space-iff-left-orderable-f
First proved or stated (we believe): Hanselman, Rasmussen, Rasmussen, Watson (2015), L-spaces, taut foliations, and graph manifolds; Boyer, Clay (2014), Foliations, orders, representations, L-spaces and graph manifolds (foliation iff left-orderable, used in combination); Boyer, Clay (2015), Slope detection, foliations in graph manifolds, and L-spaces (left-orderable implies non-L-space). -/
theorem not_isLSpace_iff_leftOrderable_of_isGraphManifold (Y : Type u) [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hirr : Manifold3.IsIrreducible Y) (hgraph : Manifold3.IsGraphManifold Y) (x : Y) :
    ¬ IsLSpace Y ↔
      Nontrivial (FundamentalGroup Y x) ∧ Group.LeftOrderable (FundamentalGroup Y x) :=
  sorry

/-- **Graph manifolds: taut foliations.**  A closed, connected, orientable, irreducible graph
manifold with finite first homology fails to be an L-space exactly when it carries
a continuous foliation of codimension one that is transversely oriented and whose every leaf
meets a closed curve topologically transverse to it.

Catalogue: qt-thm-w-graph-manifolds-non-l-spaces-are-exactly-those-w
First proved or stated (we believe): Hanselman, Rasmussen, Rasmussen, Watson (2015), L-spaces, taut foliations, and graph manifolds; Boyer, Clay (2015), Slope detection, foliations in graph manifolds, and L-spaces (foliation implies non-L-space); S. D. Rasmussen (2015), L-space intervals for graph manifolds and cables (independent proof that non-L-space implies foliation). -/
theorem not_isLSpace_iff_topologicallyTaut_of_isGraphManifold (Y : Type u) [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hirr : Manifold3.IsIrreducible Y) (hgraph : Manifold3.IsGraphManifold Y) :
    ¬ IsLSpace Y ↔ ∃ F : CodimensionFoliation 3 1 Y, IsCoorientable F ∧ IsTopologicallyTaut F :=
  sorry

end HeegaardFloer

import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Weak homotopy equivalences of simplicial sets by realization

A map of simplicial sets is a weak homotopy equivalence when its geometric realization is one: a
continuous map that is bijective on path components and on all homotopy groups at all base points.

`SSet.IsWeakEquivalence` tests a map of simplicial sets on homotopy classes of maps into Kan
complexes, without spaces. The test file of this definition shows that the two agree.

## Main definition

* `FurtherNotions.IsRealizationEquivalence f`: the geometric realization of the map `f` of simplicial
  sets is a weak homotopy equivalence of topological spaces.
-/

universe u

open CategoryTheory

namespace FurtherNotions

/-- A map `f` of simplicial sets is a *weak homotopy equivalence* if its geometric realization
`|f| : |X| → |Y|` is a weak homotopy equivalence of topological spaces: it induces a bijection on
path components and, at every base point of `|X|`, bijections on all homotopy groups.

See more: antieau-elmanto-primer-unstable-motivic p.15
See more: schwede-symmetric-spectra p.429
See more: hss-symmetric-spectra p.10
See more: antieau-elmanto-primer-unstable-motivic p.15 -/
def IsRealizationEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  (SSet.toTop.map f).hom.IsWeakHomotopyEquiv

end FurtherNotions

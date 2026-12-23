/-
Topological spaces that carry a complete hyperbolic structure of finite volume.
-/
import Canon.Hyperbolic.Manifold
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Complete hyperbolic structures of finite volume

A topological space carries a complete hyperbolic structure of finite volume when it is
homeomorphic to the orbit space `H³/Γ` of hyperbolic 3-space by a discrete torsion-free group `Γ`
of orientation-preserving isometries, the quotient having finite hyperbolic volume. The
complements of the figure-eight knot, of the Whitehead link and of the Borromean rings in the
3-sphere are spaces of this kind.

## Main definitions

* `Hyperbolic.CarriesFiniteVolumeStructure Y`: the space `Y` carries a complete hyperbolic
  structure of finite volume.
-/

open scoped ENNReal

namespace Hyperbolic

/-- The topological space `Y` carries a complete hyperbolic structure of finite volume: `Y` is
homeomorphic to the orbit space `H³/Γ` of hyperbolic 3-space by a group `Γ` of
orientation-preserving isometries that is discrete and torsion-free, and the hyperbolic volume of
`H³/Γ` is finite.

The group and the homeomorphism are the data of a `CompleteStructure` on `Y`, which also records
that `Γ` acts freely and properly discontinuously; for a group of orientation-preserving
isometries this says the same as discreteness and absence of torsion. Here `Γ` is discrete when
the matrices of `SL(2, ℂ)` whose Möbius transformations lie in `Γ` form a discrete subgroup, and
`Γ` is torsion-free when its only element of finite order is the identity.

See more: standard textbooks
Convention: the orientation-preserving isometries of H³ are the Poincaré extensions of Möbius transformations, the image of SL(2, ℂ), and Γ is called discrete when its preimage in SL(2, ℂ) is a discrete subgroup. -/
def CarriesFiniteVolumeStructure (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ S : CompleteStructure Y, S.Γ ≤ orientationPreserving ∧
    DiscreteTopology (S.Γ.comap moebius) ∧ (∀ g ∈ S.Γ, IsOfFinOrder g → g = 1) ∧ S.volume < ⊤

end Hyperbolic

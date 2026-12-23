/-
The second homotopy group of an irreducible orientable 3-manifold, in every universe.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo
import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy

/-!
# Irreducible 3-manifolds have trivial second homotopy

A compact smooth manifold is small, so the theorem of the other part of the library, which is the sphere
theorem for a piecewise-linear model, applies to manifolds in every universe.

## Main results

* `Manifold3.IsIrreducible.subsingleton_piTwo`: the second homotopy groups vanish.
* `Manifold3.IsIrreducible.subsingleton_piTwo_cover`: so do those of a covering space.
-/

open scoped Manifold ContDiff Topology Topology.Homotopy

universe u

namespace Manifold3

/-- A compact orientable irreducible smooth 3-manifold, with or without boundary, has trivial
second homotopy groups. -/
theorem IsIrreducible.subsingleton_piTwo {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hirr : IsIrreducible M) (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (x : M) :
    Subsingleton (π_ 2 M x) := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have := e.isManifold_pullback (𝓡∂ 3) ∞
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hor' : Canon.IsOrientableManifold 3 M :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor
  have hirr' : Canon.IsIrreducible M := hirr.toOther
    (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨‹_›, ‹_›, ⟨‹_›⟩⟩)
  exact Canon.subsingleton_piTwo_of_homeomorph e
    ((hirr'.of_homeomorph e.symm).subsingleton_piTwo (hor'.of_homeomorph e.symm) _)

/-- The covering spaces of a compact orientable irreducible smooth 3-manifold have trivial second
homotopy groups. -/
theorem IsIrreducible.subsingleton_piTwo_cover {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hirr : IsIrreducible M) (hor : Manifold.IsOrientableB (𝓡∂ 3) M) {E : Type*}
    [TopologicalSpace E] {p : E → M} (hp : IsCoveringMap p) (e : E) :
    Subsingleton (π_ 2 E e) :=
  have := hirr.subsingleton_piTwo hor (p e)
  hp.subsingleton_homotopyGroup_total one_le_two e

end Manifold3

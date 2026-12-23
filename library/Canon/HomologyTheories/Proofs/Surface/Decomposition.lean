/-
Every finitary topological surface is built from disks.
-/
import Canon.Lemmas.Surface.ClosedTypes.Classification
import Canon.HomologyTheories.Proofs.Surface.Completion
import Canon.HomologyTheories.Proofs.Surface.Components
import Canon.HomologyTheories.Proofs.Surface.Crosscap
import Canon.HomologyTheories.Proofs.Surface.Ends
import Canon.HomologyTheories.Proofs.Surface.Standard
import Canon.Lemmas.Cluster.MutationFinite.BorderedSurface
import Canon.Lemmas.FactorizationHomology.Finitary

/-!
# Finitary surfaces are built from disks

A finitary topological `2`-manifold has finitely many components.  Each has finitely many ends,
all of them charted by the punctured plane, so it is a closed surface with finitely many points
removed, and the classification of closed surfaces reduces it to the standard surfaces and the
spheres with crosscaps, which are built from disks: they are glued from planes by finite
disjoint unions and collar-gluings.

## Main results

* `HomologyTheories.IsBuiltFromDisks.of_compl_finite`: a connected closed surface less finitely
  many points is built from disks.
* `HomologyTheories.isBuiltFromDisks_mfld`: every finitary surface is built from disks.

See more: Ayala, Francis, *Factorization homology of topological manifolds*, proof of
Theorem 3.24, where the induction runs over a handle decomposition.
-/

universe u v

open Set Topology FactorizationHomology

namespace HomologyTheories

namespace IsBuiltFromDisks

/-- A connected closed surface with finitely many points removed is built from disks. -/
theorem of_compl_finite (Y : Type v) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace ℂ Y] {P : Set Y} (hP : P.Finite) :
    IsBuiltFromDisks.{u} ↥Pᶜ := by
  obtain ⟨b, g, h⟩ := Surface.exists_closedType Y
  cases b with
  | true => exact of_isOfType (Surface.IsOfType.compl_finite h hP)
  | false => exact of_isNonorientableOfGenus h hP

/-- A connected finitary surface is built from disks. -/
theorem of_isFinitaryManifold {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    (hX : IsFinitaryManifold 2 X) : IsBuiltFromDisks.{u} X := by
  have := hX.1
  have := hX.locallyCompactSpace
  have := hX.secondCountableTopology
  have hc := hasPlaneCharts_of_isFinitaryManifold hX
  obtain ⟨C, hC, hkill⟩ := exists_isCompact_killsLoops.{u, u} hX
  obtain ⟨ι, _, e, he⟩ := exists_isEndCharts hc hC hkill
  obtain ⟨Y, _, _, _, _, _, P, hP, ⟨φ⟩⟩ := exists_completion hc he
  exact congr φ.symm (of_compl_finite Y hP)

end IsBuiltFromDisks

/-- **Every finitary surface is built from disks** by finite disjoint unions and
collar-gluings. -/
theorem isBuiltFromDisks_mfld (M : Mfld.{u} 2) : IsBuiltFromDisks.{u, u} M := by
  obtain ⟨k, V, hV, hd, hc, hp⟩ := exists_isClopen_isConnected_cover M.2
  refine IsBuiltFromDisks.of_isClopen_cover hV hd hc fun i => ?_
  have : ConnectedSpace (V i) := Subtype.connectedSpace (hp i).1
  exact IsBuiltFromDisks.of_isFinitaryManifold (hp i).2

end HomologyTheories

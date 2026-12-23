/-
A triangulation of a cut surface with a band along the rim.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceTriangulation
import Canon.Lemmas.Combinatorics.FinePattern.Band.CliqueComplex
import Canon.Lemmas.Combinatorics.FinePattern.Band.Square

/-!
# Triangulations with a band

A triangulation of the surface of a cut by a flag complex whose boundary is the rim has a band
along it.  One is wanted with the traces of the cut space on edges with one end on the rim at
most, the members chosen in the fans as early as any trace edge there, so that in each square of
the band the traces leave the corner before it only, and with the marked points of the rim and
the new vertices among its vertices.

## Main definitions

* `Manifold3.Pattern.Cut.BandTriangulation`: such a triangulation.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'}

/-- A flag triangulation of the surface of a cut with a band along the rim, fit for the traces. -/
structure Cut.BandTriangulation (c : Cut m m') (P : Set X) where
  /-- The vertices. -/
  Base : Type
  /-- There are finitely many. -/
  fintype : Fintype Base
  /-- Their equality is decidable. -/
  decEq : DecidableEq Base
  /-- The graph. -/
  graph : SimpleGraph Base
  /-- The corners of the band. -/
  Corner : Type
  /-- There are finitely many. -/
  cornerFintype : Fintype Corner
  /-- The vertex at a corner. -/
  cornerVertex : Corner → Base
  /-- The successor along the rim. -/
  succ : Equiv.Perm Corner
  /-- The collar. -/
  collar : Collar graph cornerVertex succ
  /-- The cliques triangulate the surface. -/
  e : (cliqueComplex graph).stdRealization ≃ₜ c.C.surface
  /-- The boundary is the rim. -/
  rim_eq : Subtype.val '' (e '' {y | ∃ x, (y : Base → ℝ) ∈
      closedFace {cornerVertex x, cornerVertex (succ x)}}) = c.C.surface ∩ boundary 3 X
  /-- The trace edges. -/
  T : Set (Finset Base)
  /-- They are edges. -/
  mem_T : ∀ s ∈ T, ∃ a d, graph.Adj a d ∧ s = {a, d}
  /-- No two corners are the ends of one. -/
  corner_T : ∀ s ∈ T, ∀ x x', cornerVertex x ∈ s → cornerVertex x' ∈ s → x = x'
  /-- The chosen member of a fan comes no later than a trace edge. -/
  start_le : ∀ x, ∀ i ≤ (collar.fan x).len, {cornerVertex x, (collar.fan x).vertex i} ∈ T →
    collar.start x ≤ i
  /-- The traces of the cut space. -/
  traces_eq : m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪
    c.q ⁻¹' (Subtype.val '' (e '' complexPart T))
  /-- New vertices on the surface are vertices. -/
  vertices_mem : c.q '' (m'.vertices ∩ (c.A ∪ c.B)) ⊆
    range fun i => (e ((cliqueComplex graph).vertex i) : X)
  /-- The marked points of the rim are vertices. -/
  marks_mem : P ∩ (c.C.surface ∩ boundary 3 X) ⊆
    range fun i => (e ((cliqueComplex graph).vertex i) : X)

instance {c : Cut m m'} {P : Set X} (M : c.BandTriangulation P) : Fintype M.Base := M.fintype

instance {c : Cut m m'} {P : Set X} (M : c.BandTriangulation P) : DecidableEq M.Base := M.decEq

instance {c : Cut m m'} {P : Set X} (M : c.BandTriangulation P) : Fintype M.Corner :=
  M.cornerFintype

end Manifold3.Pattern

end

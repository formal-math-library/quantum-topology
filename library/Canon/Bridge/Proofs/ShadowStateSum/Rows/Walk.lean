import Canon.Topology.PiecewiseLinear.Shadow.GermFrame
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The positive walk in the links of a triangulated shadow

An orientation of the regions directs every arc of the link of a vertex: from `x` to `y` when the
triangle `v, x, y` is positive.  At the node of an edge that is not singular one arc arrives and
one leaves.  So a sector of the link is the chain of nodes that the positive walk meets before a
singular one, and the link of a vertex off the singular graph is one cycle of this walk.

## Main definitions

* `Canon.ShadowRow.IsRegularEdge`: the edges that are not singular.
* `Canon.ShadowRow.nextPoint`, `Canon.ShadowRow.prevPoint`, `Canon.ShadowRow.chainPoint`: the
  walk.
* `Canon.ShadowRow.sectorLength`, `Canon.ShadowRow.discStart`, `Canon.ShadowRow.discLength`: the
  sectors and the cycles.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex

namespace Canon.ShadowRow

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- Two points spanning an edge that is not singular. -/
def IsRegularEdge (T : SimplicialComplex ℝ E) (v y : E) : Prop :=
  v ≠ y ∧ {v, y} ∈ T.faces ∧ ¬T.IsSingularEdge v y

omit [DecidableEq E] in
theorem isSingularEdge_swap {v y : E} (h : T.IsSingularEdge v y) : T.IsSingularEdge y v := by
  obtain ⟨hne, h3⟩ := h
  refine ⟨hne.symm, ?_⟩
  convert h3 using 5 with t
  tauto

theorem IsRegularEdge.swap {v y : E} (h : IsRegularEdge T v y) : IsRegularEdge T y v :=
  ⟨h.1.symm, Finset.pair_comm v y ▸ h.2.1, fun hs ↦ h.2.2 (isSingularEdge_swap hs)⟩

variable (ε : T.RegionOrientation)

open Classical in
/-- The node after `y` on the positive walk round `v`, and `y` itself where there is none. -/
def nextPoint (v y : E) : E :=
  if h : ∃ z, ε.toFun ![v, y, z] = 1 then h.choose else y

open Classical in
/-- The node before `y` on the positive walk round `v`, and `y` itself where there is none. -/
def prevPoint (v y : E) : E :=
  if h : ∃ z, ε.toFun ![v, z, y] = 1 then h.choose else y

/-- The walk round `v` through `x` and then `y`. -/
def chainPoint (v x y : E) : ℕ → E
  | 0 => x
  | k + 1 => (nextPoint ε v)^[k] y

open Classical in
/-- The number of nodes from `y` on before the walk round `v` meets a singular one. -/
def sectorLength (v y : E) : ℕ :=
  if h : ∃ m, T.IsSingularEdge v ((nextPoint ε v)^[m] y) then Nat.find h else 0

open Classical in
/-- A node of the link of a vertex off the singular graph, chosen to start its cycle. -/
def discStart (T : SimplicialComplex ℝ E) (v : E) : E :=
  if h : ∃ x, IsRegularEdge T v x then h.choose else v

/-- The length of the cycle of a vertex off the singular graph. -/
def discLength (v : E) : ℕ :=
  Function.minimalPeriod (nextPoint ε v) (discStart T v)

end Canon.ShadowRow

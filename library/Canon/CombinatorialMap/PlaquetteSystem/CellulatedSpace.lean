/-
The space that a plaquette system cellulates.
-/
import Canon.CombinatorialMap.PlaquetteSystem
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions
import Mathlib.Data.Real.Basic

/-!
# The space cellulated by a plaquette system

When a plaquette system is the resolved and framed one-skeleton of a cellulation with the loops
of the two-cells, the barycentric subdivision of the cellulation has one tetrahedron for each
flag: a vertex, an edge at it, a two-cell along the edge and a three-cell on a side of it. Such a
flag is a point of a curve on the middle of an edge, seen from a hexagon, with one of the two
sides of the curve there. The tetrahedra of flags that differ in one of the four entries share
the facet opposite to that entry, and the space is obtained by these identifications.

## Main definitions

* `CombinatorialMapB.PlaquetteSystem.Flag`: the flags.
* `CombinatorialMapB.PlaquetteSystem.cellulatedSpace`: the space glued from their tetrahedra.
* `CombinatorialMapB.PlaquetteSystem.toCellulatedSpace`: the point with given coordinates.
-/

namespace CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

namespace PlaquetteSystem

variable (L : Γ.PlaquetteSystem P)

/-- The flags: a point of a curve on the middle of an edge as seen from the hexagon at one of
its ends, and the side after it (`true`) or before it (`false`), counted counterclockwise. -/
abbrev Flag : Type u :=
  {x : Γ.SidePoint L.mid L.corner // x.2.1 = false} × Bool

/-- The other flag with the same edge, two-cell and three-cell: at the other end of the edge,
where the two sides change places. -/
def otherEnd : L.Flag → L.Flag
  | (⟨⟨d, false, top, i⟩, _⟩, side) => (⟨joinPoint ⟨d, false, top, i⟩, rfl⟩, !side)
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- One step along a curve away from a corner: across the corner and along the next chord, after
which the side has changed places; at the middle of an edge there is no step. -/
def cornerStep (y : Γ.SidePoint L.mid L.corner × Bool) : Γ.SidePoint L.mid L.corner × Bool :=
  if y.1.2.1 then (L.chord (joinPoint y.1), !y.2) else y

/-- The other flag with the same vertex, two-cell and three-cell: along the curve, across any
corners, to the next middle of an edge. -/
noncomputable def otherEdge (f : L.Flag) : L.Flag :=
  let y := L.cornerStep^[Nat.card (Γ.SidePoint L.mid L.corner)] (L.chord f.1.1, !f.2)
  if h : y.1.2.1 = false then (⟨y.1, h⟩, y.2) else f

/-- The other flag with the same vertex, edge and three-cell: the neighbouring point on the
circle round the edge, which runs counterclockwise on either sheet and passes from the last
point of one sheet to the last of the other and from the first to the first. -/
def otherCell : L.Flag → L.Flag
  | (⟨⟨d, false, top, i⟩, _⟩, true) =>
    if h : (i : ℕ) + 1 < L.mid (Γ.edge d) top then
      (⟨⟨d, false, top, ⟨i + 1, h⟩⟩, rfl⟩, false)
    else if h' : 0 < L.mid (Γ.edge d) (!top) then
      (⟨⟨d, false, !top, ⟨L.mid (Γ.edge d) (!top) - 1, Nat.sub_lt h' Nat.one_pos⟩⟩, rfl⟩, true)
    else (⟨⟨d, false, top, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩⟩, rfl⟩, false)
  | (⟨⟨d, false, top, i⟩, _⟩, false) =>
    if 0 < (i : ℕ) then
      (⟨⟨d, false, top, ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩, rfl⟩, true)
    else if h' : 0 < L.mid (Γ.edge d) (!top) then
      (⟨⟨d, false, !top, ⟨0, h'⟩⟩, rfl⟩, false)
    else
      (⟨⟨d, false, top, ⟨L.mid (Γ.edge d) top - 1,
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩⟩, rfl⟩, true)
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The four changes of a flag: of its vertex, its edge, its two-cell and its three-cell. -/
noncomputable def change : Fin 4 → L.Flag → L.Flag :=
  ![L.otherEnd, L.otherEdge, L.otherCell, fun f => (f.1, !f.2)]

/-- The space cellulated by a plaquette system: one tetrahedron for each flag, its vertices
standing for the barycentres of the vertex, the edge, the two-cell and the three-cell, glued to
the tetrahedron of the flag that differs in the entry `i` along the facet opposite to the
vertex `i`.

See more: kbs-three-dimensional-topological p.3
Convention: a topological space: the quotient topology on the tetrahedra of the barycentric subdivision of the cellulation, glued by their barycentric coordinates; meant for cellulations. -/
def cellulatedSpace : TopCat.{u} :=
  TopCat.of (Quot fun a b : Σ _ : L.Flag, stdSimplex ℝ (Fin 4) =>
    ∃ i, b.1 = L.change i a.1 ∧ a.2 = b.2 ∧ (a.2 : Fin 4 → ℝ) i = 0)

/-- The point of the cellulated space with barycentric coordinates `t` in the tetrahedron of the
flag `f`. -/
def toCellulatedSpace (f : L.Flag) (t : stdSimplex ℝ (Fin 4)) : L.cellulatedSpace :=
  Quot.mk _ ⟨f, t⟩

end PlaquetteSystem

end CombinatorialMapB

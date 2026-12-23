/-
Strings in the bulk of a Walker–Wang model.
-/
import Canon.FurtherNotions.BoundaryStrings.Region
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Canon.FurtherNotions.BoundaryStrings.Subsystem

/-!
# Strings in the bulk of a Walker–Wang model

A string in the bulk of a three-manifold goes from three-cell to three-cell, through the two-cells
between them. On the boundary surface of the thickened one-skeleton it goes through a two-cell where
it crosses its curve. A model is called confined in the bulk if every string with a non-trivial
label violates the two-cells that it threads: then the energy of the string grows with its length.

## Main definitions

* `FurtherTheorems.WalkerWang.IsTransparent`: the labels that braid trivially with all labels.
* `FurtherTheorems.WalkerWang.BulkPath`: the paths of strings in the bulk, with the two-cells that they
  thread.
* `FurtherTheorems.WalkerWang.IsBulkConfined`: the strings violate the two-cells that they thread.
-/

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

universe u

/-- A label `s` is transparent if it braids trivially with every label: the double exchange of `s`
with `a` is the identity on all their splitting spaces. These are the labels whose open strings in
the bulk cost energy at their ends only, however long they are
(`FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_bulk_iff`).

See more: rowell-wang-math-tqc p.12 ; kbs-three-dimensional-topological p.33
Convention: for the simple objects of a braided fusion category, in coordinates. -/
def IsTransparent {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
    (s : M) : Prop :=
  ∀ a c, B.R s a c * B.R a s c = 1

section

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*}

/-- The path steps sideways over the point `w` on the middle of an edge, from one side of it to the
other. -/
def StepsOver {K : PlaquetteCurves Γ Q} (C : StringPath K)
    (w : Γ.SidePoint K.mid K.corner) : Prop :=
  ∃ x y, [x, y] <:+: C.start :: (C.inner ++ [C.stop]) ∧ ∃ d top i j, ∃ k ∈ Set.uIoo i j,
    K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩ ∧ w = ⟨d, false, top, k⟩

/-- A path of a string in the bulk of a lattice with the curves `L` of its two-cells. It is drawn in
a family `K` of disjoint curves that consists of those of the two-cells, in which `i p` is the curve
of the two-cell `p`, and of others along which the path runs. Where it steps over the curve of a
two-cell it goes through this two-cell, from one three-cell to the next. It threads the two-cells
through which it goes exactly once and which do not pass its ends. The three sets of two-cells are
determined by the path. In a lattice in a three-manifold let an open string with a label other than
the unit be laid along such a path that threads a two-cell. Its ends are deconfined exactly if the
label is transparent (`FurtherTheorems.WalkerWang.BulkPath.createsDeconfinedExcitations_op_iff`).

See more: kbs-three-dimensional-topological p.32 ; kbs-three-dimensional-topological p.18
Convention: a path goes through a two-cell next to the middle of an edge, where it crosses the loop of the two-cell on the boundary of the thickened one-skeleton; two passages may undo each other, and at an end of the path a two-cell can be avoided by moving the end, so these are not counted as threaded. -/
structure BulkPath [DecidableEq V] (L : PlaquetteCurves Γ P) (K : PlaquetteCurves Γ Q)
    (i : P → Q) extends StringPath K where
  /-- The two-cells that pass the source. -/
  sourceCells : Set P
  /-- The two-cells that pass the target. -/
  targetCells : Set P
  /-- The two-cells that the path threads. -/
  threaded : Set P
  isSubsystem : ∃ f, IsSubsystem i L K f
  isGuided : ∀ x ∈ start :: inner, ∀ p, x ∉ K.loop (i p) ∧ K.chord x ∉ K.loop (i p)
  mem_sourceCells : ∀ p, p ∈ sourceCells ↔ source ∈ L.plaquetteVertices p
  mem_targetCells : ∀ p, p ∈ targetCells ↔ target ∈ L.plaquetteVertices p
  mem_threaded : ∀ p, p ∈ threaded ↔ p ∉ sourceCells ∧ p ∉ targetCells ∧
    ∃! w, StepsOver toStringPath w ∧ (w ∈ K.loop (i p) ∨ K.chord w ∈ K.loop (i p))

end

/-- The Walker–Wang model of the fusion theory `T` with braiding `B` is confined in the bulk: in
every lattice in a three-manifold the strings with a label other than the unit have an energy cost
for each two-cell that they thread. In the state that such a string makes of a ground state the
operator of the two-cell has the value `0` instead of `1`.

See more: kbs-three-dimensional-topological p.32
Convention: B_p W^i Ω = 0 for all labels i other than the unit, all ground states Ω and all two-cells p threaded by the path, in every lattice. -/
def IsBulkConfined {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M) (B : T.Braiding) :
    Prop :=
  ∀ {D V E F P Q X : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
    {K : PlaquetteCurves Γ Q} {i : P → Q}, LatticeIn L X → ∀ (C : BulkPath L K i)
      (b : {dir : E → D // Γ.IsBranching dir}) (s : M), s ≠ T.one → ∀ Ω ∈ L.groundSpace T B b,
        ∀ p ∈ C.threaded, L.plaquetteOp T B b p (C.op T B b s Ω) = 0

end FurtherTheorems.WalkerWang

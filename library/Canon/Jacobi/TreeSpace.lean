/-
The spaces of coloured tree diagrams.
-/
import Canon.Jacobi.TreeDiagram

/-!
# The space of coloured trees

The trees with `j` trivalent vertices and legs of `m` colours span a submodule of the space
`B(m)` of coloured open Jacobi diagrams.  The relations AS and IHX of `B(m)` relate trees only to
trees with the same number of vertices, so this submodule is the space of these trees modulo AS
and IHX.

## Main definitions

* `Jacobi.treeSpace k m j`: the space `T_j(m)` of trees with `j` trivalent vertices.
-/

noncomputable section

namespace Jacobi

/-- The space `T_j(m)` of tree diagrams with exactly `j` trivalent vertices and univalent
vertices coloured by `m` colours, modulo the relations AS and IHX: the submodule of the space
`B(m)` of coloured open Jacobi diagrams spanned by the classes of the connected diagrams without
cycles that have `j` trivalent vertices.  The relations of `B(m)` are AS and IHX, which keep
trees among trees with the same number of vertices, so a linear map out of this submodule is the
same as a function on such trees that respects the identification of diagrams, AS and IHX.

See more: nosaka-milnor-orr-invariants p.13
Convention: any commutative ring, the source's being `ℚ`; colours are `0` to `m - 1`; `j = 0` is allowed and gives the struts; a tree with `j` trivalent vertices has `j + 2` univalent ones and degree `j + 1`; IHX has the slot form of `Jacobi.TangleSpace`. -/
def treeSpace (k : Type*) [CommRing k] (m j : ℕ) :
    Submodule k (TangleSpace k (fun _ : Fin m => SiteKind.asterisk)) :=
  Submodule.span k
    {x | ∃ D : TangleDiagram (Fin m),
      D.IsTree ∧ Fintype.card D.V = j ∧ x = TangleSpace.of k _ D}

end Jacobi

end

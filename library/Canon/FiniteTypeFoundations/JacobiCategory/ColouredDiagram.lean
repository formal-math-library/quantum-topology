import Canon.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# Spaces of Jacobi diagrams with coloured legs

For a set `C` of colours, a Jacobi diagram on `C` is a finite vertex-oriented uni-trivalent
graph, possibly empty or disconnected, with a colour in `C` at each univalent vertex. Modulo AS
and IHX these diagrams span the space `A(C)`, which is `Jacobi.BasedSpace` with no skeleton.

## Main definitions

* `DiagramSpace k C`: the space of coloured diagrams.
* `DiagramSpace.of G col`: the class of a graph `G` whose legs carry the colours `col`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

/-- The space `A(C)` of Jacobi diagrams with legs coloured by `C`, before completion: the formal
combinations of finite vertex-oriented uni-trivalent graphs, possibly empty, disconnected or with
components without legs, each of whose univalent vertices carries a colour in `C`, modulo AS and
IHX. It is the space `Jacobi.BasedSpace` of diagrams based on an empty skeleton and the set `C`
of labels, so there is no STU relation.

See more: chm-functorial-lmo-invariant p.15
Convention: any commutative ring of coefficients and any type of colours, where the source has the rational numbers and a finite set; legs of one colour are unordered. -/
def DiagramSpace (k : Type u) [CommRing k] (C : Type) : Type _ :=
  BasedSpace k (Empty.elim : Empty → Bool) C
deriving AddCommGroup, Module k

namespace DiagramSpace

section coloured

variable {C : Type} {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

open Classical in
/-- The diagram given by a graph and a colour for each of its legs. -/
def ofColoured (G : Diagram V L) (col : L → C) : ListedDiagram (Empty ⊕ C) :=
  .mk (V := V) (L := L) (graph := G)
    (legs := Sum.elim Empty.elim fun c => (Finset.univ.filter fun l => col l = c).toList)
    (legs_nodup := by
      rintro (e | c)
      · exact e.elim
      · exact Finset.nodup_toList _)
    (legs_disjoint := by
      rintro (e | c) (e' | c') hne
      iterate 3 first | exact e.elim | exact e'.elim
      intro l hl hl'
      simp only [Sum.elim_inr, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and] at hl hl'
      exact hne (congrArg Sum.inr (hl.symm.trans hl')))
    (legs_cover := fun l => ⟨Sum.inr (col l), by simp⟩)

theorem mem_ofColoured_legs (G : Diagram V L) (col : L → C) (l : L) (c : C) :
    l ∈ (ofColoured G col).legs (Sum.inr c) ↔ col l = c := by
  classical
  show l ∈ Finset.toList _ ↔ _
  rw [Finset.mem_toList]
  simp

end coloured

variable (k : Type u) [CommRing k] {C : Type}

open Classical in
/-- The class in `A(C)` of the Jacobi diagram given by a finite vertex-oriented uni-trivalent graph
`G` and the colour `col l` of each leg `l`.

See more: chm-functorial-lmo-invariant p.15
Convention: the three half-edges of a vertex are cyclically ordered as its slots `0, 1, 2`. -/
def of {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C) : DiagramSpace k C :=
  BasedSpace.of k _ C (ofColoured G col)

variable {k}

theorem of_eq {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) : of k G col = BasedSpace.of k _ C (ofColoured G col) := by
  obtain rfl : ‹DecidableEq V› = Classical.decEq V := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq L› = Classical.decEq L := Subsingleton.elim _ _
  rfl

end DiagramSpace

end FiniteTypeFoundations

end

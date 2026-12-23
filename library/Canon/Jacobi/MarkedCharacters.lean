import Canon.Jacobi.MarkedSpace

/-!
# The graded set of marked diagrams

A marked diagram is a Chinese character, possibly empty, each arc of which is labelled `=` or
`×`.  The set `C^m` of marked diagrams is graded as the set of Chinese characters is, by half the
number of all vertices; the labels play no role in the degree.

## Main definitions

* `Jacobi.MarkedCharacters d`: the marked diagrams of degree `d`, up to isomorphism.
* `Jacobi.MarkedCharacters.mk M`: the element given by the marked diagram `M`.
-/

namespace Jacobi

/-- The graded set `C^m` of marked diagrams, in degree `d`.  Its elements are the isomorphism
classes of the marked diagrams (`Jacobi.MarkedDiagram`: a Chinese character, possibly empty,
with one of the two labels on each arc) whose Chinese character has degree `d`, half the number
of its trivalent and univalent vertices.  An isomorphism respects the labels and the cyclic
order at each trivalent vertex: the presentations are identified by bijections of the vertices
that keep the slots, and by turning the three slots of a vertex cyclically.

See more: bar-natan-vassiliev-invariants p.35
Convention: a label is the parity of the crosses on an arc, `true` for an odd number; a graded set is given by its parts, so `C^m` is the disjoint union over `d`. -/
def MarkedCharacters (d : ℕ) : Type 1 :=
  Quot fun M N : {M : MarkedDiagram // M.diagram.degree = d} =>
    M.1.Iso N.1 ∨ ∃ v, (M.1.swapSlots v 0 1).swapSlots v 1 2 = N.1

/-- The element of `C^m` given by a marked diagram of degree `d`. -/
def MarkedCharacters.mk {d : ℕ} (M : {M : MarkedDiagram // M.diagram.degree = d}) :
    MarkedCharacters d :=
  Quot.mk _ M

end Jacobi

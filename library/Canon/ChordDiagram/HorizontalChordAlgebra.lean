import Canon.ChordDiagram.Horizontal

/-!
# The algebra of horizontal chord diagrams on `n` strands

A horizontal chord diagram on `n` upward vertical strands has finitely many chords, each joining
two distinct strands at one height, and is taken up to the deformations that keep every chord
horizontal. Stacking is the product, the diagram without chords is the unit, and the algebra
`A^h(n)` is spanned by the classes of these diagrams modulo the horizontal four-term relations.

## Main definitions

* `ChordDiagram.HorizontalChordAlgebra k n`: the algebra `A^h(n)` over `k`.
* `ChordDiagram.HorizontalChordAlgebra.diagram k w`: the class of the diagram with the list `w`
  of chords, read from the top.
-/

namespace ChordDiagram

/-- The algebra `A^h(n)` of horizontal chord diagrams on `n` strands, over a commutative ring
`k`. It is spanned by the classes of the horizontal chord diagrams on `n` upward vertical
strands, in which every chord joins two distinct strands at one height, two diagrams having the
same class when one is deformed into the other through horizontal diagrams, and it is divided by
the horizontal four-term relations. The product of two diagrams is the first stacked on the
second, strand on strand, and the unit `1_n` is the diagram without chords. A diagram is the
stack of its chords, so the algebra has one generator `u_ij = u_ji` for each pair of distinct
strands; a deformation exchanges the heights of two chords on four distinct strands, which gives
`u_ij u_lm = u_lm u_ij`, and the four-term relation reads
`u_ij (u_il + u_jl) = (u_il + u_jl) u_ij` for three distinct strands.

See more: cdm-vassiliev-book p.161
See more: cdm-vassiliev-book p.162
Convention: the strands are numbered by `Fin n` and the coefficients are in any commutative ring; the algebra is the presentation `ChordDiagram.HorizontalAlgebra k n`, and in a product the first factor is on top. -/
def HorizontalChordAlgebra (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  HorizontalAlgebra k n
deriving Ring, Algebra k

/-- The class in `A^h(n)` of the horizontal chord diagram whose chords, read from the top level
to the bottom level, are the entries of the list `w`. -/
noncomputable def HorizontalChordAlgebra.diagram (k : Type*) [CommRing k] {n : ℕ}
    (w : List (Chord n)) : HorizontalChordAlgebra k n :=
  HorizontalAlgebra.ofWord k w

end ChordDiagram

import Canon.ChordDiagram.Horizontal

/-!
# The embedding of the algebra of a free group into horizontal chord diagrams

The horizontal chord diagrams on the strands `0, …, j` all of whose chords have their right end
on the strand `j` form the algebra `A(F_j)` of the free group on `j` generators: the free
algebra on the chords that join the strands `0, …, j - 1` to the strand `j`. Adding further
strands on the right, with no chords on them, sends it into the algebra `A_h(m)` of horizontal
chord diagrams on `m` strands.

* `ChordDiagram.HorizontalAlgebra.freeEmbedding k j`: the map `i_j : A(F_j) → A_h(m)` for a
  strand `j` among `m` strands.

It is the map `ChordDiagram.HorizontalAlgebra.strandFree k j`.
-/

namespace ChordDiagram.HorizontalAlgebra

variable (k : Type*) [CommRing k] {m : ℕ}

/-- The map `i_j : A(F_j) → A_h(m)`, for a strand `j` among the `m` strands `0, …, m - 1`,
from the algebra of the free group on `j` generators into the algebra of horizontal chord
diagrams on `m` strands: a diagram on the strands `0, …, j` all of whose chords have their
right end on the strand `j` is kept on these strands, and the strands `j + 1, …, m - 1` are
placed on its right with no chord on them. On the free generators, the chord that joins a
strand `i < j` to the strand `j` goes to the generator `u_ij` of `A_h(m)`.

See more: cdm-vassiliev-book p.364
Convention: `A(F_j)` is the free algebra on the variables `x_0, …, x_(j-1)`, where `x_i` stands for the chord that joins the strand `i` to the strand `j`; the strands are numbered from `0`, the ground ring `k` may be any commutative ring, and the map on the completions, which acts on each homogeneous term, is `strandFreeCompletion k j`. -/
noncomputable def freeEmbedding (j : Fin m) : FreeAlgebra k (Fin j) →ₐ[k] HorizontalAlgebra k m :=
  strandFree k j

end ChordDiagram.HorizontalAlgebra

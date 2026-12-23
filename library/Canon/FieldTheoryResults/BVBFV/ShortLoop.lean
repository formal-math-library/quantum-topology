/-
Short loops in the Feynman graphs of BF-like theories.
-/
import Canon.FieldTheoryResults.BVBFV.BulkFace

/-!
# Short loops

A short loop is an edge from a vertex to itself.  The Feynman graphs of a state have none.  This is
right if the contraction of the theory by which the vertex of a short loop enters a graph is zero,
and also if short loops may carry the form zero, whose differential is given by the residual fields.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.ShortLoopsVanish`: short loops contribute zero.
-/

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}

/-- **Short loops contribute zero** in the theory `V` with the residual fields of `W`: either `V` is
unimodular, or an edge from a vertex to itself may carry the form zero, since the differential of
its form has to be zero. If `M` is connected, of dimension at least two, with Euler characteristic
zero relative to `∂₁M`, and its boundary is in one representation, this holds for a suitable gauge
fixing in every theory (`FieldTheoryResults.BVBFV.ResidualSpace.exists_forall_shortLoopsVanish`).

See more: cmr-perturbative-quantum-gauge p.51
Convention: if the Euler characteristic vanishes, this differential is exact; where it is not zero, short loops carry another form, and contribute. -/
def ShortLoopsVanish (V : BFLikeTheory n P.M (1 : ι → ℤ)) : Prop :=
  V.IsUnimodular ∨ W.shortLoopDifferential = 0

end FieldTheoryResults.BVBFV.ResidualSpace

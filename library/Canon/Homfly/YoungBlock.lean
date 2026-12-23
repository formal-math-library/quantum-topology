/-
The block of the Hecke algebra that belongs to a Young diagram.
-/
import Canon.Homfly.AistonMorton
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The block of a Young diagram

* `Homfly.youngBlock x s μ`: the two-sided ideal of the element of Aiston and Morton of `μ`, which
  is the simple block labelled by `μ` when the Hecke algebra is semisimple.
-/

noncomputable section

namespace Homfly

/-- The two-sided ideal of the Hecke algebra `H_n` that the quasi-idempotent `e_μ` of the Young
diagram `μ` with `n` cells generates. Over a field in which `s` is transcendental the algebra is
semisimple and this ideal is its block labelled by `μ`, the simple summand that belongs to `μ`;
where the algebra is not semisimple the ideal need not be a block.

See more: standard textbooks
Convention: the block is named by the diagram of the Aiston–Morton element, whose rows are symmetrised; over a ring where the algebra is not semisimple the ideal still makes sense but need not be simple. -/
def youngBlock {R : Type*} [CommRing R] (x s : Rˣ) (μ : YoungDiagram) :
    TwoSidedIdeal (SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card) :=
  TwoSidedIdeal.span {aistonMortonElement x s μ}

end Homfly

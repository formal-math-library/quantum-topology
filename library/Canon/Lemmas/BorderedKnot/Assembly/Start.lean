/-
The product over no rows is a type DA bimodule.
-/
import Canon.BorderedKnot.Complex
import Canon.Lemmas.BorderedKnot.Assembly.EmptyLine

/-!
# The product over no rows

The start of the slab by slab product is the bimodule of the line without points, so it satisfies
the laws of a type DA bimodule and is graded by the empty one-manifold.

## Main results

* `BorderedKnot.start_laws`: the laws and the grading.
-/

namespace BorderedKnot

open DAOperations

/-- **The product over no rows is a type DA bimodule graded by every pairing.** -/
theorem start_laws (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    PartialProduct.start.module.IsDABimodule ∧ PartialProduct.start.module.IsGradedBy W :=
  empty_laws W

end BorderedKnot

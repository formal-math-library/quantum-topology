/-
The outgoing end of a bordism is embedded.
-/
import Canon.Bordism.Ends

/-!
# The outgoing end of a bordism is embedded

## Main results

* `BordismB.isEmbedding_outEnd`
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The outgoing end of a bordism is a topological embedding: it is continuous and injective,
from a compact space to a Hausdorff space. -/
theorem isEmbedding_outEnd {m : ℕ} {M N : ClosedOrientedManifold m} (V : BordismB M N) :
    Topology.IsEmbedding V.outEnd :=
  (V.outEnd.continuous.isClosedEmbedding fun _ _ h =>
    (Prod.ext_iff.1 (V.injective_outCollar h)).2).isEmbedding

end BordismB

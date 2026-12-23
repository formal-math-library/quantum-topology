/-
Forgetting the centered structures of bimodule categories, on their functors and
transformations.
-/
import Canon.PrTensor.Centered

/-!
# Centered bimodule functors as bimodule functors

* `BraidedDualizability.centeredForget M N`: the functor that takes a centered bimodule functor
  `M ⟶ N` to its bimodule functor and a transformation to itself.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k] {X Y : BrTensCat k} {C D : CentralAlg X Y}

/-- The centered bimodule functors `M ⟶ N` as bimodule functors, with the same
transformations. -/
def centeredForget (M N : CenteredBimod C D) :
    (M ⟶ N) ⥤ (M.toBimodCatB ⟶ N.toBimodCatB) where
  obj F := F.toHom
  map α := α

end BraidedDualizability

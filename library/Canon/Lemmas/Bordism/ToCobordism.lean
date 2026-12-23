/-
A collared oriented bordism as a cobordism with an identification of its boundary.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.Bordism.EndsEmbedding

/-!
# From collared bordisms to cobordisms

A collared oriented bordism `W` from `M` to `N` (`BordismB M N`) gives a cobordism from `M` to
`N` in the sense of `InstantonFloer.Cobordism`: the same compact manifold with boundary, with the
two ends `x ↦ W.inCollar (0, x)` and `y ↦ W.outCollar (0, y)` as the identification of the
disjoint union of `M` and `N` with the boundary; the collars and the orientations are forgotten.
The cylinder over `M` gives in this way the cylinder cobordism `M × [0, 1]`.

## Main definitions

* `BordismB.toCobordism W`: the cobordism underlying the collared bordism `W`.

## Main results

* `BordismB.cylinderDiffeomorphSwap_toCobordism_incl`: the diffeomorphism onto `M × [0, 1]`
  carries the two ends of the cobordism underlying the cylinder to the two faces.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The cobordism underlying a collared oriented bordism `W` from `M` to `N`: the manifold of
`W`, with the two ends of `W` as the identification of the disjoint union of `M` and `N` with the
boundary.  The collars and the orientations are forgotten. -/
def toCobordism : InstantonFloer.Cobordism m M.carrier N.carrier where
  W := W.carrier
  incl := Sum.elim W.inEnd W.outEnd
  isClosedEmbedding := W.isClosedEmbedding_sumElim_ends
  contMDiff := W.contMDiff_sumElim_ends
  injective_mfderiv := W.injective_mfderiv_sumElim_ends
  range_incl := W.range_sumElim_ends

/-- The manifold of the cobordism underlying a bordism is the manifold of the bordism. -/
theorem toCobordism_W : W.toCobordism.W = W.carrier :=
  rfl

/-- The cobordism underlying a bordism identifies a point of the incoming end with the point of
the collar of that end at time zero. -/
theorem toCobordism_incl_inl (x : M.carrier) :
    W.toCobordism.incl (Sum.inl x) = W.inCollar (Manifold.halfLineMk 0, x) :=
  rfl

/-- The cobordism underlying a bordism identifies a point of the outgoing end with the point of
the collar of that end at time zero. -/
theorem toCobordism_incl_inr (y : N.carrier) :
    W.toCobordism.incl (Sum.inr y) = W.outCollar (Manifold.halfLineMk 0, y) :=
  rfl

/-- The diffeomorphism of the cylinder over `M` onto `M × [0, 1]` carries the incoming end of the
underlying cobordism to `M × {0}` and the outgoing end to `M × {1}`, each by the identity of
`M`. -/
theorem cylinderDiffeomorphSwap_toCobordism_incl (M : ClosedOrientedManifold m) (y : M.carrier) :
    cylinderDiffeomorphSwap M ((cylinder M).toCobordism.incl (Sum.inl y)) = (y, ⊥) ∧
      cylinderDiffeomorphSwap M ((cylinder M).toCobordism.incl (Sum.inr y)) = (y, ⊤) :=
  ⟨cylinderDiffeomorphSwap_inEnd M y, cylinderDiffeomorphSwap_outEnd M y⟩

end BordismB

/-
Restriction of maps on a bordism to its two ends.
-/
import Canon.Bordism.Unoriented.Ends
import Mathlib.Topology.CompactOpen

/-!
# Restriction of maps to the ends of a bordism

For a target space `X`, a bordism `W` from `M` to `N` gives the span of mapping spaces
`C(M, X) ← C(W, X) → C(N, X)` of restrictions to its ends, along which the finite total homotopy
theory of `X` pushes and pulls functions.

## Main definitions

* `Unoriented.BordismB.inRestriction W X`, `Unoriented.BordismB.outRestriction W X`: restriction
  of maps into `X` to the incoming and to the outgoing end of `W`.
-/

noncomputable section

namespace Unoriented.BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The restriction `Map(W, X) → Map(M, X)`, `Φ ↦ Φ|_M`, of continuous maps from a bordism
`W` into a space `X` to its incoming end `M`: precomposition with the inclusion of `M`, continuous
for the compact-open topologies.

See more: standard notion (restriction map of mapping spaces induced by a boundary inclusion, precomposition)
See more: teleman-five-lectures-tft p.20; teleman-five-lectures-tft p.4
Convention: the correspondence of the bordism in finite total homotopy theory: fields on a manifold are all maps into the space `X`, which replaces `BF`, and `Map(W; X)` goes to the mapping spaces of the two boundary parts by restriction; the end is included by the collar at coordinate `0`. -/
def inRestriction (W : BordismB M N) (X : Type*) [TopologicalSpace X] :
    C(C(W.carrier, X), C(M.carrier, X)) :=
  ContinuousMap.compRightContinuousMap X W.inEnd

/-- The restriction `Map(W, X) → Map(N, X)`, `Φ ↦ Φ|_N`, of continuous maps from a bordism
`W` into a space `X` to its outgoing end `N`: precomposition with the inclusion of `N`, continuous
for the compact-open topologies.

See more: standard notion (restriction map of mapping spaces induced by a boundary inclusion, precomposition)
See more: teleman-five-lectures-tft p.20; teleman-five-lectures-tft p.4
Convention: the correspondence of the bordism in finite total homotopy theory: fields on a manifold are all maps into the space `X`, which replaces `BF`, and `Map(W; X)` goes to the mapping spaces of the two boundary parts by restriction; the end is included by the collar at coordinate `0`. -/
def outRestriction (W : BordismB M N) (X : Type*) [TopologicalSpace X] :
    C(C(W.carrier, X), C(N.carrier, X)) :=
  ContinuousMap.compRightContinuousMap X W.outEnd

end Unoriented.BordismB

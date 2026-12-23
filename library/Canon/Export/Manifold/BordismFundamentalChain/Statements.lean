/-
Relative fundamental chains of three-dimensional bordisms.
-/
import Canon.Bordism.FundamentalChain

/-!
# A fundamental chain with prescribed boundary

The statement that a three-dimensional bordism has a chain which represents its fundamental class
relative to the boundary and has given fundamental cycles of the two ends as its boundary.
-/

namespace Export.Manifold

/-- Let `X` and `Y` be closed oriented surfaces, `W` a bordism from `X` to `Y`, and `zX`, `zY`
fundamental cycles of `X` and `Y`.  There is an integral singular `3`-chain `c` of `W` which
represents the fundamental class of `W` relative to its boundary and whose boundary is exactly
`zY` carried in by the outgoing inclusion minus `zX` carried in by the incoming one.

Catalogue: qt-thm-w-export-exists-isfundamentalcycle-boundary-eq -/
theorem exists_isFundamentalCycle_boundary_eq (X Y : BordismB.ClosedOrientedManifold 2)
    (W : BordismB X Y) (zX : BordismB.FundamentalCycle X) (zY : BordismB.FundamentalCycle Y) :
    Nonempty (BordismB.FundamentalChain W zX zY) := sorry

end Export.Manifold

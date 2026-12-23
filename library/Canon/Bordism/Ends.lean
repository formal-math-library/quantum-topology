/-
The inclusions of the two ends into a bordism.
-/
import Canon.Bordism.Basic
import Canon.Manifold.HalfLine

/-!
# The inclusions of the ends of a bordism

The collars of a bordism `W` from `M` to `N` identify `M` and `N` with the two parts of the
boundary of `W`.  The inclusions of the ends are the continuous maps `M → W` and `N → W` given by
the collars at the parameter `0`; cohomology classes of `W` are restricted to the ends along
them.

## Main definitions

* `BordismB.inEnd W`, `BordismB.outEnd W`: the inclusions of the incoming and of the outgoing end.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The inclusion of the incoming end into a bordism: the point `x` of `M` goes to the point
`W.inCollar (0, x)` of the boundary of `W`. -/
def inEnd {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    C(M.carrier, W.carrier) :=
  ⟨fun x => W.inCollar (Manifold.halfLineMk 0, x),
    (W.isLocalDiffeomorph_inCollar.contMDiff.continuous).comp
      (continuous_const.prodMk continuous_id)⟩

/-- The inclusion of the outgoing end into a bordism: the point `y` of `N` goes to the point
`W.outCollar (0, y)` of the boundary of `W`. -/
def outEnd {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    C(N.carrier, W.carrier) :=
  ⟨fun y => W.outCollar (Manifold.halfLineMk 0, y),
    (W.isLocalDiffeomorph_outCollar.contMDiff.continuous).comp
      (continuous_const.prodMk continuous_id)⟩

end BordismB

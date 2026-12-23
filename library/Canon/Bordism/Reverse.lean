/-
Orientation reversal of closed oriented manifolds and of collared bordisms.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Orientation reversal

* `BordismB.ClosedOrientedManifold.reverse M`: the manifold `M` with the opposite orientation.
* `BordismB.reverse W`: the bordism `W : M → N` with the opposite orientation.  Its boundary is
  the boundary of `W` with the opposite orientation, so the incoming end `M` of `W` becomes
  the outgoing end and the outgoing end `N` becomes the incoming end: it is a bordism from `N`
  to `M`, between the same oriented manifolds.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- The closed oriented manifold `M` with the opposite orientation: the same manifold, each
tangent space with the other orientation.

See more: carqueville-runkel-introductory-lectures-tqft p.9
See more: atiyah-tqft-1988 p.5 -/
def ClosedOrientedManifold.reverse (M : ClosedOrientedManifold m) : ClosedOrientedManifold m where
  carrier := M.carrier
  orientation := -M.orientation

variable {M N : ClosedOrientedManifold m}

/-- The bordism `W` from `M` to `N` with the opposite orientation, a bordism from `N` to `M`:
the same manifold with the opposite orientation and the same two collars.  The collar of `N`,
which reversed the orientation of `W`, preserves the opposite one, so `N` is now the incoming
end, and likewise `M` is the outgoing end.

See more: atiyah-tqft-1988 p.8
Convention: the ends keep their orientations and exchange their roles; no orientation of `M` or `N` is reversed. -/
def reverse (W : BordismB M N) : BordismB N M where
  carrier := W.carrier
  orientation := -W.orientation
  inCollar := W.outCollar
  outCollar := W.inCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_outCollar
  injective_inCollar := W.injective_outCollar
  preserves_inCollar := W.reverses_outCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_inCollar
  injective_outCollar := W.injective_inCollar
  reverses_outCollar := Manifold.Orientation.reverses_neg_iff.2 W.preserves_inCollar
  disjoint_range := W.disjoint_range.symm
  boundary_eq := by rw [W.boundary_eq, Set.union_comm]

end BordismB

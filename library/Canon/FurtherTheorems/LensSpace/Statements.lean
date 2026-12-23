/-
The classification of three-dimensional lens spaces of any two orders: statement.
-/
import Canon.Manifold3.LensSpace
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Homotopy.Equiv

/-!
# The classification of lens spaces, with different orders allowed

The order `p` of a lens space `L(p, q)` is determined by its homotopy type.  So the homotopy
classification and the homeomorphism classification hold for any two three-dimensional lens
spaces, whatever their orders.

* `FurtherTheorems.LensSpace.nonempty_homotopyEquiv_iff_and_nonempty_homeomorph_iff`: both
  classifications, with the equality of the orders.
-/

open Manifold3

namespace FurtherTheorems.LensSpace

/-- **Classification of the three-dimensional lens spaces.**  Let `p` and `p'` be positive
integers, `q` an integer coprime to `p` and `q'` an integer coprime to `p'`.  If `L(p, q)` and
`L(p', q')` are homotopy equivalent, then `p = p'`; in particular this holds if they are
homeomorphic.  In full, `L(p, q)` and `L(p', q')` are homotopy equivalent exactly when `p = p'`
and `q ≡ ± b² q'` modulo `p` with `b` an integer.  They are homeomorphic exactly when `p = p'` and
either `q ≡ ± q'` or `q q' ≡ ± 1` modulo `p`, which is to say `q ≡ ± (q')^{±1}`.

Catalogue: qt-thm-w-part-lens-space-classification-1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.339.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, Theorem 1.3; Nicolaescu, Notes on the
Reidemeister Torsion, Theorem 2.60; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, 10.1.4 -/
theorem nonempty_homotopyEquiv_iff_and_nonempty_homeomorph_iff (p p' : ℕ) (hp : 0 < p)
    (hp' : 0 < p') (q q' : ℤ) (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p' : ℤ) q') :
    (Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p' q')) → p = p') ∧
    (Nonempty (LensSpace p q ≃ₜ LensSpace p' q') → p = p') ∧
    (Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p' q')) ↔
      p = p' ∧ ∃ b : ℤ, q ≡ b ^ 2 * q' [ZMOD p] ∨ q ≡ -(b ^ 2 * q') [ZMOD p]) ∧
    (Nonempty (LensSpace p q ≃ₜ LensSpace p' q') ↔
      p = p' ∧ ((q ≡ q' [ZMOD p] ∨ q ≡ -q' [ZMOD p]) ∨
        (q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p]))) :=
  sorry

end FurtherTheorems.LensSpace

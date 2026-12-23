/-
Topologically slice twist knots that are algebraically slice.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceCoverData
import Canon.Lemmas.CassonGordon.Obstruction.SliceModel
import Canon.Lemmas.CassonGordon.SliceCover.DataBound

/-!
# The obstruction of Casson and Gordon for the twist knots

The twist knot with `n = k (k + 1)` full twists bounds a locally flat disc in the 4-ball only
for `k ≤ 1`: otherwise the double cover of the ball branched over the disc carries a character
whose cover, capped off by the square of a surface with an action of order `(2 k + 1) ^ 2`, has
a signature larger than its Betti number allows.

## Main results

* `Knot.IsDoubleTwist.le_one_of_isTopologicallySliceKnot`: such a knot has `k ≤ 1`.
-/

open scoped Manifold
open Metric TopManifold CassonGordon

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace Knot.IsDoubleTwist

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {k : ℕ}

/-- **A topologically slice twist knot with `k (k + 1)` full twists has `k ≤ 1`.** -/
theorem le_one_of_isTopologicallySliceKnot
    (h : IsDoubleTwist (-2) (2 * ((k : ℤ) * (k + 1))) K)
    (hK : IsTopologicallySliceKnot K.carrier) : k ≤ 1 := by
  by_contra hk
  obtain ⟨C⟩ := CutOut.nonempty K
  obtain ⟨D⟩ := h.nonempty_sliceCoverData (by omega) hK C
  exact D.false_of_natAbs_signatureOn_le (odd_two_mul_add_one k) (by omega)
    fun hO hgO _ _ hι hιg g hg =>
      D.natAbs_signatureOn_primitive_le (Nat.one_lt_pow two_ne_zero (by omega)) hO hgO hι hιg g hg

end Knot.IsDoubleTwist

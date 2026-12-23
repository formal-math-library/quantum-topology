/-
The invariant of Witten, Reshetikhin and Turaev of a 3-manifold is that of each surgery link.
-/
import Canon.Bridge.Proofs.WRT.Manifold

/-!
# The invariant of a 3-manifold through any of its surgery links

A value `WRT.IsValue` of an oriented 3-manifold is a value of some framed link on which surgery
gives the manifold.  In the source (habiro-unified-wrt p. 37) the invariant of framed links does not
change under the moves of Kirby, so the number `τ_ζ(M)` can be read off every such link.

## Main results

* `Checks.SurgeryInvariant.isValue_iff_isLinkValue`: `τ_ζ(M) = τ_ζ(L)` for every surgery link `L`.
-/

open scoped Manifold
open Metric

namespace Checks.SurgeryInvariant

/-- **`τ_ζ(M) = τ_ζ(L)` for every framed link `L` on which surgery gives `M`**
(habiro-unified-wrt p. 37), for `ζ = 1` and for `ζ^{1/4} = a` a primitive `4r`-th root of unity. -/
theorem isValue_iff_isLinkValue {r : ℕ} {a : ℂˣ}
    (hr : r = 1 ∨ (2 ≤ r ∧ IsPrimitiveRoot (a : ℂ) (4 * r)))
    {M : BordismB.ClosedOrientedManifold 3} {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Kirby.IsSurgery L M.carrier M.orientation) {t : ℂ} :
    WRT.IsValue r (-a) M.carrier M.orientation t ↔ WRT.IsLinkValue r (-a) L t := by
  refine ⟨fun h => ?_, fun h => ⟨n, L, hL, h⟩⟩
  obtain ⟨s, hs⟩ := WRT.exists_isLinkValue (-a) L (by omega : 1 ≤ r)
  rwa [h.eq_of_areOrientedHomeomorphic hr ⟨n, L, hL, hs⟩ (Canon.AreOrientedHomeomorphic.refl _)]

end Checks.SurgeryInvariant

/-
When two surgery presentations give the same oriented 3-manifold.
-/
import Canon.Kirby.Moves
import Canon.Bordism.Basic
import Canon.Kirby.Surgery
import Canon.Manifold.OrientedHomeomorphic

/-!
# Comparing surgery presentations by moves on framed links
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- Let `M` and `M'` be closed connected oriented 3-manifolds and let `L`, `L'` be framed links in
the 3-sphere, such that `M` is orientation-preservingly homeomorphic to a result of surgery on `L`
and `M'` to a result of surgery on `L'`.  Then some homeomorphism of `M` onto `M'` preserves
orientation if and only if
`L` and `L'` are Kirby equivalent: related by finitely many isotopies, blow-ups and blow-downs of
unknotted components with framing `±1`, and handle slides.

Catalogue: qt-thm-w-export-areorientedhomeomorphic-iff-iskirbyequivalent
Convention: manifolds are smooth, homeomorphisms are not asked to be smooth; that a link gives `M` means that some oriented manifold related to the link by `Kirby.IsSurgery` has an orientation-preserving homeomorphism onto `M`; links are smooth, with integer framings. -/
theorem areOrientedHomeomorphic_iff_isKirbyEquivalent
    (M M' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    [ConnectedSpace M'.carrier] {m n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hL : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h)
    (hL' : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L' N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M'.carrier, N.orientation.HomeomorphPreserves M'.orientation h) :
    (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) ↔
      Kirby.Equivalent L L' :=
  sorry

end Export

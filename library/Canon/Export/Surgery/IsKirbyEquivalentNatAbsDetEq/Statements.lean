/-
The absolute value of the linking determinant is unchanged by Kirby moves.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Bordism.Basic
import Canon.Kirby.Moves
import Canon.Kirby.Surgery

/-!
# The determinant of the linking matrix under Kirby moves
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- If the framed links `L` and `L'` in the 3-sphere are Kirby equivalent, then their linking
matrices, with the framings on the diagonal and the linking numbers elsewhere, have determinants of
the same absolute value (the matrix of the empty link has determinant `1`).  In the equivalent
wording: any two manifolds `M`, `M'` obtained by surgery on `L` and on `L'` have first integral
homology groups of the same order, an infinite group counting as order `0`.

Catalogue: qt-thm-w-export-iskirbyequivalent-natabs-det-eq
Convention: both wordings are asserted; the order of a group is `Nat.card`, which is `0` for an infinite group; a manifold obtained by surgery is any closed oriented smooth manifold related to the link by `Kirby.IsSurgery`. -/
theorem isKirbyEquivalent_natAbs_det_eq {m n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Kirby.Equivalent L L') :
    (L.toLink.linkingMatrix L.framing).det.natAbs =
        (L'.toLink.linkingMatrix L'.framing).det.natAbs ∧
      ∀ M M' : BordismB.ClosedOrientedManifold 3,
        Kirby.IsSurgery L M.carrier M.orientation →
        Kirby.IsSurgery L' M'.carrier M'.orientation →
          Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M.carrier)) =
            Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M'.carrier)) :=
  sorry

end Export

import Canon.Bridge.Proofs.Export.Surgery.SurgeryHomologyOrder
import Canon.Export.Surgery.IsKirbyEquivalentNatAbsDetEq.Statements
import Canon.Kirby.Proofs.Kirby

/-!
# The determinant of the linking matrix under Kirby moves: proof
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- Kirby equivalent framed links have linking matrices with one absolute determinant, and results
of surgery on them have first homology groups of one order.

Route: by Kirby's theorem (`Kirby.exists_homeomorphPreserves_iff_equivalent_proved`) results of
surgery on the two links are homeomorphic, so their first homology groups have one order
(`Export.natCard_homology_congr`); that order is the absolute linking determinant, the matrix
presenting the group (`Export.natCard_homology_eq_natAbs_det`, from
`Kirby.IsSurgery.exists_linkingPresentation_closedOriented`). Departure: the textbook argument
follows the determinant through each move; here it is read off the manifold, with the cokernel
count of `Canon.SpatialFramedLink.IsKirbyEquivalent.natAbs_det_eq`. -/
theorem isKirbyEquivalent_natAbs_det_eq_proved {m n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Kirby.Equivalent L L') :
    (L.toLink.linkingMatrix L.framing).det.natAbs =
        (L'.toLink.linkingMatrix L'.framing).det.natAbs ∧
      ∀ M M' : BordismB.ClosedOrientedManifold 3,
        Kirby.IsSurgery L M.carrier M.orientation →
        Kirby.IsSurgery L' M'.carrier M'.orientation →
          Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M.carrier)) =
            Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M'.carrier)) := by
  have key : (L.toLink.linkingMatrix L.framing).det.natAbs =
      (L'.toLink.linkingMatrix L'.framing).det.natAbs := by
    obtain ⟨hex, hiff⟩ := Kirby.exists_homeomorphPreserves_iff_equivalent_proved
    obtain ⟨X, _, _, _, _, _, _, _, _, o, hX⟩ := hex m L
    obtain ⟨Y, _, _, _, _, _, _, _, _, o', hY⟩ := hex n L'
    obtain ⟨f, -⟩ := (hiff m n L L' X o Y o' hX hY).2 h
    rw [← natCard_homology_eq_natAbs_det_halfSpace hX,
      ← natCard_homology_eq_natAbs_det_halfSpace hY, natCard_homology_congr f]
  refine ⟨key, fun M M' hM hM' => ?_⟩
  rw [natCard_homology_eq_natAbs_det hM, natCard_homology_eq_natAbs_det hM', key]

end Export

end

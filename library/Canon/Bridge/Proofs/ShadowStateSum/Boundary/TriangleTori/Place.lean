/-
The place along the path of a corner on the rim of a triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori

/-!
# The place along the path on the rim

On the third of the rim round the middle vertex the place along the path of the corner is affine
in the parameter of the rim, and the fibre point is the one given.

## Main results

* `Canon.ShadowRow.pathPlace_triangleRim`: the place and the fibre point.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.GluingSpines Topology

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {a b c z : E}

/-- At the parameter `s` of the middle third the place along the path from the midpoint of the
first side to that of the second is `3 * s - 1 / 2`. -/
theorem pathPlace_triangleRim (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (ht : ({a, b, c} : Finset E) ∈ (restrict K X).faces) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {s : ℝ} (hs : s ∈ Icc (1 / 6) (1 / 2)) (hz : z ∈ levelFibre K X {a, b, c}) :
    pathPlace K {a, b, c} {b, a} {b, c} (piecePoint K {a, b, c} (triangleRim a b c s) z) =
        3 * s - 1 / 2 ∧
      fibrePoint K {a, b, c} (piecePoint K {a, b, c} (triangleRim a b c s) z) = z := by
  obtain ⟨-, hwt, hfib⟩ := piecePoint_triangleWeights hcard ht hab hac hbc (rimWeights_spec s).1 hz
  refine ⟨?_, hfib⟩
  show pathPlace K _ _ _ (piecePoint K _ (triangleWeights a b c (rimWeights s)) z) = _
  rw [pathPlace, Finset.sum_pair hbc, Finset.sum_pair hab.symm]
  have ea : pieceWeight K _ _ a = rimWeights s 0 := hwt 0
  have eb : pieceWeight K _ _ b = rimWeights s 1 := hwt 1
  have ec : pieceWeight K _ _ c = rimWeights s 2 := hwt 2
  rw [ea, eb, ec]
  rcases le_total s (1 / 3) with h | h
  · simp [rimWeights_eq_first ⟨by linarith [hs.1], h⟩]
    ring
  · simp [rimWeights_eq_second ⟨h, by linarith [hs.2]⟩]
    ring

end Canon.ShadowRow

end

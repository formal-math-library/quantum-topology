/-
Walker's corrected count of a lens space has one value only.
-/
import Canon.Casson.Walker.CorrectedCount.Witnesses.GenusOne
import Canon.Lemmas.Walker.LensSpace.OddLensSpace
import Canon.Lemmas.Walker.LensSpace.Unique

/-!
# The corrected count of a lens space of odd order

The correction terms of the lens space `L(p, p - 1)` of odd order are unique, and so is the value of
its corrected count, whatever the marking and the isotopy.

## Main results

* `ComparisonTheorems.Walker.eq_of_isCorrectedCount_lensSpace`
-/

open Set Manifold3
open Published3 (lensLower lensUpper)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- The lens space `L(p, p - 1)` of odd order `p = 2 m + 1` has no other value than
`-(p - 1) (p - 2) / (12 p)`. -/
theorem eq_of_isCorrectedCount_lensSpace {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {m : ℕ}
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) (2 * m + 1) (2 * m) (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) {v : ℝ} (h : IsCorrectedCount o hs v) :
    v = -(2 * m) * (2 * m - 1) / (12 * (2 * m + 1)) := by
  obtain ⟨F, _, c, I, hI, hv⟩ := exists_isCorrectionTerm_of_isCorrectedCount
    (i := ![-(m + 1), m]) (j := ![m, -(m + 1)]) (by omega) hπ ho (by simp; ring)
    (Fin.forall_fin_two.2 ⟨⟨m - 1, by simp; ring⟩, ⟨-m, by simp; ring⟩⟩) hs h
  obtain ⟨r, hr, hsum⟩ := OddLensSpace.exists_isCorrectionTerm c (m := m)
  have hIr : ∀ χ ∈ {χ | abelianRep χ ∈ Torus.solidTorus c ![-(m + 1), m] ∩
      Torus.solidTorus c ![m, -(m + 1)]}, I χ = r χ := fun χ hχ =>
    Torus.isCorrectionTerm_unique c ⟨-1, -1, by simp⟩ ⟨-1, -1, by simp⟩ (hI χ hχ) (hr χ hχ)
  rw [finsum_mem_congr rfl hIr, hsum] at hv
  have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  push_cast at hv
  field_simp at hv ⊢
  linear_combination 2 * hv

end ComparisonTheorems.Walker

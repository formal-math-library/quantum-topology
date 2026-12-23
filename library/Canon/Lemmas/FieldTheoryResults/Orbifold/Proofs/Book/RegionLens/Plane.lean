/-
Every number of holes has a decomposition with a chart for every region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReference

/-!
# One decomposition for every region with a given number of slots

## Main results

* `FieldTheoryResults.Orbifold.exists_regionPattern`: the decomposition and the charts.
-/

open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **Every region has a chart.**  For every number of holes one decomposition of the disc with
holes has a chart of every region with that many slots in every book. -/
theorem exists_regionPattern (g : ℕ) :
    ∃ δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ), IsRegionPattern g δ ∧
      ∀ {n a : ℕ} (h : a + g ≤ n), 1 ≤ a → a + g < n → ∃ K, IsRegionChart h δ K := by
  obtain ⟨h₀, δ, K₀, hδ, hK⟩ := exists_regionReference g
  refine ⟨δ, hδ, fun h ha hn => ?_⟩
  obtain ⟨W, hW, -⟩ := exists_regionChartFamily hδ hK h ha hn
  exact ⟨_, hW⟩

end FieldTheoryResults.Orbifold

end

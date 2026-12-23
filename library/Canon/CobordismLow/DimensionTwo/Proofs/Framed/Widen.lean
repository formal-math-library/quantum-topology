import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position

/-!
# More coordinates for chart bounds

A family with heights in the first coordinates has them in more, as a fibrewise submanifold of
them: a chart bound may be enlarged.

## Main results

* `CobordismLow.Generic.IsChartBound.mono`.
-/

open Canon.Bordism Set

noncomputable section

namespace CobordismLow

variable {n m N M : ℕ}

/-- Between the first coordinates of two numbers, through the ambient space. -/
def changeCoords (n N M : ℕ) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ) :=
  (projLinear n M).comp (inclLinear n N)

/-- Fewer coordinates lose nothing in more. -/
theorem inclLinear_changeCoords (h : N ≤ M) (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    inclLinear n M (changeCoords n N M v) = inclLinear n N v := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < M
  · simp [changeCoords, inclLinear, projLinear, hj]
  · have : ¬ j < N := fun h' ↦ hj (h'.trans_le h)
    simp [changeCoords, inclLinear, hj, this]

/-- Going to more coordinates and back changes nothing. -/
theorem changeCoords_changeCoords (h : N ≤ M) (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    changeCoords n M N (changeCoords n N M v) = v :=
  (congrArg (projLinear n N) (inclLinear_changeCoords h v)).trans (projLinear_inclLinear v)

/-- The points in the fewer coordinates are the same in more. -/
theorem inclPoint_changeCoords (h : N ≤ M) {l : ℕ}
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l) :
    inclPoint M (changeCoords n N M q.1, q.2) = inclPoint N q := by
  rw [inclPoint_eq, inclPoint_eq, inclLinear_changeCoords h]

namespace Generic

variable {k : Fin n → ℕ} {b : SimplexCategory}

/-- **A chart bound may be enlarged.** -/
theorem IsChartBound.mono {σ : BordismFamily n m k b.len} (hN : IsChartBound σ N) (h : N ≤ M) :
    IsChartBound σ M := by
  have key : ∀ {T : Set (Point n b.len)}, (∀ p ∈ T, ∀ j, N ≤ j → p.1.1 j = 0) →
      IsFibrewiseSubmanifold n (inclPoint N ⁻¹' T) →
        IsFibrewiseSubmanifold n (inclPoint M ⁻¹' T) := fun {T} hT hfam ↦ by
    convert hfam.image_of_retraction (changeCoords n N M) (changeCoords n M N)
      (changeCoords_changeCoords h) using 1
    ext q
    refine ⟨fun hq ↦ ?_, ?_⟩
    · obtain ⟨q₀, hq₀⟩ := exists_inclPoint (hT _ hq)
      have he : (changeCoords n N M q₀.1, q₀.2) = q :=
        inclPoint_injective ((inclPoint_changeCoords h q₀).trans hq₀)
      exact ⟨q₀, show inclPoint N q₀ ∈ T from hq₀ ▸ hq, he⟩
    · rintro ⟨q₀, hq₀, rfl⟩
      change inclPoint M (changeCoords n N M q₀.1, q₀.2) ∈ T
      rwa [inclPoint_changeCoords h]
  exact ⟨fun p hp j hj ↦ hN.zero p hp j (h.trans hj),
    fun β ↦ key (fun p hp ↦ hN.zero p (mem_iUnion.2 ⟨β, hp⟩)) (hN.part β), key hN.zero hN.total⟩

end Generic

end CobordismLow

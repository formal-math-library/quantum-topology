/-
Horizontal caps.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.PolygonDisc

/-!
# Horizontal caps

The cell of a simple polygon, put at a height, is straightened with polynomially many pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_isStraightened_cap`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

open Plane

/-- **A cap is straightened.** -/
theorem exists_isStraightened_cap {m : ℕ} {v : ℕ → ℂ} (hv : IsSimple m v) (t : ℝ) :
    ∃ b : AffineBasis (Fin 3) ℝ ℂ, IsStraightened ((m + 2) ^ 4) b
      (atLevel t '' Jordan.cell (chain v 0 m)) (atLevel t '' chain v 0 m) := by
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin 3) ℝ ℂ) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [Complex.finrank_real_complex])
  obtain ⟨hsub, h, hi, hinv, hbij, hrim, hc, hic, hp, hip⟩ := hv.isStraightened b
  -- the plane at a height and the projection along the axis
  let e : ℂ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Complex.reCLM.toLinearMap.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      Complex.imCLM.toLinearMap.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).toAffineMap +
      AffineMap.const ℝ ℂ (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have he : ∀ z, e z = atLevel t z := fun z => by
    ext i
    fin_cases i <;> simp [e, atLevel]
  let π : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℂ :=
    ((EuclideanSpace.proj (0 : Fin 3)).toLinearMap.smulRight (1 : ℂ) +
      (EuclideanSpace.proj (1 : Fin 3)).toLinearMap.smulRight Complex.I).toAffineMap
  have hπ : ∀ z, π (atLevel t z) = z := fun z => by
    apply Complex.ext <;> simp [π, atLevel]
  rw [← funext he]
  have hπe : ∀ z, π (e z) = z := fun z => by rw [he, hπ]
  have hle : (m - 2) ^ 2 ≤ (m + 2) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  refine ⟨b, image_mono hsub, h ∘ π, e ∘ hi, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simp [hπe, hinv.left hz]
  · intro y hy
    simp [hπe, hinv.right hy]
  · rintro _ ⟨z, hz, rfl⟩
    simpa [hπe] using hbij.mapsTo hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    simp only [Function.comp_apply, hπe] at hzw
    rw [hbij.injOn hz hw hzw]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hy
    exact ⟨e z, mem_image_of_mem _ hz, by simp [hπe]⟩
  · rw [← hrim, image_image]
    simp [hπe]
  · exact hc.comp π.continuous_of_finiteDimensional.continuousOn
      (by rintro _ ⟨z, hz, rfl⟩; rwa [hπe])
  · exact e.continuous_of_finiteDimensional.comp_continuousOn hic
  · exact ((hp.comp (hasPiecesOn_affine π _) (by rintro _ ⟨z, hz, rfl⟩; rwa [hπe]))).mono
      (by rw [mul_one]; exact hle)
  · exact ((hasPiecesOn_affine e univ).comp hip (mapsTo_univ _ _)).mono
      (by rw [one_mul]; exact hle)

end LowDimensionalTopology.Tower

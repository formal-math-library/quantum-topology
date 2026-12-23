import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Coefficients
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCoordinates

/-!
# Weighted coordinates with coefficients

Weighted coordinates of a frame over a field are weighted coordinates of the frame with coefficients
in an algebra.
-/

noncomputable section

open TensorProduct

namespace DifferentialFrame.WeightedCoordinates

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) (A : Type*) [CommRing A] [Algebra k A]

private theorem tmul_mem_adjoin {s : Set (Fin n)} {g : R} (hg : g ∈ Algebra.adjoin k (W.coord '' s)) :
    (1 : A) ⊗ₜ[k] g ∈ Algebra.adjoin A ((fun i ↦ (1 ⊗ₜ W.coord i : A ⊗[k] R)) '' s) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
  | algebraMap r =>
    have h : (1 : A) ⊗ₜ[k] algebraMap k R r = algebraMap A (A ⊗[k] R) (algebraMap k A r) := by
      rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      rfl
    exact h ▸ algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [tmul_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have h : (1 : A) ⊗ₜ[k] (x * y) = 1 ⊗ₜ x * 1 ⊗ₜ y := by simp
    exact h ▸ mul_mem hx hy

/-- **Weighted coordinates with coefficients** in an algebra over the constants. -/
def withCoefficients : (Φ.withCoefficients W.coeff_algebraMap A).WeightedCoordinates A where
  coord i := 1 ⊗ₜ W.coord i
  weight := W.weight
  value i := algebraMap k A (W.value i)
  coeff_algebraMap r := by
    change Algebra.TensorProduct.map _ _ (r ⊗ₜ 1) = r ⊗ₜ 1
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  der_coord i j := by
    change 1 ⊗ₜ Φ.der i (W.coord j) = _
    rw [W.der_coord]
    split_ifs
    · rfl
    · exact tmul_zero _ _
  value_eq_zero i hi := by rw [W.value_eq_zero i hi, map_zero]
  exists_sub_mem f := by
    induction f with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add f₁ f₂ h₁ h₂ =>
      obtain ⟨g₁, h₁, h₁'⟩ := h₁
      obtain ⟨g₂, h₂, h₂'⟩ := h₂
      exact ⟨g₁ + g₂, add_mem h₁ h₂, add_sub_add_comm f₁ f₂ g₁ g₂ ▸ add_mem h₁' h₂'⟩
    | tmul r f =>
      obtain ⟨g, hg, hg'⟩ := W.exists_sub_mem f
      refine ⟨r • 1 ⊗ₜ g, Subalgebra.smul_mem _ (W.tmul_mem_adjoin A hg) r, ?_⟩
      have h₁ : (1 : A) ⊗ₜ[k] (f - g) ∈
          Ideal.span ((fun i ↦ (1 ⊗ₜ W.coord i : A ⊗[k] R)) '' {i | W.weight i ≤ 0}) := by
        have h := Ideal.mem_map_of_mem
          (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R) hg'
        rwa [Ideal.map_span, ← Set.image_comp] at h
      have h₂ : r ⊗ₜ[k] f - r • 1 ⊗ₜ g = r ⊗ₜ[k] 1 * 1 ⊗ₜ (f - g) := by
        simp [smul_tmul', tmul_sub, mul_sub]
      exact h₂ ▸ Ideal.mul_mem_left _ _ h₁

end DifferentialFrame.WeightedCoordinates

end

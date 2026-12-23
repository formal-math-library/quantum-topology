import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution

namespace MinimalResolutionWidening.KoszulOverIntegers

open Finsupp SteenrodAlgebra

/-- The family `q = 1` on one letter, in the integers; here `q² = 1 ≠ 0`. -/
def qOne : Unit → ℤ := fun _ => 1

/-- Over `ℤ` with `q = 1`: `∂γ₂ = γ₁`, the exponent drops by one. -/
theorem koszul_two : koszulDifferential qOne (single (single () 2) 1) = single (single () 1) 1 := by
  simp only [koszulDifferential, linearCombination_single, one_smul,
    Finsupp.support_single _ two_ne_zero, Finset.sum_singleton, ← Finsupp.single_tsub]
  rfl

/-- Over `ℤ` with `q = 1`: `∂γ₁ = γ₀`. -/
theorem koszul_one : koszulDifferential qOne (single (single () 1) 1) = single 0 1 := by
  simp only [koszulDifferential, linearCombination_single, one_smul,
    Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, tsub_self]
  rfl

/-- The source's assumption fails of the instance: `R = ℤ` is no exterior algebra on `q`,
since `q² = 1 ≠ 0`. -/
theorem not_exterior : ¬ ∀ i, qOne i * qOne i = 0 := fun h => by
  simpa [qOne] using h ()

/-- The boundary does not square to zero over `ℤ` with `q = 1`: `∂²γ₂ = γ₀ ≠ 0`. -/
theorem koszul_comp_self_ne_zero : koszulDifferential qOne ∘ₗ koszulDifferential qOne ≠ 0 := by
  intro h
  have h2 := LinearMap.congr_fun h (single (single () 2) 1)
  rw [LinearMap.comp_apply, koszul_two, koszul_one, LinearMap.zero_apply] at h2
  have h0 := DFunLike.congr_fun h2 0
  simp at h0

/-- The printed case back: over `E(2)` at `p = 2`, `∂γ_{2,0,0} = Q₀γ_{1,0,0}`. -/
theorem exteriorKoszul_two :
    exteriorKoszulDifferential 2 2 (single (single 0 2) 1) =
      single (single 0 1) ⟨milnorPrimitive 2 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ := by
  simp only [exteriorKoszulDifferential, koszulDifferential, linearCombination_single, one_smul,
    Finsupp.support_single _ two_ne_zero, Finset.sum_singleton, ← Finsupp.single_tsub]
  all_goals rfl

end MinimalResolutionWidening.KoszulOverIntegers

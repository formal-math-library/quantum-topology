import Canon.RingTheory.Coalgebra.CartierDuality
import Canon.RingTheory.Coalgebra.CartierDuality.Sanity

open TensorProduct

namespace HT.Witnesses.RingTheory.Coalgebra.CartierDuality

/-- `ℤ^ℕ` with pointwise multiplication and the product topology of the discrete `ℤ`, as an
object of `AIT_ℤ`: pseudobasis the unit vectors, `𝒦` the finite subsets of `ℕ`, and the
truncations `I_K = {r | rᵢ = 0, i ∈ K}` the ideals forming a basis of neighbourhoods of `0`. -/
noncomputable def piNatAlg : PseudobasisAlgCat.{0, 0} ℤ where
  carrier := ℕ → ℤ
  hasPseudobasisIdeals := Algebra.hasPseudobasisIdeals_pi

/-- The carrier of `piNatAlg` is `ℤ^ℕ`. -/
theorem piNatAlg_carrier : piNatAlg.carrier = (ℕ → ℤ) := rfl

section Pi

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The Cartier comultiplication of `D^T(ℤ^ι)`: `μ f = Σᵢ f(eᵢ) · (prᵢ ⊗ prᵢ)`. -/
noncomputable def piComul :
    ((ι → ℤ) →L[ℤ] ℤ) →ₗ[ℤ] ((ι → ℤ) →L[ℤ] ℤ) ⊗[ℤ] ((ι → ℤ) →L[ℤ] ℤ) :=
  ∑ i, LinearMap.toSpanSingleton ℤ _
      (ContinuousLinearMap.proj (R := ℤ) (φ := fun _ : ι ↦ ℤ) i ⊗ₜ
        ContinuousLinearMap.proj (R := ℤ) (φ := fun _ : ι ↦ ℤ) i) ∘ₗ
    (LinearMap.applyₗ (Pi.single i 1) ∘ₗ ContinuousLinearMap.coeLM ℤ)

/-- `μ f = Σᵢ f(eᵢ) · (prᵢ ⊗ prᵢ)`. -/
theorem piComul_apply (f : (ι → ℤ) →L[ℤ] ℤ) :
    piComul ι f = ∑ i, f (Pi.single i 1) •
      (ContinuousLinearMap.proj (R := ℤ) (φ := fun _ : ι ↦ ℤ) i ⊗ₜ
        ContinuousLinearMap.proj (R := ℤ) (φ := fun _ : ι ↦ ℤ) i) := by
  simp [piComul]

/-- `D^T(ℤ^ι)`, `ι` finite, with the comultiplication making the coordinate functionals
group-like: `⟨μ f, r ⊗ s⟩ = Σᵢ rᵢ sᵢ f(eᵢ) = f(r s)`. -/
noncomputable def piCartierDualComul : ContinuousLinearMap.CartierDualComul ℤ (ι → ℤ) where
  comul := piComul ι
  cartierPairing_comul f r s := by
    have hx : r * s = ∑ i, (r i * s i) • (Pi.single i 1 : ι → ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    change ContinuousLinearMap.cartierPairing r s (piComul ι f) = _
    rw [piComul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hf : f ((r i * s i) • Pi.single i 1) = r i * s i * f (Pi.single i 1) :=
      (f.map_smul _ _).trans (smul_eq_mul _ _)
    rw [hf]
    simp [ContinuousLinearMap.cartierPairing]
    ring

end Pi

/-- `D^T(ℤ²)`: the Cartier comultiplication on the dual of `ℤ × ℤ = ℤ^{Fin 2}`, the dual
coalgebra being the group coalgebra on the two coordinate functionals. -/
noncomputable def finTwoCartierDualComul : ContinuousLinearMap.CartierDualComul ℤ (Fin 2 → ℤ) :=
  piCartierDualComul (Fin 2)

end HT.Witnesses.RingTheory.Coalgebra.CartierDuality

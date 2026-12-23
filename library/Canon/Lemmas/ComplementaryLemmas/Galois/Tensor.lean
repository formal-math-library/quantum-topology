import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The tensor square of a finite Galois extension

For a finite extension `L` of a field `K` the map `L ⊗ L → ∏ L`, `a ⊗ b ↦ (a σ(b))_σ`, over the
automorphisms `σ` of `L` over `K`, is surjective, and it is bijective exactly when the extension is
Galois.

## Main results

* `ComplementaryLemmas.Galois.tensorToPi_surjective`, `ComplementaryLemmas.Galois.tensorToPi_bijective_iff`
-/

open scoped TensorProduct
open Module Function

namespace ComplementaryLemmas.Galois

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The map `a ⊗ b ↦ (a σ(b))_σ` from the tensor square of an extension to the functions on its
endomorphisms. -/
noncomputable def tensorToPi : L ⊗[K] L →ₐ[L] ((L →ₐ[K] L) → L) :=
  AlgHom.pi fun σ => Algebra.TensorProduct.lift (Algebra.ofId L L) σ fun _ _ => .all _ _

/-- The value of `tensorToPi` on a pure tensor. -/
@[simp]
theorem tensorToPi_tmul (a b : L) (σ : L →ₐ[K] L) : tensorToPi K L (a ⊗ₜ b) σ = a * σ b := by
  simp [tensorToPi]

variable [FiniteDimensional K L]

/-- The map from the tensor square is surjective, since the endomorphisms are independent. -/
theorem tensorToPi_surjective : Surjective (tensorToPi K L) := by
  classical
  by_contra h
  have hlt : LinearMap.range (tensorToPi K L).toLinearMap < ⊤ :=
    lt_top_iff_ne_top.2 fun h' => h (LinearMap.range_eq_top.1 h')
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hsum : ∀ v : (L →ₐ[K] L) → L, f v = ∑ σ, v σ * f (Pi.single σ 1) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hz : ∑ σ : L →ₐ[K] L, f (Pi.single σ 1) • σ.toLinearMap = 0 := by
    refine LinearMap.ext fun b => ?_
    have h1 : f (tensorToPi K L (1 ⊗ₜ b)) = 0 := hle ⟨1 ⊗ₜ b, rfl⟩
    rw [hsum] at h1
    simpa [mul_comm] using h1
  have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_toLinearMap K L L) _ hz
  exact hf (LinearMap.ext fun v => by
    rw [hsum v, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun σ _ => by rw [h0 σ, mul_zero])

/-- The map from the tensor square is bijective exactly for the Galois extensions. -/
theorem tensorToPi_bijective_iff : Bijective (tensorToPi K L) ↔ IsGalois K L := by
  have hcard : Fintype.card (L →ₐ[K] L) = Nat.card (L ≃ₐ[K] L) := by
    rw [Nat.card_congr (algEquivEquivAlgHom K L).toEquiv, Nat.card_eq_fintype_card]
  have h1 : finrank L (L ⊗[K] L) = finrank K L := finrank_baseChange
  have h2 : finrank L ((L →ₐ[K] L) → L) = Nat.card (L ≃ₐ[K] L) := by
    rw [finrank_pi, hcard]
  constructor
  · intro h
    refine IsGalois.of_card_aut_eq_finrank K L ?_
    rw [← h1, ← h2]
    exact (LinearEquiv.ofBijective (tensorToPi K L).toLinearMap h).finrank_eq.symm
  · intro h
    have hfin : finrank L (L ⊗[K] L) = finrank L ((L →ₐ[K] L) → L) := by
      rw [h1, h2, IsGalois.card_aut_eq_finrank]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (tensorToPi K L).toLinearMap)).2 (tensorToPi_surjective K L), tensorToPi_surjective K L⟩

end ComplementaryLemmas.Galois

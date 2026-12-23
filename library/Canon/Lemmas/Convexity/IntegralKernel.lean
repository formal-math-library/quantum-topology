/-
The common kernel of functionals with integral values on a lattice is spanned by lattice vectors.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Kernels of integral functionals

## Main results

* `Submodule.mem_span_lattice_of_forall_eq_zero`: a real vector killed by linear functionals with
  integral values on a basis is a real combination of integral vectors killed by them.
-/

namespace Submodule

/-- A real vector killed by a family of linear functionals with integral values on a basis lies in
the real span of the lattice vectors killed by the family: write its coordinates over a rational
basis of the numbers they span and clear denominators. -/
theorem mem_span_lattice_of_forall_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) {ι : Type*} (ℓ : ι → V →ₗ[ℝ] ℝ)
    (hℓ : ∀ k i, ∃ n : ℤ, ℓ k (b i) = n) {v : V} (hv : ∀ k, ℓ k v = 0) :
    v ∈ span ℝ {w | w ∈ span ℤ (Set.range b) ∧ ∀ k, ℓ k w = 0} := by
  let c : Fin d → ℝ := fun i => b.repr v i
  let W : Submodule ℚ ℝ := span ℚ (Set.range c)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  let e := Module.finBasis ℚ W
  let q : Fin d → Fin (Module.finrank ℚ W) → ℚ := fun i j =>
    e.repr ⟨c i, subset_span ⟨i, rfl⟩⟩ j
  have hc : ∀ i, c i = ∑ j, (q i j : ℝ) * (e j : ℝ) := fun i => by
    have h := congrArg W.subtype (e.sum_repr ⟨c i, subset_span ⟨i, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply, Rat.smul_def] at h
    exact h.symm
  let w : Fin (Module.finrank ℚ W) → V := fun j => ∑ i, (q i j : ℝ) • b i
  have hsum : v = ∑ j, (e j : ℝ) • w j := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [w, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, show b.repr v i = c i from rfl, hc i]
    exact congrArg (· • b i) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hw : ∀ k j, ℓ k (w j) = 0 := fun k => by
    choose n hn using hℓ k
    have h0 : ∑ j, (∑ i, q i j * n i) • e j = 0 := by
      refine W.injective_subtype ?_
      have h1 := hv k
      rw [hsum] at h1
      simp only [w, map_sum, map_smul, hn, smul_eq_mul] at h1
      simp only [map_sum, map_smul, map_zero, Submodule.subtype_apply, Rat.smul_def]
      rw [← h1]
      push_cast
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    intro j
    have hj := Fintype.linearIndependent_iff.1 e.linearIndependent _ h0 j
    simp only [w, map_sum, map_smul, hn, smul_eq_mul]
    exact_mod_cast hj
  rw [hsum]
  refine sum_mem fun j _ => ?_
  let D : ℕ := ∏ i, (q i j).den
  have hD : (D : ℝ) ≠ 0 := by simp [D, Finset.prod_ne_zero_iff]
  have hmem : (D : ℝ) • w j ∈ span ℤ (Set.range b) := by
    simp only [w, Finset.smul_sum, smul_smul]
    refine sum_mem fun i _ => ?_
    obtain ⟨m, hm⟩ : (q i j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have he : (D : ℝ) * (q i j : ℝ) = ((m * (q i j).num : ℤ) : ℝ) := by
      rw [hm, Nat.cast_mul, Rat.cast_def]
      push_cast
      field_simp
    rw [he, Int.cast_smul_eq_zsmul]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hin : (D : ℝ) • w j ∈ span ℝ {w | w ∈ span ℤ (Set.range b) ∧ ∀ k, ℓ k w = 0} :=
    subset_span ⟨hmem, fun k => by rw [map_smul, hw k j, smul_zero]⟩
  rw [← inv_smul_smul₀ hD (w j), smul_smul]
  exact smul_mem _ _ hin

end Submodule

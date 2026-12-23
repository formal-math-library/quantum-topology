/-
The product of formal functionals on the fields is their product as functions.
-/
import Canon.Lemmas.FieldTheory.BV.Tensor
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Products of functionals as functions on the fields

A functional `F` of degree `k` on the fields has the value `F (φ ⊗ ⋯ ⊗ φ) / k!` at a field `φ`.
At a field without components of odd degree the value of a product is the product of the values:
the powers of the field carry no signs, and there are `(k + l)! / (k! l!)` shuffles.

## Main results

* `BVTheory.shuffleProduct_pow`: the product of two functionals.
* `BVTheory.shuffleProduct_eq_sum_perm`: it is the product of the symmetric algebra.
* `BVTheory.jetMul_pow`: the product of two formal functionals, as power series in `t` for the
  fields `t φ`.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ} {φ : M → Fin E.size → ℝ}

/-- The powers of a smooth field are smooth. -/
theorem isSmoothKernel_pow (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ) :
    IsSmoothKernel (fun x α => ∏ i, φ (x i) (α i) : Kernel E k) :=
  contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun i _ =>
    (contMDiff_pi_space.1 hφ (α i)).comp (contMDiff_pow_apply i)

/-- Permutations fix the powers of a field without components of odd degree. -/
theorem reindex_pow (h : ∀ x a, Odd (E.degree a) → φ x a = 0) (π : Equiv.Perm (Fin k)) :
    reindex π (fun x α => ∏ i, φ (x i) (α i) : Kernel E k) = fun x α => ∏ i, φ (x i) (α i) := by
  funext x α
  rw [reindex, show ∏ i, φ ((x ∘ π) i) ((α ∘ π) i) = ∏ i, φ (x i) (α i) from
    Equiv.prod_comp π fun i => φ (x i) (α i)]
  by_cases h0 : ∃ i, Odd (E.degree (α i))
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ hi), mul_zero]
  · have he : ∀ i, Even (E.degree (α i)) := fun i => Int.not_odd_iff_even.1 fun hi => h0 ⟨i, hi⟩
    rw [koszulSign, Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_, one_mul]
    split_ifs
    · exact ((he _).mul_right _).neg_one_zpow
    · rfl

/-- The tensor product of two functionals on the powers of a field without components of odd
degree. -/
theorem tensor_pow {F : Functional E k} {G : Functional E l} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ)
    (h : ∀ x a, Odd (E.degree a) → φ x a = 0) :
    tensor F G (fun x α => ∏ i, φ (x i) (α i)) =
      F (fun x α => ∏ i, φ (x i) (α i)) * G fun x α => ∏ i, φ (x i) (α i) := by
  have hs : ∀ (x : Fin k → M) (α : Fin k → Fin E.size),
      tensorSlice x α (fun x α => ∏ i, φ (x i) (α i) : Kernel E (k + l)) =
        (∏ i, φ (x i) (α i)) • (fun x α => ∏ i, φ (x i) (α i) : Kernel E l) := fun x α => by
    funext y β
    simp only [tensorSlice, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.smul_apply,
      smul_eq_mul]
    by_cases h0 : ∃ i, Odd (E.degree (α i))
    · obtain ⟨i, hi⟩ := h0
      rw [show ∏ i, φ (x i) (α i) = 0 from Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ hi)]
      simp
    · have he : Even (E.wordDegree α) := Finset.even_sum _ fun i _ =>
        Int.not_odd_iff_even.1 fun hi => h0 ⟨i, hi⟩
      rw [(he.mul_right _).neg_one_zpow, one_mul]
  rw [tensor_apply]
  simp only [hs, hG.map_smul _ _ ((isAdmissible_iff hGc).2 (isSmoothKernel_pow hφ))]
  rw [mul_comm, ← hF.map_smul _ _ ((isAdmissible_iff hFc).2 (isSmoothKernel_pow hφ))]
  exact congrArg F (funext fun x => funext fun α => mul_comm _ _)

/-- **The product of two functionals is their product as functions** of a field without components
of odd degree.  The value of a functional of degree `k` at the field is its value at the `k`-th
power of the field, divided by `k!`. -/
theorem shuffleProduct_pow {F : Functional E k} {G : Functional E l} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ)
    (h : ∀ x a, Odd (E.degree a) → φ x a = 0) :
    shuffleProduct F G (fun x α => ∏ i, φ (x i) (α i)) / (k + l).factorial =
      F (fun x α => ∏ i, φ (x i) (α i)) / k.factorial *
        (G (fun x α => ∏ i, φ (x i) (α i)) / l.factorial) := by
  have hc : ((k + l).factorial : ℝ) = k.factorial * l.factorial * (shuffles k l).card := by
    have h := sum_perm_eq_smul_sum_shuffles (k := k) (l := l) (fun _ => (1 : ℕ)) fun _ _ _ => rfl
    exact_mod_cast (by simpa [Fintype.card_perm] using h)
  have h0 : ((shuffles k l).card : ℝ) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hc
    exact Nat.cast_ne_zero.2 (k + l).factorial_ne_zero hc
  rw [shuffleProduct, Finset.sum_congr rfl fun π _ => by
    rw [reindex_pow h, tensor_pow hF hFc hG hGc hφ h], Finset.sum_const, nsmul_eq_mul, hc,
    mul_comm _ ((shuffles k l).card : ℝ), mul_div_mul_left _ _ h0, div_mul_div_comm]

/-- **The product of symmetric functionals is that of the symmetric algebra**: the sum of their
tensor product over all permutations of the fields, with Koszul signs, divided by `k! l!`. -/
theorem shuffleProduct_eq_sum_perm [IsManifold (𝓡 n) ∞ M] [T2Space M] {F : Functional E k}
    {G : Functional E l} (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G)) (hFs : IsSymmetric F)
    (hGs : IsSymmetric G) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    shuffleProduct F G s =
      (∑ π : Equiv.Perm (Fin (k + l)), tensor F G (reindex π s)) /
        (k.factorial * l.factorial) := by
  rw [sum_perm_eq_smul_sum_shuffles (fun π => tensor F G (reindex π s)) fun σ τ ρ => by
    rw [← reindex_reindex, tensor_reindex_blockPerm hF hFc hG hGc hFs hGs σ τ (hs.reindex ρ)],
    nsmul_eq_mul, Nat.cast_mul, shuffleProduct, mul_div_cancel_left₀]
  positivity

/-- **The product of two formal functionals is their product as functions** of a field without
components of odd degree: their Taylor series along the multiples `t φ` of the field are
multiplied. -/
theorem jetMul_pow {A B : Jet E} (hA : ∀ k, IsDistribution (A k) ∧ IsCompact (distSupport (A k)))
    (hB : ∀ k, IsDistribution (B k) ∧ IsCompact (distSupport (B k)))
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ)
    (h : ∀ x a, Odd (E.degree a) → φ x a = 0) :
    PowerSeries.mk (fun m => jetMul A B m (fun x α => ∏ i, φ (x i) (α i)) / m.factorial) =
      PowerSeries.mk (fun m => A m (fun x α => ∏ i, φ (x i) (α i)) / m.factorial) *
        PowerSeries.mk fun m => B m (fun x α => ∏ i, φ (x i) (α i)) / m.factorial := by
  ext m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, ← Finset.sum_coe_sort (antidiagonal m), jetMul,
    Finset.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨i, j⟩, hp⟩ := p
  obtain rfl : i + j = m := Finset.mem_antidiagonal.1 hp
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact shuffleProduct_pow (hA i).1 (hA i).2 (hB j).1 (hB j).2 hφ h

end BVTheory

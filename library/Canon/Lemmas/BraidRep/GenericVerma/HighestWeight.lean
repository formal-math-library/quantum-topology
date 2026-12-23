/-
The highest weight spaces over the Laurent polynomials by the actions of `K` and `E`.
-/
import Canon.Lemmas.BraidRep.GenericVerma.Integral

/-!
# Highest weight spaces by the actions of `K` and `E`

Jackson and Kerler define the highest weight spaces by the actions of `K` and `E` on a tensor power
of the generic Verma module.  Over the ring of Laurent polynomials the vectors of one weight are the
combinations of the pure tensors of basis vectors with one sum of the indices.

## Main definitions and results

* `QuantumGroup.GenericVerma.laurentK`: the operator `K ⊗ ⋯ ⊗ K` over the Laurent polynomials.
* `QuantumGroup.GenericVerma.mem_highest_iff_laurentK`: the highest weight space is the kernel of
  `E` in an eigenspace of `K`.
-/

open scoped TensorProduct

noncomputable section

/-- The eigenvectors of an operator that is diagonal in a basis are the combinations of the vectors
of the basis with the same eigenvalue. -/
theorem Module.Basis.apply_eq_smul_iff_of_diagonal {R M ι : Type*} [CommSemiring R]
    [IsCancelMulZero R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M)
    {K : Module.End R M} {μ : ι → R} (hK : ∀ i, K (b i) = μ i • b i) {c : R} {x : M} :
    K x = c • x ↔ x ∈ Submodule.span R (b '' {i | μ i = c}) := by
  have h : ∀ i, b.repr (K x) i = μ i * b.repr x i := fun i => by
    have e : Finsupp.lapply i ∘ₗ b.repr.toLinearMap ∘ₗ K =
        μ i • Finsupp.lapply i ∘ₗ b.repr.toLinearMap := b.ext fun j => by
      by_cases hj : j = i <;> simp [hK, hj]
    exact LinearMap.congr_fun e x
  rw [Module.Basis.mem_span_image, ← b.repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun i => ?_
  rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, or_comm,
    Finset.mem_coe, Finsupp.mem_support_iff, ne_eq, ← or_iff_not_imp_left]
  rfl

namespace QuantumGroup.GenericVerma

/-- The operator `K ⊗ ⋯ ⊗ K` on the tensor power over `ℤ[q^{±1}, s^{±1}]` of the free module with
basis `v_0, v_1, …`, where `K v_j = s q^(-2j) v_j`. -/
def laurentK (n : ℕ) : Module.End Laurent (⨂[Laurent]^n (ℕ →₀ Laurent)) :=
  PiTensorProduct.map fun _ => Finsupp.linearCombination Laurent fun j : ℕ =>
    Finsupp.single j (laurentWeight j : Laurent)

/-- The operator `K ⊗ ⋯ ⊗ K` multiplies a pure tensor of basis vectors by `s^n q^(-2l)`, where `l`
is the sum of the indices. -/
theorem laurentK_tensorBasis (n : ℕ) (α : Fin n → ℕ) :
    laurentK n (tensorBasis Laurent n α) =
      MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * ((∑ i, α i : ℕ) : ℤ), (n : ℤ))) •
        tensorBasis Laurent n α := by
  have h : ∏ m, (laurentWeight (α m) : Laurent) =
      MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * ((∑ i, α i : ℕ) : ℤ), (n : ℤ))) := by
    have e : ∀ m, (laurentWeight (α m) : Laurent) =
        MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * (α m : ℤ), (1 : ℤ))) := fun m => rfl
    simp only [e, ← map_prod, ← ofAdd_sum]
    congr 2
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, Finset.mul_sum]
    · simp [Prod.snd_sum]
  rw [tensorBasis_apply, laurentK, PiTensorProduct.map_tprod, ← h, ← MultilinearMap.map_smul_univ]
  exact congrArg _ (funext fun m => by simp)

/-- **The highest weight spaces of Jackson and Kerler.**  The space `W_{n,l}` consists of the
vectors that `K ⊗ ⋯ ⊗ K` multiplies by `s^n q^(-2l)` and `E` kills. -/
theorem mem_highest_iff_laurentK {n l : ℕ} {x : ⨂[Laurent]^n (ℕ →₀ Laurent)} :
    x ∈ highest n l ↔
      laurentK n x = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * (l : ℤ), (n : ℤ))) • x ∧
        laurentE n x = 0 := by
  rw [highest_eq, Submodule.mem_inf, LinearMap.mem_ker,
    (tensorBasis Laurent n).apply_eq_smul_iff_of_diagonal (laurentK_tensorBasis n)]
  have h : {α : Fin n → ℕ | ∑ i, α i = l} = {α | MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
      (Multiplicative.ofAdd (-2 * ((∑ i, α i : ℕ) : ℤ), (n : ℤ))) =
        MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * (l : ℤ), (n : ℤ)))} := by
    ext α
    refine ⟨fun h => by rw [Set.mem_ofPred_eq] at h ⊢; rw [h], fun h => ?_⟩
    have e := congrArg Prod.fst (Multiplicative.ofAdd.injective (MonoidAlgebra.of_injective h))
    exact_mod_cast mul_left_cancel₀ (by norm_num : (-2 : ℤ) ≠ 0) e
  rw [h]

end QuantumGroup.GenericVerma

end

/-
The monomials of `O_q(SL₂)` and the upper crystal lattice.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.KeyFormula

/-!
# The monomials of `O_q(SL₂)` lie in the upper crystal lattice

Let `L` be the lattice of linear forms on the quantum group of `sl₂` that is spanned, over the ring
`A₀` of rational functions regular at `q = 0`, by the matrix coefficients
`x ↦ (x q ^ (k (n - k)) F^(k) u_n)_p` of the simple modules `V(n)`.  The linear forms of the
monomials `c ^ i a ^ m b ^ j` and `c ^ i d ^ m b ^ j` lie in `L`, and modulo `q L` each of them is
one of these matrix coefficients.

## Main results

* `IsPairing.monomial_a_mem_weylLattice`: the monomials `c ^ i a ^ m b ^ j`.
* `IsPairing.monomial_d_mem_weylLattice`: the monomials `c ^ i d ^ m b ^ j`.
-/

open scoped TensorProduct Pointwise

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2 Crystal

/-- If `w` in a lattice `L` is the sum of `u x`, for a rational function `u` with value `1` at
`q = 0`, and an element of `q L`, then `x` lies in `L` and is congruent to `w` modulo `q L`. -/
theorem mem_and_sub_mem_of_eq_smul_add {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    {L : Submodule regularAtZero V} {u : RatFunc ℚ} {x y w : V} (hu : evalZero u = 1) (hw : w ∈ L)
    (hy : y ∈ (RatFunc.X : RatFunc ℚ) • L) (h : w = u • x + y) :
    x ∈ L ∧ x - w ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [evalZero_zero] at hu
    exact zero_ne_one hu
  have hx : x ∈ L := by
    have h1 : x = (⟨u⁻¹, mem_regularAtZero_of_evalZero_eq_one (evalZero_inv_eq_one hu)⟩ :
        regularAtZero) • (w - y) := by
      rw [h, add_sub_cancel_right, Subalgebra.smul_def, inv_smul_smul₀ hu0]
    rw [h1]
    exact L.smul_mem _ (L.sub_mem hw (X_smul_le L hy))
  refine ⟨hx, ?_⟩
  obtain ⟨z, hz, rfl⟩ := (evalZero_eq_one_iff_exists u).mp hu
  have h2 : x - w = (RatFunc.X : RatFunc ℚ) • -((⟨z, hz⟩ : regularAtZero) • x) - y := by
    rw [h, add_smul, one_smul, Subalgebra.smul_def, smul_neg, smul_smul]
    abel
  rw [h2]
  exact Submodule.sub_mem _ (Submodule.smul_mem_pointwise_smul _ _ _
    (L.neg_mem (L.smul_mem _ hx))) hy

/-- The product `q ^ (r (n - r)) [n choose r]` has value `1` at `q = 0`. -/
theorem evalZero_X_pow_mul_qBinomial {n r : ℕ} (h : r ≤ n) :
    evalZero ((RatFunc.X : RatFunc ℚ) ^ (r * (n - r)) * qBinomial (genericParameter ℚ) n r) = 1 :=
  evalZero_pow_mul_qBinomial (v := genericParameter ℚ) X_mem_regularAtZero evalZero_X h

/-- The coefficients of the expansion of a matrix coefficient in monomials: the first one has value
`1` at `q = 0`. -/
theorem evalZero_coeff_zero (i m j : ℕ) :
    evalZero ((RatFunc.X : RatFunc ℚ) ^ (j * (i + m)) * (qBinomial (genericParameter ℚ) i i *
      qBinomial (genericParameter ℚ) (i + m + j) j)) = 1 := by
  rw [qBinomial_self, one_mul]
  have h := evalZero_X_pow_mul_qBinomial (n := i + m + j) (r := j) (by omega)
  rwa [Nat.add_sub_cancel] at h

/-- The coefficients of the expansion of a matrix coefficient in monomials: all but the first one
lie in `q A₀`. -/
theorem exists_coeff_succ (i m j r : ℕ) (hi : r + 1 ≤ i) (hj : r + 1 ≤ j) :
    ∃ y ∈ regularAtZero, (RatFunc.X : RatFunc ℚ) ^ (j * (i + m)) *
      (qBinomial (genericParameter ℚ) i (i - (r + 1)) *
        qBinomial (genericParameter ℚ) (i + m + j - (r + 1)) (j - (r + 1))) = RatFunc.X * y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 := evalZero_X_pow_mul_qBinomial (n := i + (r + 1)) (r := i) (by omega)
  have h2 := evalZero_X_pow_mul_qBinomial (n := i + (r + 1) + m + j) (r := j) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  have h3 := mem_regularAtZero_of_evalZero_eq_one (evalZero_mul_eq_one h1 h2)
  refine ⟨_, mul_mem (pow_mem X_mem_regularAtZero (m * (r + 1) + r * (r + 2))) h3, ?_⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
    show i + (r + 1) + m + (j + (r + 1)) - (r + 1) = i + (r + 1) + m + j by omega]
  have h4 : (j + (r + 1)) * (i + (r + 1) + m) =
      1 + (m * (r + 1) + r * (r + 2)) + i * (r + 1) + j * (i + (r + 1) + m) := by ring
  rw [h4, pow_add, pow_add, pow_add, pow_one]
  ring

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}

/-- The rescaled matrix coefficients lie in the lattice that they span. -/
theorem X_pow_smul_weylCoeff_mem {N : ℕ} (p k : Fin (N + 1)) {e : ℕ} (he : e = k * (N - k)) :
    (RatFunc.X : RatFunc ℚ) ^ e • weylCoeff ⟨N, p, k⟩ ∈ weylLattice := by
  rw [he]
  exact Submodule.subset_span ⟨⟨N, p, k⟩, rfl⟩

/-- The linear form of the monomial `c ^ i a ^ m b ^ j` lies in the upper crystal lattice `L`, and
modulo `q L` it is a rescaled matrix coefficient of the module `V(i + m + j)`. -/
theorem IsPairing.monomial_a_mem_weylLattice (h : IsPairing D ρ Ψ) (i m j : ℕ) :
    Ψ (c ^ i * a ^ m * b ^ j) ∈ weylLattice ∧
      Ψ (c ^ i * a ^ m * b ^ j) - (RatFunc.X : RatFunc ℚ) ^ (j * (i + m)) •
        weylCoeff ⟨i + m + j, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ ∈
          (RatFunc.X : RatFunc ℚ) • weylLattice := by
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ih =>
    have h1 : weylCoeff ⟨i + m + j, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ =
        (qBinomial (genericParameter ℚ) i i * qBinomial (genericParameter ℚ) (i + m + j) j) •
            Ψ (c ^ i * a ^ m * b ^ j) +
          ∑ r ∈ Finset.range (min i j), (qBinomial (genericParameter ℚ) i (i - (r + 1)) *
            qBinomial (genericParameter ℚ) (i + m + j - (r + 1)) (j - (r + 1))) •
              Ψ (c ^ (i - (r + 1)) * a ^ m * b ^ (j - (r + 1))) := by
      refine (h.weylCoeff_eq_sum_a (by simp only; omega)).trans ?_
      simp only [show i + m + j - i - j = m by omega]
      exact (Finset.sum_range_succ' _ _).trans (add_comm _ _)
    refine mem_and_sub_mem_of_eq_smul_add (evalZero_coeff_zero i m j)
      (X_pow_smul_weylCoeff_mem _ _ (by simp only; congr 1; omega)) ?_
      ((congrArg _ h1).trans ((smul_add _ _ _).trans (by rw [smul_smul])))
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    rw [Finset.mem_range, lt_min_iff] at hr
    obtain ⟨y, hy, hy'⟩ := exists_coeff_succ i m j r hr.1 hr.2
    rw [smul_smul, hy', mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.smul_mem _ (⟨y, hy⟩ : regularAtZero) (ih _ (by omega) _).1)

/-- The linear form of the monomial `c ^ i d ^ m b ^ j` lies in the upper crystal lattice `L`, and
modulo `q L` it is a rescaled matrix coefficient of the module `V(i + m + j)`. -/
theorem IsPairing.monomial_d_mem_weylLattice (h : IsPairing D ρ Ψ) (i m j : ℕ) :
    Ψ (c ^ i * d ^ m * b ^ j) ∈ weylLattice ∧
      Ψ (c ^ i * d ^ m * b ^ j) - (RatFunc.X : RatFunc ℚ) ^ (i * (j + m)) •
        weylCoeff ⟨j + m + i, ⟨m + i, by omega⟩, ⟨j + m, by omega⟩⟩ ∈
          (RatFunc.X : RatFunc ℚ) • weylLattice := by
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ih =>
    have h1 : weylCoeff ⟨j + m + i, ⟨m + i, by omega⟩, ⟨j + m, by omega⟩⟩ =
        (qBinomial (genericParameter ℚ) j j * qBinomial (genericParameter ℚ) (j + m + i) i) •
            Ψ (c ^ i * d ^ m * b ^ j) +
          ∑ r ∈ Finset.range (min j i), (qBinomial (genericParameter ℚ) j (j - (r + 1)) *
            qBinomial (genericParameter ℚ) (j + m + i - (r + 1)) (i - (r + 1))) •
              Ψ (c ^ (i - (r + 1)) * d ^ m * b ^ (j - (r + 1))) := by
      refine (h.weylCoeff_eq_sum_d (by simp only; omega)).trans ?_
      simp only [show j + m + i - (m + i) = j by omega, show j + m + i - (j + m) = i by omega,
        show m + i + (j + m) - (j + m + i) = m by omega]
      exact (Finset.sum_range_succ' _ _).trans (add_comm _ _)
    refine mem_and_sub_mem_of_eq_smul_add (evalZero_coeff_zero j m i)
      (X_pow_smul_weylCoeff_mem _ _ (by simp only [Nat.add_sub_cancel_left]; exact mul_comm _ _)) ?_
      ((congrArg _ h1).trans ((smul_add _ _ _).trans (by rw [smul_smul])))
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    rw [Finset.mem_range, lt_min_iff] at hr
    obtain ⟨y, hy, hy'⟩ := exists_coeff_succ j m i r hr.1 hr.2
    rw [smul_smul, hy', mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.smul_mem _ (⟨y, hy⟩ : regularAtZero) (ih _ (by omega) _).1)

end ComparisonTheorems.KashiwaraBasis

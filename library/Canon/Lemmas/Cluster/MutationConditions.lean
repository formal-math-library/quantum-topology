import Canon.Lemmas.Cluster.Mutation

/-!
# Mutation of quantum seeds by conditions on the exchange matrix and the toric frame

Muller defines the mutation of a quantum seed by the exchange matrix, the monomials of the vectors
that vanish at the mutated index and the quantum cluster relation.  When `q ^ (1 / 2)` is not a
root of unity, these conditions determine the compatibility matrix.

See more: Muller, *Skein and cluster algebras of marked surfaces*, Section 7.1.

## Main results

* `Cluster.QuantumSeed.isMutation_iff_exchange`: one mutation.
* `Cluster.QuantumSeed.mutationEquiv_iff_exchange`: mutation equivalence.
-/

namespace Cluster.QuantumSeed

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- A power of `v` is determined by its multiple of a monomial when `v` is not a root of unity. -/
theorem eq_of_zpow_smul_M_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (S : QuantumSeed v F ex) {a b : ℤ}
    {x : F} (hx : x ≠ 0) (h : v ^ a • x = v ^ b • x) : a = b := by
  rw [Units.smul_def, Units.smul_def, ← sub_eq_zero, ← sub_smul, S.smul_eq_zero_iff _ hx,
    sub_eq_zero] at h
  exact sub_eq_zero.1 (hv _ (by rw [zpow_sub, Units.ext h, mul_inv_cancel]))

/-- The toric frame is determined by the monomials of the vectors that vanish at an index and by
the variable there. -/
theorem M_eq_of_forall_eq_zero (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {S S' : QuantumSeed v F ex}
    (i : ι) (h : ∀ α : ι → ℤ, α i = 0 → S.M α = S'.M α)
    (hi : S.M (Pi.single i 1) = S'.M (Pi.single i 1)) : S.M = S'.M := by
  funext α
  have hα : α = Function.update α i 0 + α i • (Pi.single i 1 : ι → ℤ) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have h₀ := h (Function.update α i 0) (Function.update_self _ _ _)
  have h₁ := S.M_comm (Function.update α i 0) (Pi.single i 1)
  rw [h₀, hi, S'.M_comm] at h₁
  have h₂ := eq_of_zpow_smul_M_eq hv S' (mul_ne_zero (S'.M_ne_zero _) (S'.M_ne_zero _)) h₁
  rw [hα, S.M_add, S'.M_add, ← S.M_zpow, ← S'.M_zpow, h₀, hi, S.form_smul_right,
    S'.form_smul_right, mul_left_cancel₀ two_ne_zero h₂]

/-- The compatibility matrix is determined by the toric frame. -/
theorem Λ_eq_of_M_eq_of_not_root (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {S S' : QuantumSeed v F ex}
    (h : S.M = S'.M) : S.Λ = S'.Λ := by
  ext i j
  have h₁ := S.M_mul (Pi.single i 1) (Pi.single j 1)
  rw [h, S'.M_mul] at h₁
  simpa using (eq_of_zpow_smul_M_eq hv S' (S'.M_ne_zero _) h₁).symm

/-- **The mutation of a quantum seed** is the seed with the mutated exchange matrix, the old
monomials of the vectors vanishing at the index and the new variable of the quantum cluster
relation. -/
theorem isMutation_iff_exchange (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (i : ex)
    (S S' : QuantumSeed v F ex) :
    S.IsMutation i S' ↔ S'.B = matrixMutation (fun j : ex => (j : ι)) S.B i ∧
      (∀ α : ι → ℤ, α i = 0 → S'.M α = S.M α) ∧
      S'.M (Pi.single (i : ι) 1) =
        S.M (fun j => max (S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) +
          S.M (fun j => max (-S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
  have hT := S.isMutation_mutate i
  exact (Λ_eq_of_M_eq_of_not_root hv (M_eq_of_forall_eq_zero hv (i : ι)
    (fun α hα => (h.2.1 α hα).trans (hT.2.2.1 α hα).symm)
    (h.2.2.trans hT.2.2.2.symm))).trans hT.2.1

/-- **Mutation equivalence of quantum seeds**: a chain of reorderings of the indices and of steps
that mutate the exchange matrix, keep the monomials of the vectors vanishing at an index and change
the variable there by the quantum cluster relation. -/
theorem mutationEquiv_iff_exchange (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (S S' : QuantumSeed v F ex) :
    S.MutationEquiv S' ↔ Relation.EqvGen (fun S₁ S₂ : QuantumSeed v F ex =>
      (∃ i : ex, S₂.B = matrixMutation (fun j : ex => (j : ι)) S₁.B i ∧
        (∀ α : ι → ℤ, α i = 0 → S₂.M α = S₁.M α) ∧
        S₂.M (Pi.single (i : ι) 1) =
          S₁.M (fun j => max (S₁.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) +
            S₁.M (fun j => max (-S₁.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j)) ∨
      ∃ σ : Equiv.Perm ι, S₁.IsReordering σ S₂) S S' := by
  simp only [MutationEquiv, isMutation_iff_exchange hv]

end Cluster.QuantumSeed

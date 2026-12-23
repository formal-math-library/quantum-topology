/-
The inner product of the fermionic Fock space of finitely many modes.
-/
import Canon.Lemmas.Checks.Quantum.FermionExterior
import Canon.Quantum.FockSpace

/-!
# The antisymmetric Fock space as a Hilbert space

The exterior algebra of a Hilbert space has the inner product in which products of different length
are orthogonal and that of `v₁ ∧ ⋯ ∧ v_k` with `w₁ ∧ ⋯ ∧ w_k` is the determinant of the inner
products `⟪v_i, w_j⟫`.  With the modes `M` as orthonormal basis of the space of one fermion this is
the Fock space of `M`.

* `Checks.Quantum.exists_fockSpace_equiv`: the isomorphism.
-/

open ExteriorAlgebra Quantum.Fermion

namespace Checks.Quantum

section Order

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The annihilation operator of a state of one fermion. -/
private noncomputable def annihilate (v : M → ℂ) (x : EuclideanSpace ℂ (Finset M)) :
    EuclideanSpace ℂ (Finset M) :=
  ∑ i, star (v i) • annihilation i x

private theorem inner_creation (v : M → ℂ) (x y : EuclideanSpace ℂ (Finset M)) :
    inner ℂ (creation v x) y = inner ℂ x (annihilate v y) := by
  rw [creation_apply, annihilate, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

private theorem annihilate_creation (v w : M → ℂ) (x : EuclideanSpace ℂ (Finset M)) :
    annihilate v (creation w x) = (star v ⬝ᵥ w) • x - creation w (annihilate v x) := by
  have h (i j : M) : annihilation i (star (annihilation j) x) =
      (if i = j then x else 0) - star (annihilation j) (annihilation i x) := by
    refine eq_sub_of_add_eq ((congrArg (fun A => A x) (annihilation_mul_creation i j)).trans ?_)
    split_ifs <;> rfl
  simp only [annihilate, creation_apply, map_sum, map_smul, h, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [dotProduct, Finset.sum_smul]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

private theorem annihilate_one (v : M → ℂ) :
    annihilate v (ofExterior (1 : ExteriorAlgebra ℂ (M → ℂ))) = 0 := by
  have h := ofExterior_algebraMap (M := M) 1
  rw [map_one, one_smul] at h
  rw [h, annihilate]
  exact Finset.sum_eq_zero fun i _ => by simp [annihilation_apply_single]

/-- Annihilation takes the vectors out of an exterior product one by one. -/
private theorem annihilate_ιMulti (v : M → ℂ) {k : ℕ} (w : Fin (k + 1) → M → ℂ) :
    annihilate v (ofExterior (ιMulti ℂ (k + 1) w)) =
      ∑ j : Fin (k + 1), ((-1) ^ (j : ℕ) * (star v ⬝ᵥ w j)) •
        ofExterior (ιMulti ℂ k (w ∘ j.succAbove)) := by
  induction k with
  | zero =>
    rw [ιMulti_succ_apply, ofExterior_ι_mul, annihilate_creation, ιMulti_zero_apply, annihilate_one,
      map_zero, sub_zero]
    simp
  | succ k ih =>
    rw [ιMulti_succ_apply, ofExterior_ι_mul, annihilate_creation, Fin.sum_univ_succ, sub_eq_add_neg,
      ih, map_sum, ← Finset.sum_neg_distrib]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← ofExterior_ι_mul, ιMulti_succ_apply (w ∘ _), ← neg_smul]
      congr 1
      · simp only [Fin.val_succ, pow_succ, Matrix.vecTail, Function.comp_apply]
        ring
      · congr 3
        funext i
        simp [Matrix.vecTail]

private theorem inner_ιMulti {k : ℕ} (v w : Fin k → M → ℂ) :
    inner ℂ (ofExterior (ιMulti ℂ k v)) (ofExterior (ιMulti ℂ k w)) =
      (Matrix.of fun i j => star (v i) ⬝ᵥ w j).det := by
  induction k with
  | zero =>
    have h := ofExterior_algebraMap (M := M) 1
    rw [map_one, one_smul] at h
    rw [ιMulti_zero_apply, ιMulti_zero_apply, h, Matrix.det_isEmpty]
    simp
  | succ k ih =>
    rw [ιMulti_succ_apply v, ofExterior_ι_mul, inner_creation, annihilate_ιMulti, inner_sum,
      Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, ih]
    rfl

private theorem inner_ιMulti_of_ne {k l : ℕ} (h : k ≠ l) (v : Fin k → M → ℂ) (w : Fin l → M → ℂ) :
    inner ℂ (ofExterior (ιMulti ℂ k v)) (ofExterior (ιMulti ℂ l w)) = 0 := by
  induction k generalizing l with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.symm
    rw [← inner_conj_symm, ιMulti_succ_apply w, ofExterior_ι_mul, inner_creation,
      ιMulti_zero_apply, annihilate_one, inner_zero_right, map_zero]
  | succ k ih =>
    rw [ιMulti_succ_apply v, ofExterior_ι_mul, inner_creation]
    cases l with
    | zero => rw [ιMulti_zero_apply, annihilate_one, inner_zero_right]
    | succ l =>
      rw [annihilate_ιMulti, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_right, ih (by omega), mul_zero]

end Order

/-- **The antisymmetric Fock space of the modes `M` is the exterior algebra of `ℓ²(M)` as a Hilbert
space**: products of different length are orthogonal, and the inner product of `v₁ ∧ ⋯ ∧ v_k` with
`w₁ ∧ ⋯ ∧ w_k` is the determinant of the `⟪v_i, w_j⟫`. -/
theorem exists_fockSpace_equiv (M : Type*) [Fintype M] :
    ∃ Φ : ExteriorAlgebra ℂ (EuclideanSpace ℂ M) ≃ₗ[ℂ] FockSpace M,
      (∀ (k : ℕ) (v w : Fin k → EuclideanSpace ℂ M),
        inner ℂ (Φ (ιMulti ℂ k v)) (Φ (ιMulti ℂ k w)) =
          (Matrix.of fun i j => inner ℂ (v i) (w j)).det) ∧
      ∀ (k l : ℕ) (v : Fin k → EuclideanSpace ℂ M) (w : Fin l → EuclideanSpace ℂ M), k ≠ l →
        inner ℂ (Φ (ιMulti ℂ k v)) (Φ (ιMulti ℂ l w)) = 0 := by
  let _ : LinearOrder M := LinearOrder.lift' (Fintype.equivFin M) (Fintype.equivFin M).injective
  let e := WithLp.linearEquiv 2 ℂ (M → ℂ)
  have he : Function.Bijective (ExteriorAlgebra.map e.toLinearMap) :=
    ⟨(leftInverse_map_iff (g := e.symm.toLinearMap).2 e.symm_apply_apply).injective,
      (leftInverse_map_iff (f := e.symm.toLinearMap).2 e.apply_symm_apply).surjective⟩
  have hi : ∀ {k : ℕ} (v : Fin k → EuclideanSpace ℂ M),
      ExteriorAlgebra.map e.toLinearMap (ιMulti ℂ k v) = ιMulti ℂ k (e ∘ v) := fun v =>
    map_apply_ιMulti _ _
  refine ⟨.ofBijective (ofExterior ∘ₗ (ExteriorAlgebra.map e.toLinearMap).toLinearMap)
    (bijective_ofExterior.comp he), fun k v w => ?_, fun k l v w h => ?_⟩
  · refine Eq.trans (congrArg₂ (fun a b => inner ℂ (ofExterior a) (ofExterior b)) (hi v) (hi w))
      ((inner_ιMulti _ _).trans (congrArg (fun A => (Matrix.of A).det) (funext₂ fun i j => ?_)))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  · exact Eq.trans (congrArg₂ (fun a b => inner ℂ (ofExterior a) (ofExterior b)) (hi v) (hi w))
      (inner_ιMulti_of_ne h _ _)

end Checks.Quantum

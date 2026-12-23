import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Irreducible

/-!
# Representations of the chiral algebra of a lattice

In every representation the modes of the current form a Heisenberg algebra, and the vertex operators
are determined by their action on the vectors which the positive modes kill.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

open scoped IsMulCommutative in
/-- Commuting endomorphisms may be substituted into polynomials. -/
theorem exists_algHom {M : Type*} [AddCommGroup M] [Module ℂ M] (A : ℕ → Module.End ℂ M)
    (h : ∀ i j, A i * A j = A j * A i) : ∃ φ : Fock →ₐ[ℂ] Module.End ℂ M, ∀ i, φ (X i) = A i := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := Set.range A) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h i j)
  exact ⟨(Algebra.adjoin ℂ (Set.range A)).val.comp
    (aeval fun i => ⟨A i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => by simp⟩

section Products

variable (N : ℕ) [NeZero N]

theorem intCast_div_root (i : ℤ) : ((2 * N * i : ℤ) : ℂ) / root N = i * root N := by
  have h := root_sq N
  push_cast at h ⊢
  rw [div_eq_iff (root_ne_zero N)]
  linear_combination -(i : ℂ) * h

theorem ncoeff_currentState_currentState (n : ℕ) :
    ncoeff (action N 0 (currentState N)) n (currentState N) =
      if n = 1 then (latticeAlgebra N).vacuum else 0 := by
  refine Subtype.ext ?_
  rw [coe_ncoeff_action_currentState, currentState, currentMode_single, Int.cast_zero, zero_div]
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, mode_zero, zero_smul, Finsupp.single_zero, if_neg zero_ne_one]
    rfl
  · have h : mode 0 1 (X 0) = 1 := by simpa using mode_pos 0 0 (X 0)
    rw [zero_add, Nat.cast_one, h, if_pos rfl]
    rfl
  · rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n + 1 : ℕ) + 1 by push_cast; ring, mode_pos,
      pderiv_X_of_ne (by omega), smul_zero, Finsupp.single_zero, if_neg (by omega)]
    rfl

theorem ncoeff_currentState_vertexState (n : ℕ) (i : ℤ) :
    ncoeff (action N 0 (currentState N)) n (vertexState N i) =
      if n = 0 then (i * root N : ℂ) • vertexState N i else 0 := by
  refine Subtype.ext ?_
  rw [coe_ncoeff_action_currentState, vertexState, currentMode_single]
  cases n with
  | zero =>
    rw [if_pos rfl, Nat.cast_zero, mode_zero, intCast_div_root, ← Finsupp.smul_single]
    rfl
  | succ n =>
    rw [if_neg n.succ_ne_zero, Nat.cast_succ, mode_pos, pderiv_one, smul_zero, Finsupp.single_zero]
    rfl

/-- The derivative of a vertex operator. -/
theorem ncoeff_conformalVector_vertexState (i : ℤ) :
    ncoeff (action N 0 (latticeAlgebra N).conformalVector) 0 (vertexState N i) =
      (i * root N : ℂ) • ncoeff (action N 0 (currentState N)) (-1) (vertexState N i) := by
  refine Subtype.ext ?_
  rw [coe_ncoeff_action_conformalVector, Submodule.coe_smul, coe_ncoeff_action_currentState,
    vertexState, ncoeff_conformal_zero, translationSum_single, translation.map_one_eq_zero,
    zero_add, currentMode_single, intCast_div_root, ← Finsupp.smul_single]

/-- The leading product of two vertex operators. -/
theorem ncoeff_vertexState_vertexState (i k : ℤ) (j : ℕ) :
    ncoeff (action N 0 (vertexState N k)) (-1 - 2 * N * k * i + j) (vertexState N i) =
      if j = 0 then vertexState N (i + k) else 0 := by
  refine Subtype.ext ?_
  have hN := two_mul_ne_zero' N
  rw [coe_ncoeff_action_vertexState, vertexState, vertexMode_single, cocycle,
    if_pos (dvd_mul_right _ _), one_smul, mul_assoc _ k (2 * N * i), Int.mul_ediv_cancel_left _ hN,
    show -(-1 - 2 * N * k * i + j) - 1 - k * (2 * N * i) = -(j : ℤ) by ring, ← mul_add]
  cases j with
  | zero =>
    rw [if_pos rfl, Nat.cast_zero, neg_zero, ← Nat.cast_zero, expMode_one, creation_zero]
    rfl
  | succ j =>
    rw [if_neg j.succ_ne_zero, expMode_one_of_neg _ (by omega), Finsupp.single_zero]
    rfl

end Products

section Representation

variable {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {YM : sector N 0 →ₗ[ℂ] VertexOperator ℂ M}

theorem field_latticeAlgebra : (latticeAlgebra N).field = action N 0 := rfl

/-- The modes of the current form a Heisenberg algebra. -/
theorem current_commutator (hM : (latticeAlgebra N).IsRepresentation YM) (m n : ℤ) (v : M) :
    ncoeff (YM (currentState N)) m (ncoeff (YM (currentState N)) n v) =
      ncoeff (YM (currentState N)) n (ncoeff (YM (currentState N)) m v) +
        if m + n = 0 then (m : ℂ) • v else 0 := by
  rw [ncoeff_ncoeff hM.2]
  congr 1
  simp only [field_latticeAlgebra, ncoeff_currentState_currentState]
  rw [finsum_eq_single _ 1 fun j hj => by
    rw [if_neg hj, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero],
    if_pos rfl, hM.1, Ring.choose_one_right]
  split_ifs with h h' h'
  · rw [Module.End.one_apply]
  · omega
  · omega
  · rw [LinearMap.zero_apply, smul_zero]

/-- The commutators of the current with the vertex operators. -/
theorem current_vertex (hM : (latticeAlgebra N).IsRepresentation YM) (i m n : ℤ) (v : M) :
    ncoeff (YM (currentState N)) m (ncoeff (YM (vertexState N i)) n v) =
      ncoeff (YM (vertexState N i)) n (ncoeff (YM (currentState N)) m v) +
        (i * root N : ℂ) • ncoeff (YM (vertexState N i)) (m + n) v := by
  rw [ncoeff_ncoeff hM.2]
  congr 1
  simp only [field_latticeAlgebra, ncoeff_currentState_vertexState]
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [if_neg hj, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero],
    if_pos rfl, Ring.choose_zero_right, one_smul, map_smul, map_smul, Nat.cast_zero, sub_zero]
  rfl

/-- The differential equation of the vertex operators. -/
theorem vertex_derivative (hM : (latticeAlgebra N).IsRepresentation YM) (i n : ℤ) (v : M) :
    (-n : ℂ) • ncoeff (YM (vertexState N i)) (n - 1) v = (i * root N : ℂ) •
      (∑ᶠ l : ℕ, ncoeff (YM (currentState N)) (-1 - l) (ncoeff (YM (vertexState N i)) (n + l) v) +
        ∑ᶠ l : ℕ, ncoeff (YM (vertexState N i)) (n - 1 - l)
          (ncoeff (YM (currentState N)) l v)) := by
  have h := LinearMap.congr_fun (ncoeff_translation hM (vertexState N i) n) v
  rw [field_latticeAlgebra, ncoeff_conformalVector_vertexState, map_smul, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg] at h
  rw [← ncoeff_product_neg_one, ← field_ncoeff hM.2, ← h]
  rfl

end Representation

end ComplementaryLemmas.LatticeBoson

/-
Jordan matrices with several eigenvalues, over an algebra and over the matrices of a
representation.
-/
import Canon.Lemmas.ComplementaryLemmas.TraceFormula.JordanType
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Jordan matrices with several eigenvalues

Block diagonal matrices whose blocks have different eigenvalues are conjugate exactly if the blocks
are.  So matrices in Jordan form are determined, up to conjugation, by the sizes of the Jordan
blocks for each eigenvalue, and a representation of an algebra by `d × d` matrices repeats each of
them `d` times.

## Main statements

* `ComplementaryLemmas.TraceFormula.exists_conj_blockDiagonal'_iff`: conjugacy is that of the blocks.
* `ComplementaryLemmas.TraceFormula.exists_conj_smul_jordanMatrix_iff`: the transfer of Jordan matrices
  with several eigenvalues.
-/

open scoped Matrix

namespace ComplementaryLemmas.TraceFormula

variable {k K D τ κ : Type*} {m n : τ → Type*} {ι η : τ → Type*}

section Blocks

variable [Fintype τ] [DecidableEq τ] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- Block diagonal matrices with conjugate blocks are conjugate. -/
theorem exists_conj_blockDiagonal' [Semiring K] {A : ∀ i, Matrix (m i) (m i) K}
    {B : ∀ i, Matrix (n i) (n i) K} (h : ∀ i, ∃ (P : Matrix (m i) (n i) K)
      (Q : Matrix (n i) (m i) K), P * Q = 1 ∧ Q * P = 1 ∧ A i * P = P * B i) :
    ∃ (P : Matrix (Σ i, m i) (Σ i, n i) K) (Q : Matrix (Σ i, n i) (Σ i, m i) K),
      P * Q = 1 ∧ Q * P = 1 ∧ Matrix.blockDiagonal' A * P = P * Matrix.blockDiagonal' B := by
  choose P Q hPQ hQP h using h
  refine ⟨Matrix.blockDiagonal' P, Matrix.blockDiagonal' Q, ?_, ?_, ?_⟩
  · rw [← Matrix.blockDiagonal'_mul, funext hPQ]
    exact Matrix.blockDiagonal'_one
  · rw [← Matrix.blockDiagonal'_mul, funext hQP]
    exact Matrix.blockDiagonal'_one
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, funext h]

end Blocks

/-- Only zero intertwines two matrices with a single eigenvalue each if these are different. -/
theorem eq_zero_of_mul_eq_mul [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {a b : K} (hab : a ≠ b) {A : Matrix m m K} {B : Matrix n n K}
    (hA : IsNilpotent (A - a • 1)) (hB : IsNilpotent (B - b • 1)) {P : Matrix m n K}
    (h : A * P = P * B) : P = 0 := by
  obtain ⟨N, hN⟩ := hA
  have h1 : (A - a • 1) * P = P * (B - a • 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  have h2 : ∀ N : ℕ, (A - a • 1) ^ N * P = P * (B - a • 1) ^ N := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  have h3 : IsUnit (B - a • 1) := by
    have hu : IsUnit ((b - a) • (1 : Matrix n n K)) :=
      (isUnit_one (M := Matrix n n K)).smul (Units.mk0 (b - a) (sub_ne_zero.2 hab.symm))
    have := hB.isUnit_add_left_of_commute hu ((Commute.one_right _).smul_right _)
    rwa [sub_smul, sub_add_sub_comm, add_comm (a • _), add_sub_add_left_eq_sub] at this
  obtain ⟨u, hu⟩ := h3.pow N
  have h4 := h2 N
  rw [hN, Matrix.zero_mul, ← hu] at h4
  have h5 := congrArg (· * (↑u⁻¹ : Matrix n n K)) h4
  simpa [Matrix.mul_assoc] using h5.symm

/-- A matrix that intertwines block diagonal matrices with different eigenvalues is block
diagonal. -/
theorem eq_blockDiagonal' [Field K] [Fintype τ] [DecidableEq τ] [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {a : τ → K}
    (ha : Function.Injective a) {A : ∀ i, Matrix (m i) (m i) K} {B : ∀ i, Matrix (n i) (n i) K}
    (hA : ∀ i, IsNilpotent (A i - a i • 1)) (hB : ∀ i, IsNilpotent (B i - a i • 1))
    {P : Matrix (Σ i, m i) (Σ i, n i) K}
    (h : Matrix.blockDiagonal' A * P = P * Matrix.blockDiagonal' B) :
    P = Matrix.blockDiagonal' P.blockDiag' := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij
    exact (Matrix.blockDiagonal'_apply_eq P.blockDiag' i x y).symm
  rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  have h0 : P.submatrix (Sigma.mk i) (Sigma.mk j) = 0 := by
    refine eq_zero_of_mul_eq_mul (ha.ne hij) (hA i) (hB j) ?_
    ext x y
    have := congrFun (congrFun h ⟨i, x⟩) ⟨j, y⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma,
      Finset.sum_eq_single i, Finset.sum_eq_single j] at this
    · simpa [Matrix.mul_apply, Matrix.blockDiagonal'_apply_eq] using this
    · exact fun l _ hl => Finset.sum_eq_zero fun z _ => by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hl, mul_zero]
    · simp
    · exact fun l _ hl => Finset.sum_eq_zero fun z _ => by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hl.symm, zero_mul]
    · simp
  exact congrFun (congrFun h0 x) y

/-- **Block diagonal matrices whose blocks have different eigenvalues** are conjugate exactly if the
blocks are. -/
theorem exists_conj_blockDiagonal'_iff [Field K] [Fintype τ] [DecidableEq τ] [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {a : τ → K}
    (ha : Function.Injective a) {A : ∀ i, Matrix (m i) (m i) K} {B : ∀ i, Matrix (n i) (n i) K}
    (hA : ∀ i, IsNilpotent (A i - a i • 1)) (hB : ∀ i, IsNilpotent (B i - a i • 1)) :
    (∃ (P : Matrix (Σ i, m i) (Σ i, n i) K) (Q : Matrix (Σ i, n i) (Σ i, m i) K),
        P * Q = 1 ∧ Q * P = 1 ∧ Matrix.blockDiagonal' A * P = P * Matrix.blockDiagonal' B) ↔
      ∀ i, ∃ (P : Matrix (m i) (n i) K) (Q : Matrix (n i) (m i) K),
        P * Q = 1 ∧ Q * P = 1 ∧ A i * P = P * B i := by
  refine ⟨?_, exists_conj_blockDiagonal'⟩
  rintro ⟨P, Q, hPQ, hQP, h⟩
  have h' : Matrix.blockDiagonal' B * Q = Q * Matrix.blockDiagonal' A := by
    rw [← Matrix.one_mul (Matrix.blockDiagonal' B), ← hQP, Matrix.mul_assoc Q, ← h,
      Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hP := eq_blockDiagonal' ha hA hB h
  have hQ := eq_blockDiagonal' ha hB hA h'
  rw [hP, hQ, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one,
    Matrix.blockDiagonal'_inj] at hPQ hQP
  rw [hP, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_inj] at h
  exact fun i => ⟨P.blockDiag' i, Q.blockDiag' i, congrFun hPQ i, congrFun hQP i, congrFun h i⟩

/-- A Jordan matrix less the identity is nilpotent. -/
theorem isNilpotent_jordanMatrix_sub_one [Field K] [Fintype τ] [DecidableEq τ] (b : τ → ℕ) :
    IsNilpotent (jordanMatrix K b - 1) := by
  refine ⟨∑ i, b i, ?_⟩
  rw [jordanMatrix_sub_one_pow]
  ext x y
  refine if_neg fun h => ?_
  have h1 := Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_univ y.1)
  have h2 := y.2.2
  omega

/-- The places in the blocks for several eigenvalues, each repeated for every `k`. -/
def repeatSigmaEquiv (κ : Type*) (b : ∀ i, ι i → ℕ) :
    (Σ i, Σ j, Fin (b i j)) × κ ≃ Σ i, Σ p : ι i × κ, Fin (b i p.1) :=
  (Equiv.sigmaProdDistrib _ κ).trans (Equiv.sigmaCongrRight fun i => repeatEquiv κ (b i))

/-- A representation of an algebra by `d × d` matrices carries a matrix in Jordan form to the one in
which each block is repeated `d` times, up to a permutation of the basis. -/
theorem comp_map_blockDiagonal' [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring D]
    [Algebra k D] [Fintype κ] [DecidableEq κ] [DecidableEq τ] [∀ i, DecidableEq (ι i)]
    (φ : D →ₐ[k] Matrix κ κ K) (a : τ → k) (b : ∀ i, ι i → ℕ) :
    Matrix.comp _ _ _ _ K
        ((Matrix.blockDiagonal' fun i => a i • jordanMatrix D (b i)).map φ) =
      (Matrix.blockDiagonal' fun i =>
        algebraMap k K (a i) • jordanMatrix K fun p : ι i × κ => b i p.1).submatrix
          (repeatSigmaEquiv κ b) (repeatSigmaEquiv κ b) := by
  ext ⟨⟨i, x⟩, u⟩ ⟨⟨j, y⟩, v⟩
  change φ (Matrix.blockDiagonal' (fun i => a i • jordanMatrix D (b i)) ⟨i, x⟩ ⟨j, y⟩) u v =
    Matrix.blockDiagonal' (fun i => algebraMap k K (a i) • jordanMatrix K fun p : ι i × κ =>
      b i p.1) ⟨i, repeatEquiv κ (b i) (x, u)⟩ ⟨j, repeatEquiv κ (b j) (y, v)⟩
  by_cases hij : i = j
  · subst hij
    have := congrFun (congrFun (comp_map_jordanMatrix (φ : D →+* Matrix κ κ K) (b i)) (x, u)) (y, v)
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply,
      map_smul, Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def, smul_eq_mul]
    exact congrArg _ this
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
      map_zero, Matrix.zero_apply]

variable [Fintype τ] [DecidableEq τ] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Fintype (η i)] [∀ i, DecidableEq (η i)]

/-- **Matrices in Jordan form** are conjugate exactly if, for each eigenvalue, the sizes of the
blocks are the same, each equally often. -/
theorem exists_conj_blockDiagonal'_jordanMatrix_iff [Field K] {a : τ → K}
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) {b : ∀ i, ι i → ℕ} {c : ∀ i, η i → ℕ}
    (hb : ∀ i j, 0 < b i j) (hc : ∀ i j, 0 < c i j) :
    (∃ (P : Matrix (Σ i, Σ j, Fin (b i j)) (Σ i, Σ j, Fin (c i j)) K)
        (Q : Matrix (Σ i, Σ j, Fin (c i j)) (Σ i, Σ j, Fin (b i j)) K), P * Q = 1 ∧ Q * P = 1 ∧
          Matrix.blockDiagonal' (fun i => a i • jordanMatrix K (b i)) * P =
            P * Matrix.blockDiagonal' fun i => a i • jordanMatrix K (c i)) ↔
      ∀ i, (Finset.univ : Finset (ι i)).val.map (b i) =
        (Finset.univ : Finset (η i)).val.map (c i) := by
  rw [exists_conj_blockDiagonal'_iff ha]
  · refine forall_congr' fun i => ?_
    rw [← exists_conj_iff (K := K) (hb i) (hc i)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_right_inj (ha0 i)]
  all_goals
    intro i
    rw [← smul_sub]
    exact (isNilpotent_jordanMatrix_sub_one _).smul _

variable [Field k] [Field K] [Algebra k K] [Semiring D] [Algebra k D] [Fintype κ] [DecidableEq κ]

/-- **The transfer of Jordan matrices**, the existence.  A representation of an algebra by `d × d`
matrices carries a matrix in Jordan form to a conjugate of the one which has, for each eigenvalue,
every block `d` times. -/
theorem exists_conj_smul_jordanMatrix (φ : D →ₐ[k] Matrix κ κ K) (a : τ → k) {m n : τ → ℕ}
    (p : ∀ i, (m i).Partition) (q : ∀ i, (n i).Partition) {b : ∀ i, ι i → ℕ} {c : ∀ i, η i → ℕ}
    (hb : ∀ i, (Finset.univ : Finset (ι i)).val.map (b i) = (p i).parts)
    (hc : ∀ i, (Finset.univ : Finset (η i)).val.map (c i) = (q i).parts)
    (h : ∀ i, (q i).parts = Fintype.card κ • (p i).parts) :
    ∃ (P : Matrix ((Σ i, Σ j, Fin (b i j)) × κ) (Σ i, Σ j, Fin (c i j)) K)
      (Q : Matrix (Σ i, Σ j, Fin (c i j)) ((Σ i, Σ j, Fin (b i j)) × κ) K), P * Q = 1 ∧ Q * P = 1 ∧
        Matrix.comp _ _ _ _ K ((Matrix.blockDiagonal' fun i => a i • jordanMatrix D (b i)).map φ) *
          P = P * Matrix.blockDiagonal' fun i => algebraMap k K (a i) • jordanMatrix K (c i) := by
  rw [comp_map_blockDiagonal']
  refine exists_conj_submatrix _ (exists_conj_blockDiagonal' fun i => ?_)
  obtain ⟨P, Q, hPQ, hQP, h⟩ := (exists_conj_iff (K := K) (b := fun p : ι i × κ => b i p.1)
    (fun j => (p i).parts_pos (hb i ▸ Multiset.mem_map_of_mem (b i) (Finset.mem_univ j.1)))
    (fun j => (q i).parts_pos (hc i ▸ Multiset.mem_map_of_mem (c i) (Finset.mem_univ j)))).2
    (by rw [map_val_repeat, hb, hc, h])
  exact ⟨P, Q, hPQ, hQP, by rw [Matrix.smul_mul, Matrix.mul_smul, h]⟩

/-- **The transfer of Jordan matrices.**  A representation of an algebra by `d × d` matrices carries
a matrix in Jordan form with different eigenvalues, none of them `0`, to a conjugate of another one
exactly if the latter has, for each eigenvalue, every block of the former `d` times. -/
theorem exists_conj_smul_jordanMatrix_iff (φ : D →ₐ[k] Matrix κ κ K) {a : τ → k}
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) {m n : τ → ℕ} (p : ∀ i, (m i).Partition)
    (q : ∀ i, (n i).Partition) {b : ∀ i, ι i → ℕ} {c : ∀ i, η i → ℕ}
    (hb : ∀ i, (Finset.univ : Finset (ι i)).val.map (b i) = (p i).parts)
    (hc : ∀ i, (Finset.univ : Finset (η i)).val.map (c i) = (q i).parts) :
    (∃ (P : Matrix ((Σ i, Σ j, Fin (b i j)) × κ) (Σ i, Σ j, Fin (c i j)) K)
        (Q : Matrix (Σ i, Σ j, Fin (c i j)) ((Σ i, Σ j, Fin (b i j)) × κ) K),
        P * Q = 1 ∧ Q * P = 1 ∧ Matrix.comp _ _ _ _ K
          ((Matrix.blockDiagonal' fun i => a i • jordanMatrix D (b i)).map φ) * P =
            P * Matrix.blockDiagonal' fun i => algebraMap k K (a i) • jordanMatrix K (c i)) ↔
      ∀ i, (q i).parts = Fintype.card κ • (p i).parts := by
  rw [comp_map_blockDiagonal', exists_conj_submatrix_iff]
  refine (exists_conj_blockDiagonal'_jordanMatrix_iff (a := fun i => algebraMap k K (a i))
    ((algebraMap k K).injective.comp ha) (fun i => (map_ne_zero _).2 (ha0 i))
    (fun i j => (p i).parts_pos (hb i ▸ Multiset.mem_map_of_mem (b i) (Finset.mem_univ j.1)))
    (fun i j => (q i).parts_pos (hc i ▸ Multiset.mem_map_of_mem (c i) (Finset.mem_univ j)))).trans
    (forall_congr' fun i => ?_)
  rw [map_val_repeat, hb, hc, eq_comm]

end ComplementaryLemmas.TraceFormula

/-
The extended symmetry groups of a stabilization of a symmetry type.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization
import Mathlib.Data.Matrix.Block

/-!
# The extended symmetry group

Let `(H_m, ρ_m, i_m)` be a stabilization of a symmetry type.  Following Freed–Hopkins (3.19), the
extended symmetry group `Ĥ_m` is the fibre product of `ρ_{m+3} : H_{m+3} → O(m + 3)` and of the
homomorphism `β : {±1} × O(m) → O(m + 3)`, `(ε, A) ↦ diag(A, ε·I₃)`.  It comes with the projections
`φ_m : Ĥ_m → H_{m+3}` and `ρ̂_m : Ĥ_m → {±1} × O(m)`, and with homomorphisms
`î_m : Ĥ_m → Ĥ_{m+1}` over the block embeddings `A ↦ diag(1, A)`.

## Main definitions

* `Matrix.blockDiagThree A c`: the block matrix `diag(A, c·I₃)`.
* `SymmetryType.signBlock n`: the homomorphism `β : {±1} × O(n) → O(n + 3)`.
* `SymmetryType.Stabilization.extendedGroup T k`: the group `Ĥ_{n+k}`.
* `SymmetryType.Stabilization.extendedFst T k`: the projection `φ_{n+k} : Ĥ_{n+k} → H_{n+k+3}`.
* `SymmetryType.Stabilization.extendedHom T k`: the projection
  `ρ̂_{n+k} : Ĥ_{n+k} → {±1} × O(n + k)`.
* `SymmetryType.Stabilization.extendedIncl T k`: the homomorphism `î_{n+k} : Ĥ_{n+k} → Ĥ_{n+k+1}`.
-/

open Matrix

universe u

namespace Matrix

/-- The block matrix `diag(A, c·I₃)` of size `n + 3`, for a square matrix `A` of size `n` and a
number `c`: the block of size `n` in the upper left corner is `A`, the block of size `3` in the
lower right corner is `c` times the identity matrix, and the other entries are `0`. -/
def blockDiagThree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)))

section blockDiagThree

variable {n : ℕ}

theorem blockDiagThree_castAdd_castAdd (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i j : Fin n) :
    blockDiagThree A c (Fin.castAdd 3 i) (Fin.castAdd 3 j) = A i j := by
  simp [blockDiagThree]

theorem blockDiagThree_castAdd_natAdd (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i : Fin n)
    (j : Fin 3) : blockDiagThree A c (Fin.castAdd 3 i) (Fin.natAdd n j) = 0 := by
  simp [blockDiagThree]

theorem blockDiagThree_natAdd_castAdd (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i : Fin 3)
    (j : Fin n) : blockDiagThree A c (Fin.natAdd n i) (Fin.castAdd 3 j) = 0 := by
  simp [blockDiagThree]

theorem blockDiagThree_natAdd_natAdd (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (i j : Fin 3) :
    blockDiagThree A c (Fin.natAdd n i) (Fin.natAdd n j) = if i = j then c else 0 := by
  simp [blockDiagThree, Matrix.one_apply]

theorem blockDiagThree_one : blockDiagThree (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  simp only [blockDiagThree, one_smul, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem blockDiagThree_mul (A B : Matrix (Fin n) (Fin n) ℝ) (c d : ℝ) :
    blockDiagThree (A * B) (c * d) = blockDiagThree A c * blockDiagThree B d := by
  simp only [blockDiagThree, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_mul_smul_comm, Matrix.mul_one]

theorem blockDiagThree_transpose (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    blockDiagThree Aᵀ c = (blockDiagThree A c)ᵀ := by
  simp only [blockDiagThree, reindex_apply, transpose_submatrix, fromBlocks_transpose,
    transpose_zero, transpose_smul, transpose_one]

/-- The block embedding `A ↦ diag(1, A)` commutes with `A ↦ diag(A, c·I₃)`. -/
theorem succDiag_blockDiagThree (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    succDiag (blockDiagThree A c) = blockDiagThree (succDiag A) c := by
  have hsucc : ∀ i : Fin 3,
      (Fin.natAdd n i).succ = (Fin.natAdd (n + 1) i : Fin (n + 1 + 3)) := fun i =>
    Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [succDiag_zero_zero]
      exact ((blockDiagThree_castAdd_castAdd (succDiag A) c 0 0).trans
        (succDiag_zero_zero A)).symm
    | succ j =>
      rw [succDiag_zero_succ]
      induction j using Fin.addCases with
      | left j =>
        exact ((blockDiagThree_castAdd_castAdd (succDiag A) c 0 j.succ).trans
          (succDiag_zero_succ A j)).symm
      | right j => exact (hsucc j ▸ blockDiagThree_castAdd_natAdd (succDiag A) c 0 j).symm
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [succDiag_succ_zero]
      induction i using Fin.addCases with
      | left i =>
        exact ((blockDiagThree_castAdd_castAdd (succDiag A) c i.succ 0).trans
          (succDiag_succ_zero A i)).symm
      | right i => exact (hsucc i ▸ blockDiagThree_natAdd_castAdd (succDiag A) c i 0).symm
    | succ j =>
      rw [succDiag_succ_succ]
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          rw [blockDiagThree_castAdd_castAdd]
          exact ((blockDiagThree_castAdd_castAdd (succDiag A) c i.succ j.succ).trans
            (succDiag_succ_succ A i j)).symm
        | right j =>
          rw [blockDiagThree_castAdd_natAdd]
          exact (hsucc j ▸ blockDiagThree_castAdd_natAdd (succDiag A) c i.succ j).symm
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          rw [blockDiagThree_natAdd_castAdd]
          exact (hsucc i ▸ blockDiagThree_natAdd_castAdd (succDiag A) c i j.succ).symm
        | right j =>
          rw [blockDiagThree_natAdd_natAdd, hsucc, hsucc]
          exact (blockDiagThree_natAdd_natAdd (succDiag A) c i j).symm

end blockDiagThree

end Matrix

namespace SymmetryType

/-- The homomorphism `β : {±1} × O(n) → O(n + 3)`, `(ε, A) ↦ diag(A, ε·I₃)`, where `{±1}` is the
group of units of `ℤ`. -/
def signBlock (n : ℕ) : ℤˣ × orthogonalGroup (Fin n) ℝ →* orthogonalGroup (Fin (n + 3)) ℝ where
  toFun p := ⟨blockDiagThree (p.2 : Matrix (Fin n) (Fin n) ℝ) ((p.1 : ℤ) : ℝ), by
    have h : ((p.1 : ℤ) : ℝ) * ((p.1 : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or p.1 with h | h <;> simp [h]
    rw [mem_orthogonalGroup_iff, ← blockDiagThree_transpose, ← blockDiagThree_mul,
      (mem_orthogonalGroup_iff (Fin n) ℝ).1 p.2.2, h, blockDiagThree_one]⟩
  map_one' := Subtype.ext (by
    simp only [Prod.snd_one, Prod.fst_one, OneMemClass.coe_one, Units.val_one, Int.cast_one,
      blockDiagThree_one])
  map_mul' p q := Subtype.ext (by
    simp only [Prod.snd_mul, Prod.fst_mul, Submonoid.coe_mul, Units.val_mul, Int.cast_mul,
      blockDiagThree_mul])

@[simp]
theorem coe_signBlock {n : ℕ} (p : ℤˣ × orthogonalGroup (Fin n) ℝ) :
    (signBlock n p : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) =
      blockDiagThree (p.2 : Matrix (Fin n) (Fin n) ℝ) ((p.1 : ℤ) : ℝ) :=
  rfl

/-- The homomorphism `β` is compatible with the block embeddings `A ↦ diag(1, A)`. -/
theorem succEmbedding_signBlock (n : ℕ) (ε : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) :
    orthogonalGroup.succEmbedding (n + 3) (signBlock n (ε, A)) =
      signBlock (n + 1) (ε, orthogonalGroup.succEmbedding n A) :=
  Subtype.ext (succDiag_blockDiagThree _ _)

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}

namespace Stabilization

variable (T : S.Stabilization) (k : ℕ)

/-- The **extended symmetry group** `Ĥ_{n+k}` of a stabilization `(H_m, ρ_m, i_m)` of a symmetry
type in dimension `n`: the fibre product of `ρ_{n+k+3} : H_{n+k+3} → O(n + k + 3)` and of
`β : {±1} × O(n + k) → O(n + k + 3)`, `(ε, A) ↦ diag(A, ε·I₃)`.  It is the subgroup of
`H_{n+k+3} × ({±1} × O(n + k))` of the triples `(h, (ε, A))` with `ρ_{n+k+3}(h) = diag(A, ε·I₃)`.
For `k = 0` it is the extended symmetry group `Ĥ_n` of the symmetry type.  The source takes
`(Pin⁺ₙ × K)/⟨(-1, k₀)⟩` instead if the image of `H` is `SO(n)`, which is the same group with the
same homomorphisms: `SymmetryType.Stabilization.exists_isExtendedSymmetryGroup_iff`.

Its two projections are the homomorphisms `extendedFst`, to `H_{n+k+3}`, and `extendedHom`, to
`{±1} × O(n + k)`.

See more: standard textbooks
See more: freed-hopkins-reflection-positivity-invertible-phases p.22
Convention: the group μ₂ = {±1} is the group of units of ℤ. -/
def extendedGroup : Subgroup (T.group (k + 3) × ℤˣ × orthogonalGroup (Fin (n + k)) ℝ) :=
  ((T.ρ (k + 3)).comp (MonoidHom.fst _ _)).eqLocus ((signBlock (n + k)).comp (MonoidHom.snd _ _))

/-- The projection `φ_{n+k} : Ĥ_{n+k} → H_{n+k+3}` of the extended symmetry group,
`(h, (ε, A)) ↦ h`. -/
def extendedFst : T.extendedGroup k →* T.group (k + 3) where
  toFun x := x.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The projection `ρ̂_{n+k} : Ĥ_{n+k} → {±1} × O(n + k)` of the extended symmetry group,
`(h, (ε, A)) ↦ (ε, A)`.  Its first component is the homomorphism `Ĥ_{n+k} → {±1}`. -/
def extendedHom : T.extendedGroup k →* ℤˣ × orthogonalGroup (Fin (n + k)) ℝ where
  toFun x := x.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The homomorphism `î_{n+k} : Ĥ_{n+k} → Ĥ_{n+k+1}` of extended symmetry groups,
`(h, (ε, A)) ↦ (i_{n+k+3}(h), (ε, diag(1, A)))`. -/
def extendedIncl : T.extendedGroup k →* T.extendedGroup (k + 1) where
  toFun x := ⟨(T.incl (k + 3) x.1.1, x.1.2.1, orthogonalGroup.succEmbedding (n + k) x.1.2.2), by
    have hx : T.ρ (k + 3) x.1.1 = signBlock (n + k) x.1.2 := x.2
    change T.ρ (k + 1 + 3) (T.incl (k + 3) x.1.1) =
      signBlock (n + (k + 1)) (x.1.2.1, orthogonalGroup.succEmbedding (n + k) x.1.2.2)
    exact (T.ρ_incl (k + 3) x.1.1).trans
      ((congrArg _ hx).trans (succEmbedding_signBlock (n + k) x.1.2.1 x.1.2.2))⟩
  map_one' := Subtype.ext (by
    simp only [Subgroup.coe_one, Prod.fst_one, Prod.snd_one, map_one]
    rfl)
  map_mul' x y := Subtype.ext (by
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul]
    rfl)

end Stabilization

end SymmetryType

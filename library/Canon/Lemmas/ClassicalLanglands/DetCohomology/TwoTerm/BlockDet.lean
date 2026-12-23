import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Determinants of matrices between ordered index types

The determinant of a matrix whose rows and columns are indexed by different types is taken along
numberings of both. The numbering of a sum of blocks puts the blocks one after another; exchanging
two adjacent blocks of sizes `b` and `c` changes the determinant by `(-1) ^ (b * c)`.

## Main statements

* `DetCohomology.sign_swapBlocks`: the sign of the exchange of two adjacent blocks.
* `DetCohomology.numberedDet_mul`: multiplicativity.
-/

open Equiv Matrix

namespace DetCohomology

/-- The numbering of a disjoint union of two blocks that puts the first block first. -/
def numbering₂ {a b N : ℕ} (h : a + b = N) : Fin a ⊕ Fin b ≃ Fin N :=
  finSumFinEquiv.trans (finCongr h)

/-- The numbering of a disjoint union of three blocks in their given order. -/
def numbering₃ {a b c N : ℕ} (h : a + b + c = N) : (Fin a ⊕ Fin b) ⊕ Fin c ≃ Fin N :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans (numbering₂ h)

/-- The exchange of the second and the third of three summands. -/
def swap₂₃ (α β γ : Type*) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β :=
  (sumAssoc α β γ).trans ((Equiv.sumCongr (Equiv.refl α) (sumComm β γ)).trans (sumAssoc α γ β).symm)

/-- The permutation of `Fin N` that exchanges the last two of three consecutive blocks. -/
def swapBlocks {a b c N : ℕ} (h : a + b + c = N) (h' : a + c + b = N) : Perm (Fin N) :=
  (numbering₃ h).symm.trans ((swap₂₃ _ _ _).trans (numbering₃ h'))

/-- Rotating `Fin n` by `c` places moves a point `i` to `i + c` modulo `n`. -/
theorem val_finRotate_pow {n : ℕ} (c : ℕ) (i : Fin n) :
    ((finRotate n ^ c) i : ℕ) = (i + c) % n := by
  obtain _ | n := n
  · exact i.elim0
  induction c with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ c ih =>
    rw [pow_succ', Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    simp [Nat.add_mod, ← Nat.add_assoc]

/-- The exchange of two adjacent blocks of sizes `b` and `c` has sign `(-1) ^ (b * c)`. -/
theorem sign_swapBlocks {a b c N : ℕ} (h : a + b + c = N) (h' : a + c + b = N) :
    Perm.sign (swapBlocks h h') = (-1) ^ (b * c) := by
  let e : Fin a ⊕ Fin (b + c) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr ((Nat.add_assoc a b c).symm.trans h))
  have key : swapBlocks h h' = e.permCongr (Perm.sumCongr 1 (finRotate (b + c) ^ c)) := by
    refine Equiv.ext fun i => ?_
    obtain ⟨x, rfl⟩ := (numbering₃ h).surjective i
    obtain (x | y) | z := x
    · have hx : e.symm (numbering₃ h (.inl (.inl x))) = .inl x := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e, numbering₃, numbering₂]
      rw [Equiv.permCongr_apply, hx]
      ext
      simp [swapBlocks, e, numbering₃, numbering₂, swap₂₃]
    · have hy : e.symm (numbering₃ h (.inl (.inr y))) = .inr ⟨y, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e, numbering₃, numbering₂]
      rw [Equiv.permCongr_apply, hy]
      ext
      simp [swapBlocks, e, numbering₃, numbering₂, swap₂₃,
        val_finRotate_pow, Nat.mod_eq_of_lt (show (y : ℕ) + c < b + c by omega)]
      omega
    · have hz : e.symm (numbering₃ h (.inr z)) = .inr ⟨b + z, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e, numbering₃, numbering₂]
        omega
      rw [Equiv.permCongr_apply, hz]
      ext
      simp [swapBlocks, e, numbering₃, numbering₂, swap₂₃,
        val_finRotate_pow, show b + (z : ℕ) + c = (z : ℕ) + (b + c) by omega,
        Nat.mod_eq_of_lt (show (z : ℕ) < b + c by omega)]
  rw [key, Perm.sign_permCongr, Perm.sign_sumCongr, map_one, one_mul, map_pow, sign_finRotate,
    ← pow_mul]
  obtain rfl | hc := Nat.eq_zero_or_pos c
  · simp
  · obtain ⟨t, ht⟩ := Nat.even_mul_pred_self c
    rw [show (b + c - 1) * c = b * c + (t + t) by rw [← ht, Nat.add_sub_assoc hc]; ring, pow_add,
      (Even.add_self t).neg_one_pow, mul_one]

variable {R S : Type*} [CommRing R] [CommRing S] {ι κ μ ι' κ' : Type*} {N : ℕ}

/-- The determinant of a matrix along numberings of its rows and of its columns. -/
def numberedDet (e : ι ≃ Fin N) (e' : κ ≃ Fin N) (M : Matrix ι κ R) : R :=
  (M.submatrix e.symm e'.symm).det

/-- The numbered determinant of a product is the product of the numbered determinants. -/
theorem numberedDet_mul [Fintype κ] (e : ι ≃ Fin N) (e' : κ ≃ Fin N) (e'' : μ ≃ Fin N)
    (M : Matrix ι κ R) (M' : Matrix κ μ R) :
    numberedDet e e'' (M * M') = numberedDet e e' M * numberedDet e' e'' M' := by
  simp only [numberedDet, ← det_mul, submatrix_mul_equiv]

/-- A square matrix numbered in the same way on both sides has its usual determinant. -/
theorem numberedDet_self [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin N) (M : Matrix ι ι R) :
    numberedDet e e M = M.det :=
  det_submatrix_equiv_self e.symm M

/-- A permutation after the numbering of the columns contributes its sign. -/
theorem numberedDet_trans_right (e : ι ≃ Fin N) (e' : κ ≃ Fin N) (π : Perm (Fin N))
    (M : Matrix ι κ R) :
    numberedDet e (e'.trans π) M = ((Perm.sign π : ℤ) : R) * numberedDet e e' M := by
  have h : M.submatrix e.symm (e'.trans π).symm =
      (M.submatrix e.symm e'.symm).submatrix id π.symm := rfl
  rw [numberedDet, h, det_permute', Perm.sign_symm]
  rfl

/-- A permutation after the numbering of the rows contributes its sign. -/
theorem numberedDet_trans_left (e : ι ≃ Fin N) (e' : κ ≃ Fin N) (π : Perm (Fin N))
    (M : Matrix ι κ R) :
    numberedDet (e.trans π) e' M = ((Perm.sign π : ℤ) : R) * numberedDet e e' M := by
  have h : M.submatrix (e.trans π).symm e'.symm =
      (M.submatrix e.symm e'.symm).submatrix π.symm id := rfl
  rw [numberedDet, h, det_permute, Perm.sign_symm]
  rfl

/-- Renaming rows and columns along the numberings leaves the determinant unchanged. -/
theorem numberedDet_submatrix (e : ι ≃ Fin N) (e' : κ ≃ Fin N) (σ : ι' ≃ ι) (τ : κ' ≃ κ)
    (M : Matrix ι κ R) :
    numberedDet (σ.trans e) (τ.trans e') (M.submatrix σ τ) = numberedDet e e' M := by
  simp [numberedDet, submatrix_submatrix, Function.comp_def]

/-- Exchanging the last two of three blocks of rows costs `(-1) ^ (b * c)`. -/
theorem numberedDet_swap₂₃_left {a b c N : ℕ} (h : a + b + c = N) (h' : a + c + b = N)
    (e' : κ ≃ Fin N) (M : Matrix ((Fin a ⊕ Fin c) ⊕ Fin b) κ R) :
    numberedDet (numbering₃ h) e' (M.submatrix (swap₂₃ _ _ _) id) =
      (-1) ^ (b * c) * numberedDet (numbering₃ h') e' M := by
  have hs := numberedDet_submatrix (numbering₃ h') e' (swap₂₃ (Fin a) (Fin b) (Fin c))
    (Equiv.refl κ) M
  have he : (swap₂₃ _ _ _).trans (numbering₃ h') = (numbering₃ h).trans (swapBlocks h h') :=
    Equiv.ext fun i => by simp [swapBlocks]
  rw [he, Equiv.refl_trans, numberedDet_trans_left, sign_swapBlocks, Equiv.coe_refl] at hs
  rw [← hs, ← mul_assoc]
  simp [← mul_pow]

/-- Exchanging the last two of three blocks of columns costs `(-1) ^ (b * c)`. -/
theorem numberedDet_swap₂₃_right {a b c N : ℕ} (h : a + b + c = N) (h' : a + c + b = N)
    (e : ι ≃ Fin N) (M : Matrix ι ((Fin a ⊕ Fin c) ⊕ Fin b) R) :
    numberedDet e (numbering₃ h) (M.submatrix id (swap₂₃ _ _ _)) =
      (-1) ^ (b * c) * numberedDet e (numbering₃ h') M := by
  have hs := numberedDet_submatrix e (numbering₃ h') (Equiv.refl ι)
    (swap₂₃ (Fin a) (Fin b) (Fin c)) M
  have he : (swap₂₃ _ _ _).trans (numbering₃ h') = (numbering₃ h).trans (swapBlocks h h') :=
    Equiv.ext fun i => by simp [swapBlocks]
  rw [he, Equiv.refl_trans, numberedDet_trans_right, sign_swapBlocks, Equiv.coe_refl] at hs
  rw [← hs, ← mul_assoc]
  simp [← mul_pow]

/-- A block upper triangular matrix, numbered block after block, has the product of the
determinants of its diagonal blocks. -/
theorem numberedDet_fromBlocks {ι₂ κ₂ : Type*} {p q : ℕ} (e : ι ≃ Fin p) (e' : κ ≃ Fin p)
    (f : ι₂ ≃ Fin q) (f' : κ₂ ≃ Fin q) (h : p + q = N) (X : Matrix ι κ R) (Y : Matrix ι κ₂ R)
    (Z : Matrix ι₂ κ₂ R) :
    numberedDet ((Equiv.sumCongr e f).trans (numbering₂ h))
        ((Equiv.sumCongr e' f').trans (numbering₂ h)) (fromBlocks X Y 0 Z) =
      numberedDet e e' X * numberedDet f f' Z := by
  have hM : (fromBlocks X Y 0 Z).submatrix ((Equiv.sumCongr e f).trans (numbering₂ h)).symm
      ((Equiv.sumCongr e' f').trans (numbering₂ h)).symm =
      (fromBlocks (X.submatrix e.symm e'.symm) (Y.submatrix e.symm f'.symm) 0
        (Z.submatrix f.symm f'.symm)).submatrix (numbering₂ h).symm (numbering₂ h).symm := by
    ext i j
    obtain ⟨x, rfl⟩ := (numbering₂ h).surjective i
    obtain ⟨y, rfl⟩ := (numbering₂ h).surjective j
    rcases x with x | x <;> rcases y with y | y <;> simp
  rw [numberedDet, hM, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
  rfl

/-- Numbering three blocks is numbering the first two and then the third. -/
theorem numbering₃_eq {a b c p N : ℕ} (hp : a + b = p) (h : a + b + c = N) :
    numbering₃ h = (Equiv.sumCongr (numbering₂ hp) (Equiv.refl _)).trans
      (numbering₂ (hp ▸ h)) := by
  subst hp
  ext x
  rcases x with (x | x) | x <;> simp [numbering₃, numbering₂]

/-- A block upper triangular matrix on three blocks, the last one square, has the product of the
determinant of the first two blocks and that of the last. -/
theorem numberedDet_numbering₃_fromBlocks {a b a' b' c p : ℕ} (hp : a + b = p)
    (hp' : a' + b' = p) (h : a + b + c = N) (h' : a' + b' + c = N)
    (X : Matrix (Fin a ⊕ Fin b) (Fin a' ⊕ Fin b') R) (Y : Matrix (Fin a ⊕ Fin b) (Fin c) R)
    (Z : Matrix (Fin c) (Fin c) R) :
    numberedDet (numbering₃ h) (numbering₃ h') (fromBlocks X Y 0 Z) =
      numberedDet (numbering₂ hp) (numbering₂ hp') X * Z.det := by
  rw [numbering₃_eq hp, numbering₃_eq hp', numberedDet_fromBlocks, numberedDet_self]

/-- Ring homomorphisms commute with numbered determinants. -/
theorem numberedDet_map (φ : R →+* S) (e : ι ≃ Fin N) (e' : κ ≃ Fin N) (M : Matrix ι κ R) :
    numberedDet e e' (M.map φ) = φ (numberedDet e e' M) := by
  simp [numberedDet, ← submatrix_map, RingHom.map_det]

end DetCohomology

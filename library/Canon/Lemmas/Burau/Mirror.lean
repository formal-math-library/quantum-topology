import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.ExponentSum

/-!
# The Alexander determinant at inverse parameters

For the two-parameter Burau matrices `Burau.rep x y` and their Alexander determinant
`Burau.alex x y`: the transpose of the inverse of `rep y⁻¹ x⁻¹ β`, with its rows and columns
in reverse order, is the matrix `rep x y` of the conjugate of `β` by the Garside element; the
adjugate of `1 - rep x y β` is `alex x y β` times a matrix of rank one that is explicit in
`x`, `y`; the determinant of `rep x y β` is `(-(x y)) ^ e` for the exponent sum `e`; and
`alex x y β` depends on `x`, `y` only through `x y`. Together these give
`alex x y β = (-(x y)) ^ (e - n) * alex x⁻¹ y⁻¹ β` on `n + 1` strands, which is the symmetry
of the Alexander polynomial of a closed braid under the substitution of `t⁻¹` for `t`.

## Main statements

* `Burau.revInvTranspose_rep`: the transpose of the inverse of a Burau matrix, in reverse
  order, is the Burau matrix of the conjugate by the Garside element.
* `Burau.det_rep`: the determinant of a Burau matrix.
* `Burau.alex_comm`: the Alexander determinant is symmetric in its two parameters.
* `Burau.alex_eq_zpow_mul_alex_inv_inv`: the Alexander determinant at inverse parameters.
-/

namespace Burau

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### Reversing the order of the coordinates -/

/-- Reversing the order of `n` points exchanges the two points moved by the generator `i`
with those moved by the generator `n - 2 - i`. -/
theorem rev_lo (i : Fin (n - 1)) : (lo i).rev = hi i.rev := by
  apply Fin.ext
  have := i.isLt
  simp only [Fin.val_rev, lo_val, hi_val]
  omega

/-- Reversing the order of `n` points exchanges the two points moved by the generator `i`
with those moved by the generator `n - 2 - i`. -/
theorem rev_hi (i : Fin (n - 1)) : (hi i).rev = lo i.rev := by
  apply Fin.ext
  have := i.isLt
  simp only [Fin.val_rev, lo_val, hi_val]
  omega

/-- Reversing the order of the rows and of the columns of a block matrix in position `i` gives
the block matrix in position `n - 2 - i` of the block with its rows and columns reversed. -/
theorem blockMat_submatrix_rev (M : Matrix (Fin 2) (Fin 2) R) (i : Fin (n - 1)) :
    (blockMat M i).submatrix Fin.rev Fin.rev = blockMat (M.submatrix Fin.rev Fin.rev) i.rev := by
  have h1 : ∀ k : Fin n, k.rev = lo i ↔ k = hi i.rev := fun k => by
    rw [← rev_lo, Fin.rev_eq_iff]
  have h2 : ∀ k : Fin n, k.rev = hi i ↔ k = lo i.rev := fun k => by
    rw [← rev_hi, Fin.rev_eq_iff]
  have h3 : (1 : Fin 2).rev = 0 := rfl
  have h4 : (0 : Fin 2).rev = 1 := rfl
  ext k l
  simp only [submatrix_apply, blockMat, of_apply, h1, h2, h3, h4, Fin.rev_inj]
  by_cases hk1 : k = lo i.rev <;> by_cases hk2 : k = hi i.rev <;>
    by_cases hl1 : l = lo i.rev <;> by_cases hl2 : l = hi i.rev <;>
    simp_all [hi_ne_lo, lo_ne_hi]

/-- The transpose of the inverse Burau block with parameters `a`, `b`, with its rows and
columns reversed, is the Burau block with parameters `b⁻¹`, `a⁻¹`. -/
theorem blockInv_transpose_submatrix_rev (a b : Rˣ) :
    (blockInv a b).transpose.submatrix Fin.rev Fin.rev =
      block ((b⁻¹ : Rˣ) : R) ((a⁻¹ : Rˣ) : R) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [blockInv, block, mul_comm]

/-- The automorphism of the group of invertible matrices that sends `U` to the transpose of
its inverse with the order of the rows and of the columns reversed. -/
def revInvTranspose : (Matrix (Fin n) (Fin n) R)ˣ →* (Matrix (Fin n) (Fin n) R)ˣ where
  toFun U :=
    ⟨((U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).transpose.submatrix
        Fin.revPerm Fin.revPerm,
      (U : Matrix (Fin n) (Fin n) R).transpose.submatrix Fin.revPerm Fin.revPerm, by
        rw [submatrix_mul_equiv, ← transpose_mul, Units.mul_inv, transpose_one,
          submatrix_one_equiv], by
        rw [submatrix_mul_equiv, ← transpose_mul, Units.inv_mul, transpose_one,
          submatrix_one_equiv]⟩
  map_one' := by
    apply Units.ext
    simp
  map_mul' U V := by
    apply Units.ext
    change ((U * V)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val.transpose.submatrix
        Fin.revPerm Fin.revPerm =
      (U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val.transpose.submatrix Fin.revPerm Fin.revPerm *
        (V⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val.transpose.submatrix Fin.revPerm Fin.revPerm
    rw [submatrix_mul_equiv, ← transpose_mul, ← Units.val_mul, _root_.mul_inv_rev]

/-- The matrix of `revInvTranspose U`. -/
theorem revInvTranspose_val (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    ((revInvTranspose U : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      ((U⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).transpose.submatrix
        Fin.rev Fin.rev :=
  rfl

/-- The automorphism `revInvTranspose` carries the Burau matrix of the generator `j` with
parameters `y⁻¹`, `x⁻¹` to that of the generator `n - 2 - j` with parameters `x`, `y`. -/
theorem revInvTranspose_gen (x y : Rˣ) (j : Fin (n - 1)) :
    revInvTranspose (gen y⁻¹ x⁻¹ j) = (gen x y j.rev : (Matrix (Fin n) (Fin n) R)ˣ) := by
  apply Units.ext
  rw [revInvTranspose_val, gen_inv_val, blockMat_transpose, blockMat_submatrix_rev,
    blockInv_transpose_submatrix_rev, inv_inv, inv_inv, gen_val]

/-- The transpose of the inverse of the Burau matrix of a braid with parameters `y⁻¹`, `x⁻¹`,
with rows and columns in reverse order, is the Burau matrix with parameters `x`, `y` of the
conjugate of the braid by the Garside element. -/
theorem revInvTranspose_rep (x y : Rˣ) (β : Braid.BraidGroup n) :
    revInvTranspose (rep y⁻¹ x⁻¹ n β) =
      (rep x y n ((Braid.garside n)⁻¹ * β * Braid.garside n) :
        (Matrix (Fin n) (Fin n) R)ˣ) := by
  have h : (revInvTranspose (R := R) (n := n)).comp (rep y⁻¹ x⁻¹ n) =
      (rep x y n).comp (MulAut.conj (Braid.garside n)⁻¹).toMonoidHom := by
    apply Braid.BraidGroup.hom_ext
    intro j
    have hg : (Braid.garside n)⁻¹ * Braid.BraidGroup.σ j * Braid.garside n =
        Braid.BraidGroup.σ j.rev := by
      rw [mul_assoc, Braid.σ_mul_garside, ← mul_assoc, inv_mul_cancel, one_mul]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [rep_σ, revInvTranspose_gen, hg, rep_σ]
  have h2 := DFunLike.congr_fun h β
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    using h2

/-! ### The Alexander determinant at inverse parameters -/

/-- The Alexander determinant with parameters `x`, `y` of a braid on `n + 1` strands is
`(x y)⁻ⁿ` times the Alexander determinant with parameters `y⁻¹`, `x⁻¹` of the inverse braid. -/
theorem alex_eq_mul_alex_inv (x y : Rˣ) (β : Braid.BraidGroup (n + 1)) :
    alex x y β =
      ((x⁻¹ : Rˣ) : R) ^ n * ((y⁻¹ : Rˣ) : R) ^ n * alex y⁻¹ x⁻¹ β⁻¹ := by
  have h1 := alex_conj x y (Braid.garside (n + 1))⁻¹ β
  rw [inv_inv] at h1
  have h2 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) -
      ((rep y⁻¹ x⁻¹ (n + 1) β⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R).transpose.submatrix Fin.rev Fin.rev =
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) -
        ((rep y⁻¹ x⁻¹ (n + 1) β⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) R)).transpose.submatrix
        Fin.revPerm Fin.revPerm := by
    ext k l
    simp only [Matrix.sub_apply, submatrix_apply, transpose_apply, one_apply, Fin.revPerm_apply,
      Fin.rev_inj]
    rcases eq_or_ne k l with h | h
    · rw [h]
    · rw [if_neg h, if_neg h.symm]
  rw [← h1, alex_eq_adjugate, ← revInvTranspose_rep, revInvTranspose_val, ← map_inv, h2,
    adjugate_submatrix_equiv_self, ← adjugate_transpose, adjugate_one_sub_rep]
  simp only [submatrix_apply, transpose_apply, Matrix.smul_apply, vecMulVec_apply, fixedVec,
    Fin.revPerm_apply, Fin.rev_zero, Fin.val_last, smul_eq_mul]
  ring

/-- The Alexander determinant of the inverse of a braid on `n + 1` strands is `(-1)ⁿ` times the
determinant of the Burau matrix of the inverse braid times the Alexander determinant of the
braid. -/
theorem alex_inv (a b : Rˣ) (β : Braid.BraidGroup (n + 1)) :
    alex a b β⁻¹ =
      (-1) ^ n * ((rep a b (n + 1) β⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R).det * alex a b β := by
  set B : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ := rep a b (n + 1) β with hB
  have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) -
      ((B⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      (-1 : R) • (((B⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
          (1 - (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R))) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Units.inv_mul, neg_one_smul, neg_sub]
  have h3 : Matrix.vecMul (fixedVec (a : R) (n + 1))
      ((B⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) = fixedVec (a : R) (n + 1) :=
    vecMul_inv_of_vecMul_eq _ _ (fixedVec_vecMul_rep a b β)
  have key : (1 - ((rep a b (n + 1) β⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R)).adjugate =
      ((-1) ^ n * ((B⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R).det * alex a b β) •
        Matrix.vecMulVec (fixedVec (b : R) (n + 1)) (fixedVec (a : R) (n + 1)) := by
    rw [map_inv, ← hB, h1, adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel,
      adjugate_mul_distrib, hB, adjugate_one_sub_rep, ← hB, Matrix.smul_mul, vecMulVec_mul,
      vecMul_adjugate_of_vecMul_eq _ _ h3, vecMulVec_smul, smul_smul, smul_smul]
    congr 1
    ring
  have h6 := congrFun (congrFun key 0) 0
  rw [Matrix.smul_apply, vecMulVec_apply, fixedVec_zero, fixedVec_zero, mul_one, smul_eq_mul,
    mul_one, ← alex_eq_adjugate] at h6
  rw [h6, map_inv]

/-! ### The determinant of the Burau matrices -/

/-- The matrix of a Burau block in position `i` differs from the identity by a matrix of rank
one. -/
theorem blockMat_block_eq_one_add (a b : R) (i : Fin (n - 1)) :
    blockMat (block a b) i =
      1 + vecMulVec (a • Pi.single (lo i) 1 - Pi.single (hi i) 1 : Fin n → R)
        (-b • Pi.single (lo i) 1 + Pi.single (hi i) 1 : Fin n → R) := by
  apply ext_mulVec
  intro v
  rw [blockMat_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec]
  have hd : (-b • Pi.single (lo i) 1 + Pi.single (hi i) 1 : Fin n → R) ⬝ᵥ v =
      -b * v (lo i) + v (hi i) := by
    rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct,
      smul_eq_mul]
  rw [hd]
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp [blockFun_lo, block, lo_ne_hi]
    ring
  · by_cases h2 : k = hi i
    · subst h2
      simp [blockFun_hi, block, hi_ne_lo]
    · simp [blockFun_of_ne _ _ _ h1 h2, h1, h2]

/-- The determinant of the matrix of a Burau block with parameters `a`, `b` is `-(a b)`. -/
theorem det_blockMat_block (a b : R) (i : Fin (n - 1)) :
    (blockMat (block a b) i).det = -(a * b) := by
  rw [blockMat_block_eq_one_add, det_one_add_vecMulVec, add_dotProduct, smul_dotProduct,
    single_one_dotProduct, single_one_dotProduct]
  simp [hi_ne_lo]
  ring

/-- The determinant of the Burau matrix of a braid with exponent sum `e` is `(-(x y)) ^ e`. -/
theorem det_rep (x y : Rˣ) (β : Braid.BraidGroup n) :
    ((rep x y n β : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det =
      (((-(x * y)) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) : Rˣ) : R) := by
  have h : (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) R →* R)).comp (rep x y n) =
      (zpowersHom Rˣ (-(x * y))).comp (Braid.BraidGroup.exponentSum n) := by
    apply Braid.BraidGroup.hom_ext
    intro i
    apply Units.ext
    simp only [MonoidHom.comp_apply, rep_σ, Units.coe_map, coe_detMonoidHom, gen_val,
      det_blockMat_block, Braid.BraidGroup.exponentSum_σ, zpowersHom_apply, toAdd_ofAdd,
      zpow_one, Units.val_neg, Units.val_mul]
  have h2 := congrArg Units.val (DFunLike.congr_fun h β)
  simpa only [MonoidHom.comp_apply, Units.coe_map, coe_detMonoidHom, zpowersHom_apply] using h2

/-! ### Exchanging the two parameters -/

/-- The diagonal matrix with entries `1, d, d², …`, as an invertible matrix. -/
def diagUnit (d : Rˣ) (n : ℕ) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := diagonal fun k => ((d ^ k.val : Rˣ) : R)
  inv := diagonal fun k => (((d ^ k.val)⁻¹ : Rˣ) : R)
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact Units.mul_inv _
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact Units.inv_mul _

/-- Conjugation by the diagonal matrix with entries `1, d, d², …` carries the Burau matrix of a
generator with parameters `a`, `b` to the one with parameters `a d⁻¹`, `b d`. -/
theorem diagUnit_mul_gen (a b d : Rˣ) (i : Fin (n - 1)) :
    diagUnit d n * gen a b i * (diagUnit d n)⁻¹ = gen (a * d⁻¹) (b * d) i := by
  apply Units.ext
  apply ext_mulVec
  intro v
  have h1 : ∀ (u : Fin n → R) (k : Fin n),
      ((diagUnit d n : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).mulVec u k =
        ((d ^ k.val : Rˣ) : R) * u k := fun u k => by
    change (diagonal fun k : Fin n => ((d ^ k.val : Rˣ) : R)).mulVec u k = _
    rw [mulVec_diagonal]
  have h2 : ∀ (u : Fin n → R) (k : Fin n),
      (((diagUnit d n)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).mulVec u k =
        (((d ^ k.val)⁻¹ : Rˣ) : R) * u k := fun u k => by
    change (diagonal fun k : Fin n => (((d ^ k.val)⁻¹ : Rˣ) : R)).mulVec u k = _
    rw [mulVec_diagonal]
  have e1 : ∀ j : ℕ, ((d ^ j : Rˣ) : R) * (((d ^ j)⁻¹ : Rˣ) : R) = 1 := fun j =>
    Units.mul_inv _
  have e2 : ∀ j : ℕ, ((d ^ j : Rˣ) : R) * (((d ^ (j + 1))⁻¹ : Rˣ) : R) = ((d⁻¹ : Rˣ) : R) :=
    fun j => by
      rw [← Units.val_mul, pow_succ, _root_.mul_inv_rev, mul_left_comm, mul_inv_cancel,
        mul_one]
  have e3 : ∀ j : ℕ, ((d ^ (j + 1) : Rˣ) : R) * (((d ^ j)⁻¹ : Rˣ) : R) = (d : R) := fun j => by
    rw [← Units.val_mul, pow_succ, mul_right_comm, mul_inv_cancel, one_mul]
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, gen_val, gen_val,
    blockMat_mulVec, blockMat_mulVec]
  funext k
  rw [h1]
  by_cases hk1 : k = lo i
  · subst hk1
    simp only [blockFun_lo, h2, block_apply_zero_zero, block_apply_zero_one, lo_val, hi_val,
      Units.val_mul]
    linear_combination (1 - (a : R) * (b : R)) * v (lo i) * e1 i.val +
      (a : R) * v (hi i) * e2 i.val +
      (a : R) * (b : R) * v (lo i) * Units.inv_mul d
  · by_cases hk2 : k = hi i
    · subst hk2
      simp only [blockFun_hi, h2, block_apply_one_zero, block_apply_one_one, lo_val, hi_val,
        Units.val_mul]
      linear_combination (b : R) * v (lo i) * e3 i.val
    · rw [blockFun_of_ne _ _ _ hk1 hk2, blockFun_of_ne _ _ _ hk1 hk2, h2, ← mul_assoc, e1,
        one_mul]

/-- Conjugation by the diagonal matrix with entries `1, d, d², …` carries the Burau matrix of a
braid with parameters `a`, `b` to the one with parameters `a d⁻¹`, `b d`. -/
theorem diagUnit_mul_rep (a b d : Rˣ) (β : Braid.BraidGroup n) :
    diagUnit d n * rep a b n β * (diagUnit d n)⁻¹ = rep (a * d⁻¹) (b * d) n β := by
  have h : (MulAut.conj (diagUnit (R := R) d n)).toMonoidHom.comp (rep a b n) =
      rep (a * d⁻¹) (b * d) n := by
    apply Braid.BraidGroup.hom_ext
    intro i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, rep_σ]
    exact diagUnit_mul_gen a b d i
  have h2 := DFunLike.congr_fun h β
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h2

/-- The Alexander determinant depends on the parameters `a`, `b` only through their product:
it does not change when `a`, `b` are replaced by `a d⁻¹`, `b d`. -/
theorem alex_mul_inv_mul (a b d : Rˣ) (β : Braid.BraidGroup n) :
    alex (a * d⁻¹) (b * d) β = alex a b β := by
  have h1 : (1 : Matrix (Fin n) (Fin n) R) -
      ((rep (a * d⁻¹) (b * d) n β : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      (diagonal fun k : Fin n => ((d ^ k.val : Rˣ) : R)) *
        (1 - ((rep a b n β : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) *
        diagonal fun k : Fin n => (((d ^ k.val)⁻¹ : Rˣ) : R) := by
    rw [← diagUnit_mul_rep, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one]
    change _ = (diagUnit d n : (Matrix (Fin n) (Fin n) R)ˣ).val *
      ((diagUnit d n)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val - _
    rw [Units.mul_inv]
    rfl
  have h2 : ((diagonal fun k : Fin n => ((d ^ k.val : Rˣ) : R)) *
        (1 - ((rep a b n β : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) *
        diagonal fun k : Fin n => (((d ^ k.val)⁻¹ : Rˣ) : R)).submatrix hi hi =
      (diagonal fun k : Fin (n - 1) => ((d ^ (hi k).val : Rˣ) : R)) *
        (1 - ((rep a b n β : (Matrix (Fin n) (Fin n) R)ˣ) :
          Matrix (Fin n) (Fin n) R)).submatrix hi hi *
        diagonal fun k : Fin (n - 1) => (((d ^ (hi k).val)⁻¹ : Rˣ) : R) := by
    ext k l
    simp only [submatrix_apply, mul_diagonal, diagonal_mul]
  rw [alex, alex, h1, h2, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib, Finset.prod_eq_one fun k _ => Units.mul_inv _, one_mul]

/-- The Alexander determinant does not change when its two parameters are exchanged. -/
theorem alex_comm (a b : Rˣ) (β : Braid.BraidGroup n) : alex a b β = alex b a β := by
  have h := alex_mul_inv_mul a b (a * b⁻¹) β
  rw [← h]
  congr 1
  · rw [_root_.mul_inv_rev, inv_inv, mul_comm b, mul_inv_cancel_left]
  · rw [mul_comm a, mul_inv_cancel_left]

/-! ### The symmetry of the Alexander polynomial -/

/-- The Alexander determinant at the inverse parameters: for a braid on `n + 1` strands with
exponent sum `e`, `alex x y β = (-(x y)) ^ (e - n) * alex x⁻¹ y⁻¹ β`. -/
theorem alex_eq_zpow_mul_alex_inv_inv (x y : Rˣ) (β : Braid.BraidGroup (n + 1)) :
    alex x y β =
      (((-(x * y)) ^ (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β) - (n : ℤ)) :
        Rˣ) : R) * alex x⁻¹ y⁻¹ β := by
  have hu : (-(y⁻¹ * x⁻¹) : Rˣ) = (-(x * y))⁻¹ := by
    rw [inv_neg, _root_.mul_inv_rev]
  have hn : ((x⁻¹ : Rˣ) : R) ^ n * ((y⁻¹ : Rˣ) : R) ^ n * (-1) ^ n =
      (((-(x * y))⁻¹ ^ n : Rˣ) : R) := by
    rw [← hu]
    push_cast
    ring
  rw [alex_eq_mul_alex_inv, alex_inv, det_rep, alex_comm y⁻¹ x⁻¹, hu, map_inv, toAdd_inv,
    zpow_neg, inv_zpow, inv_inv, zpow_sub, zpow_natCast, Units.val_mul, ← inv_pow, ← hn]
  ring

end Burau

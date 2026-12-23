import Canon.Lemmas.Burau.Symmetry

/-!
# The skein relation for the Alexander polynomial of a closed braid

The Burau matrix of a generator `σᵢ` and that of its inverse differ from the identity by
multiples `u vᵀ` and `x⁻¹ y⁻¹ u vᵀ` of one matrix of rank one, whose row vector `v` has two
nonzero entries. The determinant of `1 - C (1 + c u vᵀ)` is therefore affine in `c`, and its
values at `c = 1`, `c = x⁻¹ y⁻¹` and `c = 0` give the skein relation
`D(α σᵢ γ) - x y D(α σᵢ⁻¹ γ) = (1 - x y) D(α γ)` for the Alexander determinant
`D = Burau.alex x y`. With the normalising powers of `t` it becomes the Conway skein relation
for the Alexander polynomial `Burau.alexander`, in two forms according to the parity of the
number of components.

## Main statements

* `Burau.det_add_vecMulVec_pair`: the determinant after adding multiples of one column vector
  to two columns.
* `Burau.blockMat_blockInv_eq_one_add`: the inverse Burau block as a perturbation of the
  identity of rank one.
* `Burau.alex_mul_σ_mul_sub`: the skein relation for the Alexander determinant.
* `Burau.alexander_skein_of_even`, `Burau.alexander_skein_of_odd`: the skein relation for the
  Alexander polynomial of a closed braid.
-/

namespace Burau

open Matrix LaurentPolynomial

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- Adding to one column `a` of a matrix a multiple of a column vector `p`: the determinant
changes by the multiple of the determinant with the column `a` replaced by `p`. -/
theorem det_add_vecMulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (p : ι → R) (a : ι) (c : R) :
    (A + vecMulVec p (c • Pi.single a 1)).det = A.det + c * (A.updateCol a p).det := by
  have h : A + vecMulVec p (c • Pi.single a 1) =
      A.updateCol a ((fun k => A k a) + c • p) := by
    refine Matrix.ext fun k l => ?_
    by_cases hl : l = a
    · subst hl
      simp [vecMulVec_apply]
    · simp [vecMulVec_apply, hl]
  rw [h, det_updateCol_add, det_updateCol_smul, updateCol_eq_self]

/-- Adding multiples of a column vector `p` to two columns `a ≠ b` of a matrix: the determinant
is affine in the two multiples. -/
theorem det_add_vecMulVec_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (p : ι → R) {a b : ι} (hab : a ≠ b) (c d : R) :
    (A + vecMulVec p (c • Pi.single a 1 + d • Pi.single b 1)).det =
      A.det + c * (A.updateCol a p).det + d * (A.updateCol b p).det := by
  have h1 : (A + vecMulVec p (c • Pi.single a 1)).updateCol b p =
      A.updateCol b p + vecMulVec p (c • Pi.single a 1) := by
    refine Matrix.ext fun k l => ?_
    by_cases hl : l = b
    · subst hl
      simp [vecMulVec_apply, Ne.symm hab]
    · simp [vecMulVec_apply, hl]
  have h2 : ((A.updateCol b p).updateCol a p).det = 0 := by
    apply det_zero_of_column_eq hab
    intro k
    rw [updateCol_self, updateCol_ne (Ne.symm hab), updateCol_self]
  rw [vecMulVec_add, ← add_assoc, det_add_vecMulVec_single _ p b d, h1,
    det_add_vecMulVec_single _ p a c, det_add_vecMulVec_single _ p a c, h2]
  ring

/-- The determinant of `1 - C (1 + c u vᵀ)`, for a row vector `v` with two nonzero entries, is
affine in `c`. -/
theorem det_one_sub_mul_one_add_smul (C : Matrix (Fin n) (Fin n) R) (u : Fin n → R)
    {a b : Fin n} (hab : a ≠ b) (p q c : R) :
    (1 - C * (1 + c • vecMulVec u (p • Pi.single a 1 + q • Pi.single b 1))).det =
      (1 - C).det - c * (p * ((1 - C).updateCol a (C.mulVec u)).det +
        q * ((1 - C).updateCol b (C.mulVec u)).det) := by
  have h : 1 - C * (1 + c • vecMulVec u (p • Pi.single a 1 + q • Pi.single b 1)) =
      (1 - C) + vecMulVec (C.mulVec u)
        ((-(c * p)) • Pi.single a 1 + (-(c * q)) • Pi.single b 1) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, ← vecMulVec_smul,
      sub_add_eq_sub_sub, sub_eq_add_neg (1 - C), ← vecMulVec_neg]
    congr 2
    rw [smul_add, smul_smul, smul_smul, neg_add, neg_smul, neg_smul]
  rw [h, det_add_vecMulVec_pair _ _ hab]
  ring

/-- The matrix of the inverse of a Burau block in position `i` differs from the identity by
`x⁻¹ y⁻¹` times the matrix of rank one of `Burau.blockMat_block_eq_one_add`. -/
theorem blockMat_blockInv_eq_one_add (x y : Rˣ) (i : Fin (n - 1)) :
    blockMat (blockInv x y) i =
      1 + (((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R)) •
        vecMulVec ((x : R) • Pi.single (lo i) 1 - Pi.single (hi i) 1 : Fin n → R)
          (-(y : R) • Pi.single (lo i) 1 + Pi.single (hi i) 1 : Fin n → R) := by
  have hx : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have hy : ((y⁻¹ : Rˣ) : R) * (y : R) = 1 := Units.inv_mul y
  apply ext_mulVec
  intro v
  rw [blockMat_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec]
  have hd : (-(y : R) • Pi.single (lo i) 1 + Pi.single (hi i) 1 : Fin n → R) ⬝ᵥ v =
      -(y : R) * v (lo i) + v (hi i) := by
    rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct,
      smul_eq_mul]
  rw [hd]
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp [blockFun_lo, blockInv, lo_ne_hi]
    linear_combination (v (lo i) * ((y⁻¹ : Rˣ) : R) * (y : R) -
      ((y⁻¹ : Rˣ) : R) * v (hi i)) * hx + v (lo i) * hy
  · by_cases h2 : k = hi i
    · subst h2
      simp [blockFun_hi, blockInv, hi_ne_lo]
      linear_combination (-(((x⁻¹ : Rˣ) : R) * v (lo i))) * hy
    · simp [blockFun_of_ne _ _ _ h1 h2, h1, h2]

/-- The skein relation for the Alexander determinant, with the crossing at the end of the
braid: the determinants of `γ σᵢ`, `γ σᵢ⁻¹` and `γ` satisfy
`D(γ σᵢ) - x y D(γ σᵢ⁻¹) = (1 - x y) D(γ)`. -/
theorem alex_mul_σ_sub (x y : Rˣ) (γ : Braid.BraidGroup n) (i : Fin (n - 1)) :
    alex x y (γ * Braid.BraidGroup.σ i) -
        ((x : R) * (y : R)) * alex x y (γ * (Braid.BraidGroup.σ i)⁻¹) =
      (1 - (x : R) * (y : R)) * alex x y γ := by
  rcases n with _ | n
  · exact i.elim0
  have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  have hy : (y : R) * ((y⁻¹ : Rˣ) : R) = 1 := Units.mul_inv y
  obtain ⟨K, hK⟩ : ∃ K : R, ∀ c : R,
      (1 - Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : R) else 1) *
        (rep x y (n + 1) γ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
        (1 + c • vecMulVec ((x : R) • Pi.single (lo i) 1 - Pi.single (hi i) 1 : Fin (n + 1) → R)
          (-(y : R) • Pi.single (lo i) 1 + (1 : R) • Pi.single (hi i) 1 :
            Fin (n + 1) → R))).det =
      alex x y γ - c * K :=
    ⟨_, fun c => by
      rw [alex_eq_det_one_sub_diagonal_mul, det_one_sub_mul_one_add_smul _ _ (lo_ne_hi i)]⟩
  have h1 : blockMat (block (x : R) (y : R)) i =
      1 + (1 : R) • vecMulVec ((x : R) • Pi.single (lo i) 1 - Pi.single (hi i) 1 :
          Fin (n + 1) → R)
        (-(y : R) • Pi.single (lo i) 1 + (1 : R) • Pi.single (hi i) 1 : Fin (n + 1) → R) := by
    rw [one_smul, one_smul, blockMat_block_eq_one_add]
  have h2 : blockMat (blockInv x y) i =
      1 + (((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R)) •
        vecMulVec ((x : R) • Pi.single (lo i) 1 - Pi.single (hi i) 1 : Fin (n + 1) → R)
          (-(y : R) • Pi.single (lo i) 1 + (1 : R) • Pi.single (hi i) 1 : Fin (n + 1) → R) := by
    rw [one_smul, blockMat_blockInv_eq_one_add]
  rw [alex_eq_det_one_sub_diagonal_mul x y (γ * Braid.BraidGroup.σ i),
    alex_eq_det_one_sub_diagonal_mul x y (γ * (Braid.BraidGroup.σ i)⁻¹), map_mul, map_mul,
    map_inv, Units.val_mul, Units.val_mul, rep_σ, gen_val, gen_inv_val, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h1, h2, hK, hK]
  linear_combination K * (y : R) * ((y⁻¹ : Rˣ) : R) * hx + K * hy

/-- The skein relation for the Alexander determinant: the determinants of the braids
`α σᵢ γ`, `α σᵢ⁻¹ γ` and `α γ` satisfy `D(α σᵢ γ) - x y D(α σᵢ⁻¹ γ) = (1 - x y) D(α γ)`. -/
theorem alex_mul_σ_mul_sub (x y : Rˣ) (α γ : Braid.BraidGroup n) (i : Fin (n - 1)) :
    alex x y (α * Braid.BraidGroup.σ i * γ) -
        ((x : R) * (y : R)) * alex x y (α * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      (1 - (x : R) * (y : R)) * alex x y (α * γ) := by
  have h1 : alex x y (α * Braid.BraidGroup.σ i * γ) =
      alex x y (γ * α * Braid.BraidGroup.σ i) := by
    rw [← alex_conj x y γ (α * Braid.BraidGroup.σ i * γ)]
    congr 1
    group
  have h2 : alex x y (α * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      alex x y (γ * α * (Braid.BraidGroup.σ i)⁻¹) := by
    rw [← alex_conj x y γ (α * (Braid.BraidGroup.σ i)⁻¹ * γ)]
    congr 1
    group
  have h3 : alex x y (α * γ) = alex x y (γ * α) := by
    rw [← alex_conj x y γ (α * γ)]
    congr 1
    group
  rw [h1, h2, h3, alex_mul_σ_sub]

/-- The exponent sums of the braids `α σᵢ γ` and `α σᵢ⁻¹ γ` are those of `α γ` plus and minus
one. -/
theorem toAdd_exponentSum_mul_σ_mul (α γ : Braid.BraidGroup m) (i : Fin (m - 1)) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum m (α * Braid.BraidGroup.σ i * γ)) =
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum m (α * γ)) + 1 ∧
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum m (α * (Braid.BraidGroup.σ i)⁻¹ * γ)) =
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum m (α * γ)) - 1 := by
  simp only [map_mul, map_inv, Braid.BraidGroup.exponentSum_σ, toAdd_mul, toAdd_inv,
    toAdd_ofAdd]
  constructor <;> ring

/-- The skein relation for the Alexander polynomial of a closed braid, when `m - 1 - e` is
even for the exponent sum `e` of `α γ` (the closure of `α γ` has an odd number of components):
`Δ(α σᵢ γ) - Δ(α σᵢ⁻¹ γ) = (t⁻¹ - 1) Δ(α γ)`. -/
theorem alexander_skein_of_even (α γ : Braid.BraidGroup m) (i : Fin (m - 1))
    (h : Even ((((m - 1 : ℕ) : ℤ)) -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum m (α * γ)))) :
    alexander (α * Braid.BraidGroup.σ i * γ) - alexander (α * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      (T (-1) - 1) * alexander (α * γ) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨h1, h2⟩ := toAdd_exponentSum_mul_σ_mul α γ i
  have e1 : (((m - 1 : ℕ) : ℤ) - (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (α * γ)) + 1)) / 2 = k - 1 := by omega
  have e2 : (((m - 1 : ℕ) : ℤ) - (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (α * γ)) - 1)) / 2 = k := by omega
  have e3 : (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (α * γ))) / 2 = k := by omega
  have hs := alex_mul_σ_mul_sub tUnit 1 α γ i
  rw [tUnit_val, Units.val_one, mul_one] at hs
  have hT : (T (k - 1) : LaurentPolynomial ℤ) * T 1 = T k := by
    rw [← T_add, sub_add_cancel]
  have hT' : (T (-1) : LaurentPolynomial ℤ) * T k = T (k - 1) := by
    rw [← T_add, neg_add_eq_sub]
  rw [alexander_eq, alexander_eq, alexander_eq, h1, h2, e1, e2, e3]
  linear_combination T (k - 1) * hs +
    (alex tUnit 1 (α * (Braid.BraidGroup.σ i)⁻¹ * γ) - alex tUnit 1 (α * γ)) * hT -
    alex tUnit 1 (α * γ) * hT'

/-- The skein relation for the Alexander polynomial of a closed braid, when `m - 1 - e` is
odd for the exponent sum `e` of `α γ` (the closure of `α γ` has an even number of components):
`Δ(α σᵢ γ) - Δ(α σᵢ⁻¹ γ) = (1 - t) Δ(α γ)`. -/
theorem alexander_skein_of_odd (α γ : Braid.BraidGroup m) (i : Fin (m - 1))
    (h : Odd ((((m - 1 : ℕ) : ℤ)) -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum m (α * γ)))) :
    alexander (α * Braid.BraidGroup.σ i * γ) - alexander (α * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      (1 - T 1) * alexander (α * γ) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨h1, h2⟩ := toAdd_exponentSum_mul_σ_mul α γ i
  have e1 : (((m - 1 : ℕ) : ℤ) - (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (α * γ)) + 1)) / 2 = k := by omega
  have e2 : (((m - 1 : ℕ) : ℤ) - (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (α * γ)) - 1)) / 2 = k + 1 := by omega
  have e3 : (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (α * γ))) / 2 = k := by omega
  have hs := alex_mul_σ_mul_sub tUnit 1 α γ i
  rw [tUnit_val, Units.val_one, mul_one] at hs
  have hT : (T k : LaurentPolynomial ℤ) * T 1 = T (k + 1) := by
    rw [← T_add]
  rw [alexander_eq, alexander_eq, alexander_eq, h1, h2, e1, e2, e3]
  linear_combination T k * hs +
    alex tUnit 1 (α * (Braid.BraidGroup.σ i)⁻¹ * γ) * hT

end Burau

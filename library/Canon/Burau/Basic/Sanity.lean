import Canon.Burau.Basic
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Burau.Markov
import Canon.Lemmas.Burau.Reduced
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Burau.Values
import Mathlib.Tactic

/-!
# Tests for the Burau representations

For the Burau representation: the matrices of the generators of the braid groups on two and
three strands and their values on basis vectors, the quadratic equation and the determinant
of the matrix of a generator, the two vectors fixed by all Burau matrices, the permutation
matrices at `t = 1` and the faithfulness on two strands.

For the reduced Burau representation: the matrices of the generators on two, three and four
strands, and the splitting of the Burau representation: on vectors modulo the fixed vector
with all entries `1`, in the coordinates given by the signed differences of neighbouring
entries, the Burau matrix of a braid acts as its reduced Burau matrix; the determinants of
the two matrices agree and their traces differ by `1`; the reduced representation is irreducible.
Last, the formula of the source for the Alexander polynomial: for a braid `β` on `m` strands
whose closure is a knot of the 3-sphere, the quotient of the determinant of `ρ̄(β) - 1` by
`1 + t + ⋯ + t^(m-1)` is an Alexander polynomial of the knot, an order of the Alexander module
of its complement.
-/

namespace Burau

open LaurentPolynomial Braid.BraidGroup

/-- The Burau matrix of the generator of the braid group on two strands has the rows
`(1 - t, t)` and `(1, 0)`. -/
theorem burau_two_σ :
    ((burau 2 (σ 0) : GL (Fin 2) (LaurentPolynomial ℤ)) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) = !![1 - T 1, T 1; 1, 0] := by
  rw [burau_eq_rep, rep_σ, gen_two, tUnit_val, Units.val_one, mul_one]

/-- The Burau matrix of the inverse of the generator of the braid group on two strands has the
rows `(0, 1)` and `(t⁻¹, 1 - t⁻¹)`. -/
theorem burau_two_σ_inv :
    ((burau 2 (σ 0)⁻¹ : GL (Fin 2) (LaurentPolynomial ℤ)) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) = !![0, 1; T (-1), 1 - T (-1)] := by
  rw [burau_eq_rep, map_inv, rep_σ, gen_inv_two, tUnit_inv_val, inv_one, Units.val_one, mul_one]

/-- On three strands the Burau matrix of the first generator has its block in the rows and
columns `0`, `1`. -/
theorem burau_three_σ_zero :
    ((burau 3 (σ 0) : GL (Fin 3) (LaurentPolynomial ℤ)) :
      Matrix (Fin 3) (Fin 3) (LaurentPolynomial ℤ)) =
      !![1 - T 1, T 1, 0; 1, 0, 0; 0, 0, 1] := by
  rw [burau_eq_rep, rep_σ, gen_three_zero, tUnit_val, Units.val_one, mul_one]

/-- On three strands the Burau matrix of the second generator has its block in the rows and
columns `1`, `2`. -/
theorem burau_three_σ_one :
    ((burau 3 (σ 1) : GL (Fin 3) (LaurentPolynomial ℤ)) :
      Matrix (Fin 3) (Fin 3) (LaurentPolynomial ℤ)) =
      !![1, 0, 0; 0, 1 - T 1, T 1; 0, 1, 0] := by
  rw [burau_eq_rep, rep_σ, gen_three_one, tUnit_val, Units.val_one, mul_one]

/-- The Burau matrix of the generator `σ i` sends the basis vector `e_i` to
`(1 - t) e_i + e_{i+1}` and the basis vector `e_{i+1}` to `t e_i`. -/
theorem burau_σ_mulVec_single (m : ℕ) (i : Fin (m - 1)) :
    ((burau m (σ i) : GL (Fin m) (LaurentPolynomial ℤ)) :
        Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)).mulVec
          (Pi.single (⟨i.val, by omega⟩ : Fin m) 1) =
        (1 - T 1 : LaurentPolynomial ℤ) • Pi.single (⟨i.val, by omega⟩ : Fin m) 1 +
          Pi.single (⟨i.val + 1, by omega⟩ : Fin m) 1 ∧
      ((burau m (σ i) : GL (Fin m) (LaurentPolynomial ℤ)) :
        Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)).mulVec
          (Pi.single (⟨i.val + 1, by omega⟩ : Fin m) 1) =
        (T 1 : LaurentPolynomial ℤ) • Pi.single (⟨i.val, by omega⟩ : Fin m) 1 := by
  have hlo : (⟨i.val, by omega⟩ : Fin m) = lo i := rfl
  have hhi : (⟨i.val + 1, by omega⟩ : Fin m) = hi i := rfl
  rw [burau_σ_val, generatorMatrix_eq_blockMat, blockMat_mulVec, blockMat_mulVec, hlo, hhi]
  constructor
  · funext k
    by_cases h1 : k = lo i
    · subst h1
      simp [blockFun_lo, block, lo_ne_hi]
    · by_cases h2 : k = hi i
      · subst h2
        simp [blockFun_hi, block, hi_ne_lo]
      · simp [blockFun_of_ne _ _ _ h1 h2, h1, h2]
  · funext k
    by_cases h1 : k = lo i
    · subst h1
      simp [blockFun_lo, block, lo_ne_hi]
    · by_cases h2 : k = hi i
      · subst h2
        simp [blockFun_hi, block, hi_ne_lo]
      · simp [blockFun_of_ne _ _ _ h1 h2, h1, h2]

/-- The Burau matrix `x` of a generator satisfies the quadratic equation
`x² = (1 - t) x + t`. -/
theorem burau_σ_sq (m : ℕ) (i : Fin (m - 1)) :
    ((burau m (σ i) : GL (Fin m) (LaurentPolynomial ℤ)) :
      Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) ^ 2 =
      (1 - T 1 : LaurentPolynomial ℤ) • ((burau m (σ i) : GL (Fin m) (LaurentPolynomial ℤ)) :
        Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) + (T 1 : LaurentPolynomial ℤ) • 1 := by
  rw [burau_σ_val, generatorMatrix_eq_blockMat, pow_two, ← blockMat_mul]
  apply ext_mulVec
  intro v
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    blockMat_mulVec, blockMat_mulVec]
  funext k
  by_cases h1 : k = lo i
  · subst h1
    simp only [blockFun_lo, block, Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    ring
  · by_cases h2 : k = hi i
    · subst h2
      simp only [blockFun_hi, block, Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one]
      ring
    · simp only [blockFun_of_ne _ _ _ h1 h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- Every Burau matrix fixes the column vector with all entries `1`: each of its rows sums
to `1`. -/
theorem burau_mulVec_one {m : ℕ} (β : Braid.BraidGroup m) :
    ((burau m β : GL (Fin m) (LaurentPolynomial ℤ)) :
      Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)).mulVec (fun _ => 1) = fun _ => 1 := by
  have h := rep_mulVec_fixedVec tUnit 1 β
  have e : fixedVec (((1 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) m = fun _ => 1 := by
    funext k
    simp [fixedVec]
  rw [burau_eq_rep]
  rwa [e] at h

/-- Every Burau matrix fixes the row vector `(1, t, t², …)`. -/
theorem vecMul_burau {m : ℕ} (β : Braid.BraidGroup m) :
    Matrix.vecMul (fun k : Fin m => (T (k.val : ℤ) : LaurentPolynomial ℤ))
      ((burau m β : GL (Fin m) (LaurentPolynomial ℤ)) :
        Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) = fun k : Fin m => T (k.val : ℤ) := by
  have h := fixedVec_vecMul_rep tUnit 1 β
  rw [burau_eq_rep]
  have e : fixedVec (tUnit : LaurentPolynomial ℤ) m = fun k : Fin m => T (k.val : ℤ) := by
    funext k
    simp [fixedVec, tUnit_val]
  rwa [e] at h

/-- Non-example: the Burau matrix of a generator is not the identity matrix. -/
theorem burau_two_σ_ne_one : burau 2 (σ 0) ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : GL (Fin 2) (LaurentPolynomial ℤ) =>
    (A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) 1 1) h
  simp only [burau_two_σ, Units.val_one] at h1
  simp at h1

/-- Substituting `t = 1` in the Burau matrix of a braid gives the permutation matrix of the
braid: the entry `(k, l)` becomes `1` if the permutation of the braid sends the point `l` to
the point `k`, and `0` otherwise. -/
theorem eval₂_one_burau {m : ℕ} (β : Braid.BraidGroup m) (k l : Fin m) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      ((burau m β : Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) k l) =
      if toPerm m β l = k then 1 else 0 := by
  have h1 : Units.map ((LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ) :
      LaurentPolynomial ℤ →* ℤ) tUnit = 1 := by
    apply Units.ext
    rw [Units.coe_map]
    change LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have h := rep_map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ)
    tUnit 1 β
  rw [h1, map_one] at h
  rw [burau_eq_rep, ← rep_one_one_apply, h]
  rfl

/-- The determinant of the Burau matrix of a generator is `-t`. -/
theorem det_burau_σ (m : ℕ) (i : Fin (m - 1)) :
    Matrix.det ((burau m (σ i) : GL (Fin m) (LaurentPolynomial ℤ)) :
      Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) = -T 1 := by
  rw [burau_σ_val, generatorMatrix_eq_blockMat, det_blockMat_block, mul_one]

/-- A braid on two strands whose Burau matrix has determinant `1` is trivial: the determinant
is `(-t)^e` for the exponent sum `e` of the braid. -/
theorem eq_one_of_det_burau_two (β : Braid.BraidGroup 2)
    (h : Matrix.det ((burau 2 β : GL (Fin 2) (LaurentPolynomial ℤ)) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) = 1) : β = 1 := by
  have hdet := det_rep (tUnit : (LaurentPolynomial ℤ)ˣ) 1 β
  rw [← burau_eq_rep, h] at hdet
  have h2 := congrArg evalTwo hdet
  have h3 : evalTwo ((((-(tUnit * 1)) ^ Multiplicative.toAdd (exponentSum 2 β) :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
      (-2 : ℚ) ^ Multiplicative.toAdd (exponentSum 2 β) := by
    have h4 : (Units.map (evalTwo : LaurentPolynomial ℤ →* ℚ) (-(tUnit * 1)) : ℚ) = -2 := by
      rw [Units.coe_map]
      change evalTwo (-(T 1 * 1)) = -2
      rw [mul_one, map_neg, evalTwo_T, zpow_one]
    rw [← h4, ← Units.val_zpow_eq_zpow_val, ← map_zpow, Units.coe_map]
    rfl
  rw [map_one, h3] at h2
  have h5 : (2 : ℚ) ^ Multiplicative.toAdd (exponentSum 2 β) = (2 : ℚ) ^ (0 : ℤ) := by
    have h6 := congrArg abs h2
    rw [abs_one, abs_zpow, abs_neg, abs_two] at h6
    rw [← h6, zpow_zero]
  have h7 : Multiplicative.toAdd (exponentSum 2 β) = 0 :=
    zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h5
  apply twoEquivInt.injective
  rw [twoEquivInt_apply, map_one]
  exact Multiplicative.toAdd.injective h7

/-- The Burau representation of the braid group on two strands is faithful. -/
theorem burau_two_injective : Function.Injective (burau 2) := by
  rw [injective_iff_map_eq_one]
  intro β h
  apply eq_one_of_det_burau_two
  rw [h, Units.val_one, Matrix.det_one]

/-- On two strands the reduced Burau matrix of the generator is the one-by-one matrix
`(-t)`. -/
theorem reducedBurau_two_σ :
    ((reducedBurau 2 (σ 0) : GL (Fin (2 - 1)) (LaurentPolynomial ℤ)) :
      Matrix (Fin (2 - 1)) (Fin (2 - 1)) (LaurentPolynomial ℤ)) = !![-T 1] := by
  rw [reducedBurau_σ_val]
  ext k l
  fin_cases k
  fin_cases l
  simp [reducedGeneratorMatrix]

/-- Non-example: the reduced Burau matrix of a generator is not the identity matrix. -/
theorem reducedBurau_two_σ_ne_one : reducedBurau 2 (σ 0) ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : GL (Fin (2 - 1)) (LaurentPolynomial ℤ) =>
    evalTwo ((A : Matrix (Fin (2 - 1)) (Fin (2 - 1)) (LaurentPolynomial ℤ)) 0 0)) h
  simp only [reducedBurau_two_σ, Units.val_one] at h1
  simp [evalTwo_T] at h1
  norm_num at h1

/-- On three strands the reduced Burau matrices of the two generators have the rows
`(-t, 0)`, `(-1, 1)` and `(1, -t)`, `(0, -t)`: the three-by-three block of the source, cut off
at the border of the matrix. -/
theorem reducedBurau_three_σ :
    ((reducedBurau 3 (σ 0) : GL (Fin (3 - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (3 - 1)) (Fin (3 - 1)) (LaurentPolynomial ℤ)) = !![-T 1, 0; -1, 1] ∧
      ((reducedBurau 3 (σ 1) : GL (Fin (3 - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (3 - 1)) (Fin (3 - 1)) (LaurentPolynomial ℤ)) = !![1, -T 1; 0, -T 1] := by
  rw [reducedBurau_σ_val, reducedBurau_σ_val]
  constructor
  · ext k l
    fin_cases k <;> fin_cases l <;> simp [reducedGeneratorMatrix]
  · ext k l
    fin_cases k <;> fin_cases l <;> simp [reducedGeneratorMatrix]

/-- On four strands the reduced Burau matrix of the middle generator is the three-by-three
matrix of the source, with the rows `(1, -t, 0)`, `(0, -t, 0)`, `(0, -1, 1)`. -/
theorem reducedBurau_four_σ_one :
    ((reducedBurau 4 (σ 1) : GL (Fin (4 - 1)) (LaurentPolynomial ℤ)) :
      Matrix (Fin (4 - 1)) (Fin (4 - 1)) (LaurentPolynomial ℤ)) =
      !![1, -T 1, 0; 0, -T 1, 0; 0, -1, 1] := by
  rw [reducedBurau_σ_val]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [reducedGeneratorMatrix]

/-- On four strands the reduced Burau matrices of the first and of the last generator: the
block of the source without its first row and column, and without its last row and column. -/
theorem reducedBurau_four_σ_zero_two :
    ((reducedBurau 4 (σ 0) : GL (Fin (4 - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (4 - 1)) (Fin (4 - 1)) (LaurentPolynomial ℤ)) =
        !![-T 1, 0, 0; -1, 1, 0; 0, 0, 1] ∧
      ((reducedBurau 4 (σ 2) : GL (Fin (4 - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (4 - 1)) (Fin (4 - 1)) (LaurentPolynomial ℤ)) =
        !![1, 0, 0; 0, 1, -T 1; 0, 0, -T 1] := by
  rw [reducedBurau_σ_val, reducedBurau_σ_val]
  constructor
  · ext k l
    fin_cases k <;> fin_cases l <;> simp [reducedGeneratorMatrix]
  · ext k l
    fin_cases k <;> fin_cases l <;> simp [reducedGeneratorMatrix]

/-- The splitting of the Burau representation into a representation of dimension one and the
reduced Burau representation: all Burau matrices fix the vector with all entries `1`
(`burau_mulVec_one`), and on the signed differences `(-1) ^ j (v (j + 1) - v j)` of neighbouring
entries of a vector `v`, which vanish only on the multiples of this vector, the Burau matrix of
a braid acts as its reduced Burau matrix. -/
theorem reducedBurau_mulVec_signedDiff {m : ℕ} (β : Braid.BraidGroup m)
    (v : Fin m → LaurentPolynomial ℤ) :
    ((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)).mulVec
        (fun j => (-1) ^ j.val * (v ⟨j.val + 1, by omega⟩ - v ⟨j.val, by omega⟩)) =
      fun j => (-1) ^ j.val *
        (((burau m β : GL (Fin m) (LaurentPolynomial ℤ)) :
            Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)).mulVec v ⟨j.val + 1, by omega⟩ -
          ((burau m β : GL (Fin m) (LaurentPolynomial ℤ)) :
            Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)).mulVec v ⟨j.val, by omega⟩) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext j
    exact j.elim0
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, hr⟩ := exists_diffMat_mul_rep tUnit (reducedBurau (n + 1))
    (fun i => reducedBurau_σ_val (m := n + 1) i) β
  have h1 := congrArg (fun A => Matrix.mulVec A v) hr
  simp only [← Matrix.mulVec_mulVec, diffMat_mulVec, lowerBlock_mulVec_snoc] at h1
  rw [burau_eq_rep]
  funext j
  have h2 := congrFun h1 (Fin.castSucc j)
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h2
  exact h2.symm

/-- The reduced Burau representation is the Burau representation without a trivial summand
of dimension one: the reduced Burau matrix of a braid has the determinant of its Burau
matrix. -/
theorem det_reducedBurau {m : ℕ} (β : Braid.BraidGroup m) :
    Matrix.det ((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
      Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) =
      Matrix.det ((burau m β : GL (Fin m) (LaurentPolynomial ℤ)) :
        Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, hr⟩ := exists_diffMat_mul_rep tUnit (reducedBurau (n + 1))
    (fun i => reducedBurau_σ_val (m := n + 1) i) β
  have h1 := congrArg Matrix.det hr
  rw [Matrix.det_mul, Matrix.det_mul, det_lowerBlock, mul_comm] at h1
  rw [burau_eq_rep]
  exact (isUnit_det_diffMat.mul_left_injective h1).symm

/-- The reduced Burau representation is the Burau representation without a trivial summand
of dimension one: on `m ≥ 1` strands the trace of the Burau matrix of a braid is the trace of
its reduced Burau matrix plus `1`. -/
theorem trace_burau {m : ℕ} (hm : 0 < m) (β : Braid.BraidGroup m) :
    Matrix.trace ((burau m β : GL (Fin m) (LaurentPolynomial ℤ)) :
      Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) =
      Matrix.trace ((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, hr⟩ := exists_diffMat_mul_rep tUnit (reducedBurau (n + 1))
    (fun i => reducedBurau_σ_val (m := n + 1) i) β
  have hu : IsUnit (diffMat (LaurentPolynomial ℤ) n).det := isUnit_det_diffMat
  have h1 : (rep tUnit 1 (n + 1) β).val =
      (diffMat (LaurentPolynomial ℤ) n)⁻¹ *
        (lowerBlock (n := n) (reducedBurau (n + 1) β).val r *
          diffMat (LaurentPolynomial ℤ) n) := by
    rw [← hr, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have h2 : Matrix.trace (lowerBlock (n := n) (reducedBurau (n + 1) β).val r) =
      Matrix.trace (reducedBurau (n + 1) β).val + 1 := by
    rw [Matrix.trace, Fin.sum_univ_castSucc]
    simp only [Matrix.diag_apply, lowerBlock_castSucc_castSucc, lowerBlock_last_last]
    rfl
  rw [burau_eq_rep, h1, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu, mul_one, h2]

/-- The reduced Burau representation of the braid group on two strands is faithful. -/
theorem reducedBurau_two_injective : Function.Injective (reducedBurau 2) := by
  rw [injective_iff_map_eq_one]
  intro β h
  apply eq_one_of_det_burau_two
  rw [← det_reducedBurau, h, Units.val_one, Matrix.det_one]

/-- The reduced Burau representation is irreducible over every field in which
`1 + t + … + t ^ (m - 1)` is not zero, for instance over the field of fractions. -/
theorem eq_bot_or_eq_top_of_reducedBurau {m : ℕ} {F : Type*} [Field F]
    (f : LaurentPolynomial ℤ →+* F) (hf : f (∑ j ∈ Finset.range m, T (j : ℤ)) ≠ 0)
    (W : Submodule F (Fin (m - 1) → F))
    (hW : ∀ (β : Braid.BraidGroup m), ∀ w ∈ W,
      ((reducedBurau m β : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)).map f).mulVec
        w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  set t := f (T 1) with ht
  have ht0 : t ≠ 0 := ((isUnit_T (R := ℤ) 1).map f).ne_zero
  -- the column of the generator `i`, less that of the identity
  let c (i k : Fin (m - 1)) : F :=
    if k.val + 1 = i.val then -t else if k = i then -t - 1 else if k.val = i.val + 1 then -1 else 0
  have key (i : Fin (m - 1)) (w : Fin (m - 1) → F) :
      ((reducedBurau m (σ i) : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)).map
        f).mulVec w = w + w i • c i := by
    have h : (reducedBurau m (σ i) : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) =
        reducedGeneratorMatrix m i := by
      rw [reducedBurau, lift_σ, IsUnit.unit_spec]
    funext k
    have hs : ∀ l ∈ Finset.univ.erase i, f (reducedGeneratorMatrix m i k l) * w l =
        if k = l then w l else 0 := fun l hl => by
      simp only [reducedGeneratorMatrix, Matrix.of_apply, if_neg (Finset.ne_of_mem_erase hl)]
      split_ifs <;> simp
    have hd : f (reducedGeneratorMatrix m i k i) = c i k + if k = i then 1 else 0 := by
      simp only [reducedGeneratorMatrix, Matrix.of_apply, if_true, c]
      split_ifs with h1 h2 h3 <;> simp_all
    rw [h, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hs, hd, Finset.sum_ite_eq]
    rcases eq_or_ne k i with rfl | hk
    · simp; ring
    · simp [hk]; ring
  have mem (i : Fin (m - 1)) {w : Fin (m - 1) → F} (hw : w ∈ W) (hi : w i ≠ 0) : c i ∈ W := by
    have h := W.sub_mem (key i w ▸ hW (σ i) w hw) hw
    rw [add_sub_cancel_left] at h
    exact (W.smul_mem_iff hi).1 h
  by_cases h0 : W = ⊥
  · exact .inl h0
  obtain ⟨w, hw, hne⟩ := W.ne_bot_iff.1 h0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  -- all columns lie in `W`, one after the other from `i₀` on
  have hc₀ : c i₀ ∈ W := mem i₀ hw hi₀
  have up (d : ℕ) : ∀ i : Fin (m - 1), i.val = i₀.val + d → c i ∈ W := by
    induction d with
    | zero => exact fun i hi => Fin.ext hi ▸ hc₀
    | succ d ih =>
      refine fun i hi => mem i (ih ⟨i₀.val + d, by omega⟩ rfl) ?_
      simp [c, Fin.ext_iff, hi, add_assoc]
  have down (d : ℕ) : ∀ i : Fin (m - 1), i.val + d = i₀.val → c i ∈ W := by
    induction d with
    | zero => exact fun i hi => Fin.ext hi ▸ hc₀
    | succ d ih =>
      refine fun i hi => mem i (ih ⟨i.val + 1, by omega⟩ (by simp only; omega)) ?_
      simp [c, ht0]
  have hc (i : Fin (m - 1)) : c i ∈ W := by
    rcases le_total i₀.val i.val with h | h
    · exact up _ i (Nat.add_sub_cancel' h).symm
    · exact down _ i (Nat.add_sub_cancel' h)
  -- a functional that vanishes on the columns is zero
  by_contra! hW'
  obtain ⟨φ, hφ, hφW⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hW'.2)
  let a : ℕ → F
    | 0 => 0
    | k + 1 => if h : k < m - 1 then φ (Pi.single ⟨k, h⟩ 1) else 0
  have ha (k : Fin (m - 1)) : φ (Pi.single k 1) = a (k.val + 1) := by simp [a]
  have single (j : ℕ) (v : F) (hv : ¬ j < m - 1 → v = 0) :
      ∑ k : Fin (m - 1), (if k.val = j then v else 0) = v := by
    by_cases hj : j < m - 1
    · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => if_neg fun h => hk (Fin.ext h)) (by simp),
        if_pos rfl]
    · rw [hv hj]
      simp
  have step (i : ℕ) (hi : i < m - 1) : a (i + 2) = -(1 + t) * a (i + 1) - t * a i := by
    have h : φ (c ⟨i, hi⟩) = 0 := hφW (hc _)
    have hk (k : Fin (m - 1)) : φ (Pi.single k (c ⟨i, hi⟩ k)) =
        (if k.val + 1 = i then -t * a i else 0) + (if k.val = i then (-t - 1) * a (i + 1) else 0) +
          if k.val = i + 1 then -a (i + 2) else 0 := by
      have hs : Pi.single k (c ⟨i, hi⟩ k) = c ⟨i, hi⟩ k • (Pi.single k 1 : Fin (m - 1) → F) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hs, map_smul, ha, smul_eq_mul]
      simp only [c, Fin.ext_iff]
      split_ifs with h1 h2 h3 h4 h5 h6 <;> first | omega | simp [*]
    rw [← Finset.univ_sum_single (c ⟨i, hi⟩), map_sum, Finset.sum_congr rfl fun k _ => hk k,
      Finset.sum_add_distrib, Finset.sum_add_distrib, single i _ fun h => absurd hi h,
      single (i + 1) _ fun h => by simp [a, h]] at h
    have h₀ : ∑ k : Fin (m - 1), (if k.val + 1 = i then -t * a i else 0) = -t * a i := by
      rcases i with - | j
      · simp [a]
      · simpa using single j (-t * a (j + 1)) fun h => absurd (Nat.lt_of_succ_lt hi) h
    rw [h₀] at h
    linear_combination -h
  have value (j : ℕ) (hj : j ≤ m - 1) :
      a (j + 1) = (-1) ^ j * (∑ i ∈ Finset.range (j + 1), t ^ i) * a 1 ∧
        a j = -(-1) ^ j * (∑ i ∈ Finset.range j, t ^ i) * a 1 := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨?_, by rw [h1]; ring⟩
      rw [step j hj, h1, h2, Finset.sum_range_succ _ (j + 1), Finset.sum_range_succ _ j]
      ring
  have hm : m - 1 + 1 = m := by have := i₀.2; omega
  have hsum : f (∑ j ∈ Finset.range m, T (j : ℤ)) = ∑ i ∈ Finset.range m, t ^ i := by
    simp [ht, ← map_pow, T_pow]
  have h1 : a 1 = 0 := by
    have h := (value (m - 1) le_rfl).1
    rw [hm, ← hsum, show a m = 0 by rw [← hm]; simp [a]] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (by simp)) hf)
  refine hφ (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
  simpa [h1] using (ha k).trans (value k.val k.2.le).1

section Knot

open scoped Manifold

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {m : ℕ} {β : Braid.BraidGroup m}

/-- Formula (15) of the source: the Alexander polynomial of a closed braid is read off the
reduced Burau matrix of the braid. Let the knot `K` of the 3-sphere be isotopic to the image in
the sphere of a knot `k` of `ℝ³` that is a closure of the braid `β` on `m` strands. Then the
quotient of the determinant of `ρ̄(β) - 1` by `1 + t + ⋯ + t^(m-1)`, that is a Laurent
polynomial `Δ` with `(1 + t + ⋯ + t^(m-1)) · Δ = det(ρ̄(β) - 1)`, is an Alexander polynomial of
`K`: an order of the Alexander module of the complement of `K`. -/
theorem isAlexanderPolynomial_complement_of_sum_mul_eq_det_reducedBurau
    (hK : K.IsotopicB k.toSphere) (hβ : Braid.IsClosure β k) {Δ : LaurentPolynomial ℤ}
    (hΔ : (∑ j ∈ Finset.range m, (T (j : ℤ) : LaurentPolynomial ℤ)) * Δ =
      Matrix.det (((reducedBurau m β : GL (Fin (m - 1)) (LaurentPolynomial ℤ)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1)) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
    rw [Finset.range_zero, Finset.sum_empty, zero_mul, Matrix.det_isEmpty] at hΔ
    exact absurd hΔ zero_ne_one
  have h1 : Δ = alexanderQuotient β :=
    mul_left_cancel₀ (sum_range_T_ne_zero hm)
      (hΔ.trans (sum_range_T_mul_alexanderQuotient hm β).symm)
  rw [h1]
  refine (Alexander.isAlexanderPolynomial_iff_of_isClosure hK hβ _).2
    ⟨-((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2), ?_⟩
  have h2 : (T (-((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2)) :
      LaurentPolynomial ℤ) *
      T ((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) / 2) = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  rw [alexander_eq, alexanderQuotient_eq, ← mul_assoc, h2, one_mul]
  rcases neg_one_pow_eq_or (LaurentPolynomial ℤ) (m - 1) with h | h
  · exact Or.inl (by rw [h, one_mul])
  · exact Or.inr (by rw [h, neg_one_mul])

end Knot

end Burau

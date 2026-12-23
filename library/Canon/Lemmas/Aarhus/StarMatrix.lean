/-
The matrix of a star of chains.
-/
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.LinearAlgebra.ChainSolvable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The matrix of a star of chains

A star of chains has a centre with the framing `b` and `n` chains, each joined to the centre at
its first vertex. Completing the square turns its matrix into the direct sum of the number
`E = b - ∑ (q_i / p_i)`, where `p_i / q_i` are the continued fractions, and of the chains. This
gives the determinant, the inverse and the signature, and with the Dedekind sums of the chains
the combination of trace and signature that occurs in the Århus integral.

## Main definitions and results

* `Matrix.starMatrix`: the matrix.
* `Matrix.det_starMatrix`, `Matrix.inv_starMatrix`, `Matrix.signature_starMatrix`.
* `Matrix.starMatrix_dedekind`: trace and signature through Dedekind sums.
-/

noncomputable section

namespace Matrix

open Finset

/-- The determinant of a block diagonal matrix. -/
theorem det_blockDiagonal'_prod {R o : Type*} [CommRing R] [Fintype o] [DecidableEq o]
    {p : o → Type*} [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    (M : ∀ i, Matrix (p i) (p i) R) : (blockDiagonal' M).det = ∏ i, (M i).det := by
  let := LinearOrder.lift' (Fintype.equivFin o) (Equiv.injective _)
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  exact congrArg det (ext fun x y => blockDiagonal'_apply_eq M i x y)

/-- The roots of the characteristic polynomial of a block diagonal matrix are those of the
blocks. -/
theorem roots_charpoly_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {p : o → Type*}
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)] (M : ∀ i, Matrix (p i) (p i) ℝ) :
    (blockDiagonal' M).charpoly.roots = Finset.univ.val.bind fun i => (M i).charpoly.roots := by
  have hc : charmatrix (blockDiagonal' M) = blockDiagonal' fun i => charmatrix (M i) := by
    ext ⟨i, x⟩ ⟨j, y⟩ : 1
    by_cases h : i = j
    · subst h
      rw [charmatrix_apply, blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, charmatrix_apply]
      by_cases hxy : x = y <;> simp [hxy]
    · rw [charmatrix_apply, blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ h]
      simp [diagonal_apply_ne _ (fun e : (⟨i, x⟩ : Σ i, p i) = ⟨j, y⟩ =>
        h (congrArg Sigma.fst e))]
  have hd : (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
    rw [charpoly, hc, det_blockDiagonal'_prod]
    rfl
  rw [hd, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun i _ => (charpoly_monic (M i)).ne_zero)]

/-- The numbers of positive and of negative eigenvalues of a block diagonal matrix are the sums
of those of the blocks. -/
theorem signature_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {p : o → Type*}
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)] (M : ∀ i, Matrix (p i) (p i) ℝ) :
    (blockDiagonal' M).signature = ∑ i, (M i).signature := by
  simp only [signature, posInertia, negInertia, roots_charpoly_blockDiagonal', Multiset.filter_bind,
    Multiset.card_bind, Finset.sum_sub_distrib]
  push_cast
  simp only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]

variable {n : ℕ} {l : Fin n → ℕ}

/-- The vertices of a star of chains. -/
abbrev StarIndex (l : Fin n → ℕ) : Type :=
  Unit ⊕ ((i : Fin n) × Fin (l i + 1))

/-- The first vertices of the chains, as a column. -/
def starColumn (R : Type*) [Zero R] [One R] (l : Fin n → ℕ) :
    Matrix ((i : Fin n) × Fin (l i + 1)) Unit R :=
  Matrix.of fun x _ => if x.2 = 0 then 1 else 0

/-- The matrix of a star of chains. -/
def starMatrix (b : ℤ) (a : (i : Fin n) → Fin (l i + 1) → ℤ) :
    Matrix (StarIndex l) (StarIndex l) ℤ :=
  fromBlocks (Matrix.of fun _ _ => b) (starColumn ℤ l)ᵀ (starColumn ℤ l)
    (blockDiagonal' fun i => chain (a i))

section field

variable (K : Type*) [Field K] [CharZero K] (b : ℤ) (a : (i : Fin n) → Fin (l i + 1) → ℤ)

/-- The inverse of one chain, over a field. -/
abbrev chainInverse (i : Fin n) : Matrix (Fin (l i + 1)) (Fin (l i + 1)) K :=
  ((chain (a i)).map (Int.cast : ℤ → K))⁻¹

/-- The effective framing `E` of the centre. -/
def starFraming : K :=
  (b : K) - ∑ i, chainInverse K a i 0 0

/-- The first columns of the inverses of the chains. -/
def starSolution : Matrix ((i : Fin n) × Fin (l i + 1)) Unit K :=
  Matrix.of fun x _ => chainInverse K a x.1 x.2 0

variable {K}

omit [CharZero K] in
/-- The blocks over a field. -/
theorem starMatrix_map :
    (starMatrix b a).map (Int.cast : ℤ → K) =
      fromBlocks (Matrix.of fun _ _ => (b : K)) (starColumn K l)ᵀ (starColumn K l)
        (blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K)) := by
  have hcol : (starColumn ℤ l).map (Int.cast : ℤ → K) = starColumn K l := by
    ext x u
    simp only [map_apply, starColumn, of_apply]
    split_ifs <;> simp
  rw [starMatrix, fromBlocks_map, hcol, transpose_map, hcol,
    blockDiagonal'_map _ _ Int.cast_zero]
  rfl

variable {a} (ha : ∀ i, IsChainSolvable (a i))

include ha in
/-- Every chain is invertible. -/
theorem isUnit_det_chain_cast (i : Fin n) : IsUnit ((chain (a i)).map (Int.cast : ℤ → K)).det := by
  rw [show (chain (a i)).map (Int.cast : ℤ → K) = (Int.castRingHom K).mapMatrix (chain (a i))
    from rfl, ← RingHom.map_det, (ha i).det_chain]
  exact isUnit_iff_ne_zero.2 (by simpa using (ha i).state_ne_zero)

include ha in
/-- The chains times their inverses. -/
theorem blockDiagonal'_chain_mul_inverse :
    (blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K)) *
        blockDiagonal' (chainInverse K a) = 1 := by
  rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
  exact congrArg _ (funext fun i => mul_nonsing_inv _ (isUnit_det_chain_cast ha i))

include ha in
/-- The chains take the solutions to the first vertices. -/
theorem blockDiagonal'_mul_starSolution :
    (blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K)) * starSolution K a =
      starColumn K l := by
  ext ⟨i, x⟩ u
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj => ?_)
    (fun h => absurd (Finset.mem_univ i) h)]
  · have h := congrFun (congrFun (mul_nonsing_inv _ (isUnit_det_chain_cast (K := K) ha i)) x) 0
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [starSolution, starColumn, blockDiagonal'_apply_eq] using h
  · exact Finset.sum_eq_zero fun y _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]

omit [CharZero K] in
/-- The chains are symmetric. -/
theorem transpose_blockDiagonal'_chain :
    (blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K))ᵀ =
      blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K) := by
  rw [blockDiagonal'_transpose]
  exact congrArg _ (funext fun i => ((chain_isSymm (a i)).map _).eq)

omit [CharZero K] in
/-- The sum of the first corners. -/
theorem starColumn_transpose_mul_starSolution :
    (starColumn K l)ᵀ * starSolution K a =
      Matrix.of fun _ _ => ∑ i, chainInverse K a i 0 0 := by
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_sigma, starColumn, starSolution, transpose_apply,
    of_apply, ite_mul, one_mul, zero_mul]
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_eq_single 0 (fun y _ hy => if_neg hy) (fun h => absurd (mem_univ _) h)).trans
      (if_pos rfl)

/-- The congruence of a star to a direct sum. -/
def starCongr (a : (i : Fin n) → Fin (l i + 1) → ℤ) : Matrix (StarIndex l) (StarIndex l) K :=
  fromBlocks 1 0 (starSolution K a) 1

omit [CharZero K] in
/-- The congruence has determinant one. -/
theorem det_starCongr : (starCongr (K := K) a).det = 1 := by
  rw [starCongr, det_fromBlocks_zero₁₂, det_one, det_one, one_mul]

include ha in
/-- **Completing the square.** -/
theorem starMatrix_eq_congr :
    (starMatrix b a).map (Int.cast : ℤ → K) =
      (starCongr a)ᵀ * fromBlocks (Matrix.of fun _ _ => starFraming K b a) 0 0
        (blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K)) * starCongr a := by
  set C := blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K)
  have h1 : C * starSolution K a = starColumn K l := blockDiagonal'_mul_starSolution ha
  have h2 : (starSolution K a)ᵀ * C = (starColumn K l)ᵀ := by
    rw [← h1, transpose_mul, transpose_blockDiagonal'_chain]
  rw [starMatrix_map, starCongr, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, h2, starColumn_transpose_mul_starSolution, h1]
  congr 1
  · ext u v
    simp [starFraming]

include ha in
/-- **The determinant.** -/
theorem det_starMatrix :
    ((starMatrix b a).det : K) = starFraming K b a * ∏ i, (chainState (a i) 0 0 : K) := by
  rw [show ((starMatrix b a).det : K) = ((starMatrix b a).map (Int.cast : ℤ → K)).det from
      (Int.castRingHom K).map_det _, starMatrix_eq_congr b ha, det_mul, det_mul, det_transpose,
    det_starCongr, one_mul, mul_one, det_fromBlocks_zero₁₂, det_unique, of_apply]
  congr 1
  rw [det_blockDiagonal'_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← (ha i).det_chain]
  exact ((Int.castRingHom K).map_det _).symm

include ha in
/-- **The inverse.** With `G = 1 / E` and the solutions `w` of the chains it is `G` at the
centre, `-G w` beside it and `C⁻¹ + G w wᵀ` on the chains. -/
theorem inv_starMatrix (hE : starFraming K b a ≠ 0) :
    ((starMatrix b a).map (Int.cast : ℤ → K))⁻¹ =
      fromBlocks (Matrix.of fun _ _ => (starFraming K b a)⁻¹)
        (-(starFraming K b a)⁻¹ • (starSolution K a)ᵀ) (-(starFraming K b a)⁻¹ • starSolution K a)
        (blockDiagonal' (chainInverse K a) +
          (starFraming K b a)⁻¹ • (starSolution K a * (starSolution K a)ᵀ)) := by
  refine inv_eq_right_inv ?_
  set G := (starFraming K b a)⁻¹
  set w := starSolution K a
  set r := starColumn K l
  set C := blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → K)
  set s := ∑ i, chainInverse K a i 0 0 with hs
  have hCw : C * w = r := blockDiagonal'_mul_starSolution ha
  have hCW : C * blockDiagonal' (chainInverse K a) = 1 := blockDiagonal'_chain_mul_inverse ha
  have hrw : rᵀ * w = Matrix.of fun _ _ => s := starColumn_transpose_mul_starSolution
  have hrW : rᵀ * blockDiagonal' (chainInverse K a) = wᵀ := by
    rw [← hCw, transpose_mul, transpose_blockDiagonal'_chain, Matrix.mul_assoc, hCW,
      Matrix.mul_one]
  have hGE : G * ((b : K) - s) = 1 := by
    rw [hs]
    exact inv_mul_cancel₀ hE
  rw [starMatrix_map, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [Matrix.mul_smul, hrw]
    ext u v
    simp only [add_apply, mul_apply, of_apply, smul_apply, Fintype.univ_punit, sum_singleton,
      smul_eq_mul, one_apply_eq]
    linear_combination hGE
  · rw [Matrix.mul_add, hrW, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hrw]
    ext u v
    simp only [add_apply, mul_apply, of_apply, smul_apply, Fintype.univ_punit, sum_singleton,
      smul_eq_mul, zero_apply]
    linear_combination -(wᵀ u v) * hGE
  · rw [Matrix.mul_smul, hCw]
    ext u v
    simp [mul_apply, G, r, mul_comm]
  · rw [Matrix.mul_add, hCW, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hCw]
    simp [r]

end field

section real

variable (b : ℤ) {a : (i : Fin n) → Fin (l i + 1) → ℤ} (ha : ∀ i, IsChainSolvable (a i))

include ha in
/-- **The signature.** -/
theorem signature_starMatrix :
    ((starMatrix b a).map (Int.cast : ℤ → ℝ)).signature =
      (if 0 < starFraming ℝ b a then 1 else if starFraming ℝ b a < 0 then -1 else 0) +
        ∑ i, ((chain (a i)).map (Int.cast : ℤ → ℝ)).signature := by
  have hherm : (fromBlocks (Matrix.of fun _ _ : Unit => starFraming ℝ b a) 0 0
      (blockDiagonal' fun i => (chain (a i)).map (Int.cast : ℤ → ℝ))).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      transpose_blockDiagonal'_chain, transpose_zero, transpose_zero]
    rfl
  rw [starMatrix_eq_congr b ha, hherm.signature_congr _ (by rw [det_starCongr]; exact isUnit_one),
    ← signature_blockDiagonal', signature, signature, posInertia_fromBlocks_zero,
    negInertia_fromBlocks_zero,
    show (Matrix.of fun _ _ : Unit => starFraming ℝ b a) = diagonal fun _ => starFraming ℝ b a
      from ext fun _ _ => rfl, posInertia_diagonal, negInertia_diagonal]
  rcases lt_trichotomy (starFraming ℝ b a) 0 with h | h | h <;>
    simp [h, h.not_gt] <;> ring

include ha in
/-- The first corners of the chains are the inverse continued fractions. -/
theorem starFraming_real :
    starFraming ℝ b a = b - ∑ i, (chainState (a i) 1 0 : ℝ) / chainState (a i) 0 0 := by
  simp only [starFraming, (IsChainSolvable.inv_apply (ha _)).1]

include ha in
/-- **Trace and signature through Dedekind sums.** -/
theorem starMatrix_dedekind :
    3 * (((starMatrix b a).map (Int.cast : ℤ → ℝ)).signature : ℝ) -
        ((b : ℝ) + ∑ i, ∑ k, (a i k : ℝ)) =
      3 * (if 0 < starFraming ℝ b a then 1 else if starFraming ℝ b a < 0 then -1 else 0) -
          starFraming ℝ b a +
        ∑ i, (chainInverse ℝ a i (Fin.last (l i)) (Fin.last (l i)) -
          12 * (dedekindSum (Int.sign (chainState (a i) 0 0) * chainState (a i) 1 0)
            (chainState (a i) 0 0).natAbs : ℝ)) := by
  have hded : ∀ i, 3 * (((chain (a i)).map (Int.cast : ℤ → ℝ)).signature : ℝ) -
      ∑ k, (a i k : ℝ) = chainInverse ℝ a i 0 0 +
        (chainInverse ℝ a i (Fin.last (l i)) (Fin.last (l i)) -
          12 * (dedekindSum (Int.sign (chainState (a i) 0 0) * chainState (a i) 1 0)
            (chainState (a i) 0 0).natAbs : ℝ)) := fun i => by
    have h := congrArg (fun x : ℚ => (x : ℝ)) ((ha i).dedekind)
    push_cast at h
    rw [add_div] at h
    obtain ⟨e00, ell, -, -⟩ := (ha i).inv_apply
    rw [show chainInverse ℝ a i 0 0 = _ from e00,
      show chainInverse ℝ a i (Fin.last (l i)) (Fin.last (l i)) = _ from ell]
    linear_combination -h
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun i _ => hded i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [signature_starMatrix b ha, starFraming]
  push_cast
  rw [← Finset.mul_sum] at hsum
  linear_combination hsum

end real

end Matrix

end

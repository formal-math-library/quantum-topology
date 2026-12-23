/-
The algebraic hull of a direct sum of two orthogonal representations.
-/
import Canon.Lemmas.Checks.SymmetryType.AlgebraicHull

/-!
# The algebraic hull of a pair of representations

Two orthogonal representations `φ` and `ρ` of a group have a direct sum, a homomorphism `pair φ ρ`
to block diagonal matrices.  The matrices of its algebraic hull are block diagonal as well, and
their last block is a multiplicative function, which extends `ρ` to the hull.

## Main results

* `Checks.AlgebraicHull.lastBlock_mul`: the last block is multiplicative on the hull.
* `Checks.AlgebraicHull.lastBlock_exp`: the last block of a one-parameter group of the hull.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Checks.AlgebraicHull

variable {N n : ℕ}

/-! ### Pairs of representations -/

/-- The block diagonal matrix of two matrices. -/
def blocks (N n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin N) (Fin N) R × Matrix (Fin n) (Fin n) R →+*
      Matrix (Fin (N + n)) (Fin (N + n)) R where
  toFun x := (fromBlocks x.1 0 0 x.2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  map_one' := by simp
  map_mul' x y := by simp [submatrix_mul_equiv, fromBlocks_multiply]
  map_zero' := by simp
  map_add' x y := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp

/-- The last diagonal block of a matrix. -/
def lastBlock (N : ℕ) {n : ℕ} {R : Type*} (x : Matrix (Fin (N + n)) (Fin (N + n)) R) :
    Matrix (Fin n) (Fin n) R :=
  x.submatrix (Fin.natAdd N) (Fin.natAdd N)

/-- The last block of a block diagonal matrix. -/
@[simp]
theorem lastBlock_blocks {R : Type*} [CommRing R]
    (x : Matrix (Fin N) (Fin N) R × Matrix (Fin n) (Fin n) R) :
    lastBlock N (blocks N n R x) = x.2 := by
  ext i j
  simp [lastBlock, blocks]

/-- A real multiple of a block diagonal matrix. -/
theorem smul_blocks (t : ℝ) (x : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    t • blocks N n ℂ x = blocks N n ℂ (t • x.1, t • x.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [blocks]

/-- The exponential of a block diagonal matrix. -/
theorem exp_blocks (x : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (blocks N n ℂ x) =
      blocks N n ℂ (NormedSpace.exp x.1, NormedSpace.exp x.2) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin (N + n)) (Fin (N + n)) ℂ) := .restrictScalars ℚ ℝ _
  have hc : Continuous (blocks N n ℂ) := by
    refine continuous_matrix fun i j => ?_
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [blocks] <;> fun_prop
  have h := NormedSpace.map_exp (blocks N n ℂ) hc x
  rw [← h]
  congr 1
  exact Prod.ext (Prod.fst_exp x) (Prod.snd_exp x)

variable {K : Type*} [Group K] (φ : K →* orthogonalGroup (Fin N) ℝ)
  (ρ : K →* orthogonalGroup (Fin n) ℝ)

/-- The direct sum of two orthogonal representations. -/
def pair : K →* orthogonalGroup (Fin (N + n)) ℝ where
  toFun k := ⟨blocks N n ℝ ((φ k).1, (ρ k).1), by
    have h1 : ((φ k).1, (ρ k).1) *
        ((φ k⁻¹).1, (ρ k⁻¹).1) = 1 := by
      refine Prod.ext ?_ ?_ <;> simp
    have h2 : (blocks N n ℝ ((φ k).1, (ρ k).1))ᵀ =
        blocks N n ℝ ((φ k⁻¹).1, (ρ k⁻¹).1) := by
      rw [map_inv, map_inv]
      show ((fromBlocks _ 0 0 _).submatrix _ _)ᵀ = (fromBlocks _ 0 0 _).submatrix _ _
      rw [transpose_submatrix, fromBlocks_transpose, transpose_zero, transpose_zero]
      rfl
    rw [mem_orthogonalGroup_iff, h2, ← map_mul, h1, map_one]⟩
  map_one' := Subtype.ext (by simp [← Prod.one_eq_mk])
  map_mul' k k' := Subtype.ext (by
    show blocks N n ℝ _ = blocks N n ℝ _ * blocks N n ℝ _
    rw [← map_mul, map_mul, map_mul]
    rfl)

/-- The complex matrix of an element under the direct sum is block diagonal. -/
theorem point_pair (k : K) : point (pair φ ρ) k =
    blocks N n ℂ ((φ k).1.map (algebraMap ℝ ℂ),
      (ρ k).1.map (algebraMap ℝ ℂ)) := by
  show ((fromBlocks _ 0 0 _).submatrix _ _).map _ = (fromBlocks _ 0 0 _).submatrix _ _
  rw [← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _)]

/-- The last block of the complex matrix of an element. -/
theorem lastBlock_point (k : K) : lastBlock N (point (pair φ ρ) k) =
    (ρ k).1.map (algebraMap ℝ ℂ) := by
  rw [point_pair, lastBlock_blocks]

variable {φ ρ}

/-- The direct sum of two representations that separate the elements jointly is faithful. -/
theorem pair_injective (h : ∀ k k', φ k = φ k' → ρ k = ρ k' → k = k') :
    Function.Injective (pair φ ρ) := fun k k' e => by
  have h1 : blocks N n ℝ ((φ k).1, (ρ k).1) = blocks N n ℝ ((φ k').1, (ρ k').1) :=
    congrArg Subtype.val e
  refine h k k' (Subtype.ext (Matrix.ext fun i j => ?_)) (Subtype.ext (Matrix.ext fun i j => ?_))
  · simpa [blocks] using congrFun (congrFun h1 (Fin.castAdd n i)) (Fin.castAdd n j)
  · simpa [blocks] using congrFun (congrFun h1 (Fin.natAdd N i)) (Fin.natAdd N j)

/-- The direct sum of two continuous representations is continuous. -/
theorem continuous_pair [TopologicalSpace K] (hφ : Continuous φ) (hρ : Continuous ρ) :
    Continuous (pair φ ρ) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  have h1 := continuous_subtype_val.comp hφ
  have h2 := continuous_subtype_val.comp hρ
  rcases i with i | i <;> rcases j with j | j
  · simpa [blocks] using h1.matrix_elem i j
  · simpa [blocks] using continuous_const
  · simpa [blocks] using continuous_const
  · simpa [blocks] using h2.matrix_elem i j

/-- The matrices of the hull are block diagonal. -/
theorem exists_blocks_eq {x : Matrix (Fin (N + n)) (Fin (N + n)) ℂ} (hx : x ∈ hull (pair φ ρ)) :
    blocks N n ℂ (x.submatrix (Fin.castAdd n) (Fin.castAdd n), lastBlock N x) = x := by
  have h : ∀ i j, (∀ k, point (pair φ ρ) k i j = 0) → x i j = 0 := fun i j h =>
    hx _ (isPolynomial_id i j) h
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simp [blocks]
  · rw [h _ _ fun k => by rw [point_pair]; simp [blocks]]
    simp [blocks]
  · rw [h _ _ fun k => by rw [point_pair]; simp [blocks]]
    simp [blocks]
  · simp [blocks, lastBlock]

/-- Taking the last block is multiplicative on the hull. -/
theorem lastBlock_mul {x y : Matrix (Fin (N + n)) (Fin (N + n)) ℂ} (hx : x ∈ hull (pair φ ρ))
    (hy : y ∈ hull (pair φ ρ)) : lastBlock N (x * y) = lastBlock N x * lastBlock N y := by
  conv_lhs => rw [← exists_blocks_eq hx, ← exists_blocks_eq hy, ← map_mul, lastBlock_blocks]
  rfl

/-- The last block of the exponential of a matrix whose one-parameter group lies in the hull. -/
theorem lastBlock_exp {X : Matrix (Fin (N + n)) (Fin (N + n)) ℂ}
    (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ hull (pair φ ρ)) (t : ℝ) :
    lastBlock N (NormedSpace.exp (t • X)) = NormedSpace.exp (t • lastBlock N X) := by
  have hb : blocks N n ℂ (X.submatrix (Fin.castAdd n) (Fin.castAdd n), lastBlock N X) = X := by
    have h1 : ∀ i j, (∀ t : ℝ, NormedSpace.exp (t • X) i j = 0) → X i j = 0 := fun i j h => by
      have h2 := (LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (JonesRep.hasDerivAt_exp_smul_zero X)
      exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall h))
    have h3 : ∀ i j, (∀ x ∈ hull (pair φ ρ), x i j = 0) → X i j = 0 := fun i j h =>
      h1 i j fun t => h _ (hX t)
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j
    · simp [blocks]
    · rw [h3 _ _ fun x hx => by rw [← exists_blocks_eq hx]; simp [blocks]]
      simp [blocks]
    · rw [h3 _ _ fun x hx => by rw [← exists_blocks_eq hx]; simp [blocks]]
      simp [blocks]
    · simp [blocks, lastBlock]
  conv_lhs => rw [← hb, smul_blocks, exp_blocks, lastBlock_blocks]

end Checks.AlgebraicHull

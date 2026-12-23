import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Curve
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.MatrixRepresentation
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The orthogonal group and its Lie algebra

The real orthogonal group `O(n)` with the polynomials with real or complex coefficients in the
matrix entries is a group with an algebra of regular functions.  Its Lie algebra is the algebra of
skew-symmetric matrices with real or complex entries: a point derivation corresponds to the matrix
of its values at the entries, and every real skew-symmetric matrix `A` is the derivative of the
curve `exp (t A)`.

## Main results

* `ComplementaryLemmas.RegularFunctions.orthogonal`: the regular functions on `O(n)`.
* `ComplementaryLemmas.RegularFunctions.orthogonalLieEquiv`: the Lie algebra of `O(n)`.
* `ComplementaryLemmas.RegularFunctions.orthogonalLieEquiv_adjoint`: the adjoint action is conjugation.
-/

noncomputable section

open HopfAlgebra Matrix

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable (𝕜 : Type*) [RCLike 𝕜] (n : Type*) [Fintype n] [DecidableEq n]

/-- An orthogonal matrix, seen over `𝕜`. -/
def orthogonalMatrix : orthogonalGroup n ℝ →* Matrix n n 𝕜 :=
  ((algebraMap ℝ 𝕜).mapMatrix : Matrix n n ℝ →+* Matrix n n 𝕜).toMonoidHom.comp
    (Submonoid.subtype _)

variable {n} in
/-- The entries of an orthogonal matrix over `𝕜`. -/
theorem orthogonalMatrix_apply (g : orthogonalGroup n ℝ) (i j : n) :
    orthogonalMatrix 𝕜 n g i j = algebraMap ℝ 𝕜 ((g : Matrix n n ℝ) i j) :=
  rfl

variable {n} in
/-- The inverse of an orthogonal matrix is its transpose. -/
theorem orthogonalMatrix_inv (g : orthogonalGroup n ℝ) :
    orthogonalMatrix 𝕜 n g⁻¹ = (orthogonalMatrix 𝕜 n g)ᵀ := by
  ext i j
  rw [transpose_apply, orthogonalMatrix_apply, orthogonalMatrix_apply, ← Unitary.star_eq_inv]
  rfl

/-- The orthogonal group with the polynomials over `𝕜` in the matrix entries. -/
def orthogonal : RegularFunctions 𝕜 (orthogonalGroup n ℝ) :=
  adjoin (Set.range fun (p : n × n) g ↦ orthogonalMatrix 𝕜 n g p.1 p.2)
    (by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      let e := Fintype.equivFin n
      refine ⟨Fintype.card n, fun l ↦ ⟨_, Algebra.subset_adjoin ⟨(i, e.symm l), rfl⟩⟩,
        fun l ↦ ⟨_, Algebra.subset_adjoin ⟨(e.symm l, j), rfl⟩⟩, fun x y ↦ ?_⟩
      dsimp only
      rw [map_mul, Matrix.mul_apply]
      exact (e.symm.sum_comp fun l ↦ orthogonalMatrix 𝕜 n x i l * orthogonalMatrix 𝕜 n y l j).symm)
    (by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      refine Algebra.subset_adjoin ⟨(j, i), funext fun g ↦ ?_⟩
      dsimp only
      rw [orthogonalMatrix_inv, transpose_apply])
    fun x y h ↦ Subtype.ext <| Matrix.ext fun i j ↦
      (algebraMap ℝ 𝕜).injective (h _ ⟨(i, j), rfl⟩)

/-- The matrix of the coordinate functions of `O(n)`. -/
def orthogonalEntries : Matrix n n (orthogonal 𝕜 n).Ring :=
  .of fun i j ↦ ⟨_, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩

/-- The values of the coordinate functions. -/
theorem orthogonalEntries_map (g : orthogonalGroup n ℝ) :
    (orthogonalEntries 𝕜 n).map ((orthogonal 𝕜 n).eval g) = orthogonalMatrix 𝕜 n g :=
  rfl

variable {n} in
/-- The exponential of a skew-symmetric matrix is orthogonal. -/
theorem exp_mem_orthogonalGroup {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    NormedSpace.exp A ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hA,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
/-- The derivative of the curve `exp (t A)` in the orthogonal group, `A` skew-symmetric. -/
theorem exists_differential_eq_map {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    ∃ ξ, matrixDifferential (orthogonalEntries_map 𝕜 n) ξ = A.map (algebraMap ℝ 𝕜) := by
  let φ (t : ℝ) : orthogonalGroup n ℝ :=
    ⟨NormedSpace.exp (t • A), exp_mem_orthogonalGroup (by rw [transpose_smul, hA, smul_neg])⟩
  have hφ : φ 0 = 1 := Subtype.ext (by
    change NormedSpace.exp ((0 : ℝ) • A) = 1
    rw [zero_smul, NormedSpace.exp_zero])
  have hd (i j : n) : HasDerivAt (fun t ↦ orthogonalMatrix 𝕜 n (φ t) i j)
      (algebraMap ℝ 𝕜 (A i j)) 0 := by
    have h₁ := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h₁
    let L : Matrix n n ℝ →ₗ[ℝ] 𝕜 := Algebra.linearMap ℝ 𝕜 ∘ₗ Matrix.entryLinearMap ℝ ℝ i j
    exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁
  obtain ⟨ξ, hξ⟩ := exists_toForm_eq_deriv (orthogonal 𝕜 n) hφ fun f ↦
    differentiableAt_adjoin (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact (hd i j).differentiableAt) f.2
  refine ⟨ξ, Matrix.ext fun i j ↦ ?_⟩
  rw [matrixDifferential_apply, hξ]
  exact (hd i j).deriv

/-- The derivative of the inclusion of the orthogonal group has skew-symmetric values. -/
theorem differential_mem_so (ξ : PointDerivation 𝕜 (orthogonal 𝕜 n).Ring) :
    matrixDifferential (orthogonalEntries_map 𝕜 n) ξ ∈ LieAlgebra.Orthogonal.so n 𝕜 := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  have h : orthogonalEntries 𝕜 n j i = antipode 𝕜 (orthogonalEntries 𝕜 n i j) := Ring.ext fun g ↦ by
    rw [eval_antipode]
    exact (congrFun (congrFun (orthogonalMatrix_inv 𝕜 g) i) j).symm
  rw [transpose_apply, Matrix.neg_apply, matrixDifferential_apply, matrixDifferential_apply, h,
    toForm_antipode]

/-- **The Lie algebra of the orthogonal group** is the algebra of skew-symmetric matrices: a point
derivation corresponds to the matrix of its values at the matrix entries. -/
def orthogonalLieEquiv :
    PointDerivation 𝕜 (orthogonal 𝕜 n).Ring ≃ₗ⁅𝕜⁆ LieAlgebra.Orthogonal.so n 𝕜 :=
  .ofBijective
    { toFun ξ := ⟨matrixDifferential (orthogonalEntries_map 𝕜 n) ξ, differential_mem_so 𝕜 n ξ⟩
      map_add' ξ η := Subtype.ext (map_add _ ξ η)
      map_smul' t ξ := Subtype.ext (map_smul _ t ξ)
      map_lie' {ξ η} := Subtype.ext (LieHom.map_lie _ ξ η) }
    ⟨fun ξ η h ↦ pointDerivation_ext rfl (by
        rintro _ hf ⟨⟨i, j⟩, rfl⟩
        exact congrFun (congrFun (congrArg Subtype.val h) i) j),
      fun ⟨A, hA⟩ ↦ by
        rw [LieAlgebra.Orthogonal.mem_so] at hA
        have hA' (i j : n) : A j i = -A i j := congrFun (congrFun hA i) j
        obtain ⟨ξ, hξ⟩ := exists_differential_eq_map 𝕜 n (A := A.map RCLike.re)
          (Matrix.ext fun i j ↦ (congrArg RCLike.re (hA' i j)).trans (map_neg _ _))
        obtain ⟨η, hη⟩ := exists_differential_eq_map 𝕜 n (A := A.map RCLike.im)
          (Matrix.ext fun i j ↦ (congrArg RCLike.im (hA' i j)).trans (map_neg _ _))
        refine ⟨ξ + (RCLike.I : 𝕜) • η, Subtype.ext ?_⟩
        change matrixDifferential _ (ξ + (RCLike.I : 𝕜) • η) = A
        rw [map_add, map_smul, hξ, hη]
        ext i j
        simpa [mul_comm] using RCLike.re_add_im (A i j)⟩

/-- The values of the isomorphism. -/
theorem orthogonalLieEquiv_apply (ξ : PointDerivation 𝕜 (orthogonal 𝕜 n).Ring) (i j : n) :
    (orthogonalLieEquiv 𝕜 n ξ : Matrix n n 𝕜) i j =
      PointDerivation.toForm 𝕜 (orthogonal 𝕜 n).Ring ξ (orthogonalEntries 𝕜 n i j) :=
  rfl

/-- The isomorphism carries the adjoint action to conjugation. -/
theorem orthogonalLieEquiv_adjoint (g : orthogonalGroup n ℝ)
    (ξ : PointDerivation 𝕜 (orthogonal 𝕜 n).Ring) :
    (orthogonalLieEquiv 𝕜 n (PointDerivation.adjoint ((orthogonal 𝕜 n).eval g) ξ) : Matrix n n 𝕜) =
      orthogonalMatrix 𝕜 n g * orthogonalLieEquiv 𝕜 n ξ * orthogonalMatrix 𝕜 n g⁻¹ :=
  matrixDifferential_adjoint (orthogonalEntries_map 𝕜 n) g ξ

end ComplementaryLemmas.RegularFunctions

/-
The invertible matrix of a linear automorphism of `ℝ^n`.
-/
import Canon.Bordism.Higher.LinearAction

/-!
# The invertible matrix of a linear automorphism of `ℝ^n`

Every linear automorphism of `ℝ^n` is the automorphism `v ↦ g v` of exactly one invertible
matrix `g`, and a family of automorphisms whose values and the values of whose inverses are
continuous gives a continuous family of invertible matrices.

## Main definitions

* `HigherBord.generalLinearOfEquiv ℓ`: the invertible matrix of a linear automorphism `ℓ` of
  `ℝ^n`.
-/

namespace HigherBord

variable {n : ℕ}

/-- The entries of the matrix of a linear endomorphism of `ℝ^n`: the entry in row `i` and column
`j` is the coordinate `i` of the image of the basis vector `j`. -/
theorem toLpLin_symm_apply_apply
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (Matrix.toLpLin 2 2).symm L i j = L (EuclideanSpace.single j 1) i := by
  rw [Matrix.toLpLin_eq_toLin, Matrix.toLin_symm, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.single]

/-- The invertible matrix of a linear automorphism `ℓ` of `ℝ^n`: its columns are the images of
the basis vectors. -/
noncomputable def generalLinearOfEquiv
    (ℓ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.GeneralLinearGroup (Fin n) ℝ :=
  ⟨(Matrix.toLpLin 2 2).symm ℓ.toLinearMap, (Matrix.toLpLin 2 2).symm ℓ.symm.toLinearMap,
    by rw [← Matrix.toLpLin_symm_comp (q := 2), LinearEquiv.comp_symm, Matrix.toLpLin_symm_id],
    by rw [← Matrix.toLpLin_symm_comp (q := 2), LinearEquiv.symm_comp, Matrix.toLpLin_symm_id]⟩

/-- The automorphism of the matrix of a linear automorphism `ℓ` of `ℝ^n` is `ℓ`. -/
theorem generalLinearEquiv_generalLinearOfEquiv
    (ℓ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    generalLinearEquiv (generalLinearOfEquiv ℓ) = ℓ :=
  LinearEquiv.toLinearMap_injective ((Matrix.toLpLin 2 2).apply_symm_apply ℓ.toLinearMap)

/-- An invertible matrix is determined by its automorphism of `ℝ^n`. -/
theorem generalLinearEquiv_injective :
    Function.Injective (generalLinearEquiv : Matrix.GeneralLinearGroup (Fin n) ℝ → _) := by
  intro g h hgh
  exact Units.ext ((Matrix.toLpLin 2 2).injective (congrArg LinearEquiv.toLinearMap hgh))

/-- A family of linear automorphisms of `ℝ^n` whose values, and the values of whose inverses,
at every vector depend continuously on a parameter has a continuous family of invertible
matrices. -/
theorem continuous_generalLinearOfEquiv {Y : Type*} [TopologicalSpace Y]
    {ℓ : Y → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : ∀ w, Continuous fun y => ℓ y w) (h' : ∀ w, Continuous fun y => (ℓ y).symm w) :
    Continuous fun y => generalLinearOfEquiv (ℓ y) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun i j => ?_
    change Continuous fun y => (Matrix.toLpLin 2 2).symm (ℓ y).toLinearMap i j
    simp only [toLpLin_symm_apply_apply]
    exact (EuclideanSpace.proj i).continuous.comp (h (EuclideanSpace.single j 1))
  · refine continuous_matrix fun i j => ?_
    change Continuous fun y => (Matrix.toLpLin 2 2).symm (ℓ y).symm.toLinearMap i j
    simp only [toLpLin_symm_apply_apply]
    exact (EuclideanSpace.proj i).continuous.comp (h' (EuclideanSpace.single j 1))

end HigherBord

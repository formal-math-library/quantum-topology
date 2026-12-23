/-
A function of the mapping classes of the torus with coboundary three times Meyer's signature.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TorusSignature
import Canon.Lemmas.LinearAlgebra.MeyerSignatureValues
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Manifold.TorusIntersectionForm
import Canon.Lemmas.Surface.TorusTwistMember
import Canon.Surface.MeyerCocycle
import Canon.Surface.ToHomeoMod

/-!
# The function on the mapping classes of the torus

The action of a mapping class of the flat torus on the two circles is a matrix of `SL(2, ℤ)`, as
it keeps the intersection form.  The function `TorusSignature.core` of this matrix has coboundary
three times Meyer's signature in the basis of the circles.

## Main results

* `FiniteTypeFoundations.TorusSignature.torusCore_coboundary`: the identity.
* `FiniteTypeFoundations.TorusSignature.torusCore_shear`: the value `2` at the twist.
-/

open CategoryTheory AlgebraicTopology Manifold Manifold.FlatTorus Surface.FlatTorusExample
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FiniteTypeFoundations.TorusSignature

/-- The mapping classes of the flat torus. -/
abbrev TorusMod : Type := Surface.Mod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))

/-- The action on homology of a mapping class in the basis of the circles. -/
def circleMatrix (φ : TorusMod) : Matrix (Fin 2) (Fin 2) ℤ :=
  (LinearMap.toMatrix circleBasis circleBasis (Surface.HomeoMod.homologyAction
    (FlatTorus.orientation 2) (Surface.Mod.toHomeoMod (FlatTorus.orientation 2) ∅ φ))).submatrix
      (finSumFinEquiv (m := 1) (n := 1)).symm (finSumFinEquiv (m := 1) (n := 1)).symm

/-- It has determinant one. -/
theorem det_circleMatrix (φ : TorusMod) : (circleMatrix φ).det = 1 := by
  set F := Surface.HomeoMod.homologyAction (FlatTorus.orientation 2)
    (Surface.Mod.toHomeoMod (FlatTorus.orientation 2) ∅ φ) with hF
  have hQ := isHomologyIntersectionForm_homologyForm
  have hkeep : ∀ x y, homologyForm (F x) (F y) = homologyForm x y := by
    intro x y
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact hQ.apply_map_diffeomorph hQ
      { toEquiv := (f : FlatTorus 2 ≃ₜ FlatTorus 2).toEquiv
        contMDiff_toFun := f.2.1.1.1
        contMDiff_invFun := f.2.1.1.2.1 } f.2.1.1.2.2 x y
  have h := hkeep (circleBasis (.inl 0)) (circleBasis (.inr 0))
  rw [← circleBasis.sum_repr (F (circleBasis (.inl 0))),
    ← circleBasis.sum_repr (F (circleBasis (.inr 0)))] at h
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, homologyForm_circleBasis] at h
  simp [Matrix.J] at h
  rw [Matrix.det_fin_two]
  simp only [circleMatrix, Matrix.submatrix_apply, LinearMap.toMatrix_apply, ← hF,
    show (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = (Sum.inl 0 : Fin 1 ⊕ Fin 1) from rfl,
    show (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = (Sum.inr 0 : Fin 1 ⊕ Fin 1) from rfl]
  linarith

/-- The matrix as an element of `SL(2, ℤ)`. -/
def circleHom : TorusMod →* SL(2, ℤ) where
  toFun φ := ⟨circleMatrix φ, det_circleMatrix φ⟩
  map_one' := Subtype.ext (by simp [circleMatrix, LinearMap.toMatrix_one])
  map_mul' φ ψ := Subtype.ext (by
    show _ = circleMatrix φ * circleMatrix ψ
    simp only [circleMatrix, map_mul, LinearMap.toMatrix_mul, Matrix.submatrix_mul_equiv])

/-- The real matrix of the action in the basis of the circles. -/
theorem realMatrix_circleHom (φ : TorusMod) :
    realMatrix (circleHom φ) = Surface.realHomologyMatrix (FlatTorus.orientation 2) circleBasis
      (Surface.Mod.toHomeoMod (FlatTorus.orientation 2) ∅ φ) := by
  refine Units.ext ?_
  show ((circleMatrix φ).map (Int.cast : ℤ → ℝ)).submatrix (finSumFinEquiv (m := 1) (n := 1))
    (finSumFinEquiv (m := 1) (n := 1)) = _
  ext i j
  simp [circleMatrix]
  rfl

/-- The function on the mapping classes of the torus. -/
def torusCore (φ : TorusMod) : ℚ :=
  core (circleHom φ)

/-- **Its coboundary is three times Meyer's signature.** -/
theorem torusCore_coboundary (φ ψ : TorusMod) :
    torusCore φ + torusCore ψ - torusCore (φ * ψ) =
      3 * (Surface.HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis
        (Surface.Mod.toHomeoMod (FlatTorus.orientation 2) ∅ φ,
          Surface.Mod.toHomeoMod (FlatTorus.orientation 2) ∅ ψ) : ℚ) := by
  rw [Surface.HomeoMod.homologySignature,
    dif_pos ⟨by rw [← realMatrix_circleHom]; exact realMatrix_mem _,
      by rw [← realMatrix_circleHom]; exact realMatrix_mem _⟩]
  rw [show (⟨_, _⟩ : Matrix.symplecticGroup (Fin 1) ℝ) = ⟨_, realMatrix_mem (circleHom φ)⟩ from
      Subtype.ext (congrArg Units.val (realMatrix_circleHom φ).symm),
    show (⟨_, _⟩ : Matrix.symplecticGroup (Fin 1) ℝ) = ⟨_, realMatrix_mem (circleHom ψ)⟩ from
      Subtype.ext (congrArg Units.val (realMatrix_circleHom ψ).symm),
    meyerSignature_realMatrix, torusCore, torusCore, torusCore, map_mul, core_coboundary]

/-- The matrix of the twist is the shear. -/
theorem circleHom_shear : circleHom (QuotientGroup.mk smoothShearMember) = ModularGroup.T := by
  refine Subtype.ext ?_
  show circleMatrix _ = _
  rw [circleMatrix]
  have h := toMatrix_circleBasis_matrixContinuousMap !![1, 1; 0, 1]
  refine (congrArg (fun M => Matrix.submatrix M
    (finSumFinEquiv (m := 1) (n := 1)).symm (finSumFinEquiv (m := 1) (n := 1)).symm)
    ((congrArg (LinearMap.toMatrix circleBasis circleBasis) ?_).trans h)).trans ?_
  · rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sumMatrix, ModularGroup.coe_T, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks] <;> rfl

/-- The value at the twist. -/
theorem torusCore_shear : torusCore (QuotientGroup.mk smoothShearMember) = 2 := by
  rw [torusCore, circleHom_shear, core_T]

/-- The value at the square of the twist. -/
theorem torusCore_shear_sq :
    torusCore (QuotientGroup.mk smoothShearMember * QuotientGroup.mk smoothShearMember) = 1 := by
  have h : core (ModularGroup.T * ModularGroup.T) = 1 := by
    norm_num [core,
      Matrix.SpecialLinearGroup.rademacherPhi, ModularGroup.coe_T, Matrix.mul_apply,
      Fin.sum_univ_two, Int.sign_eq_one_of_pos (two_pos : (0 : ℤ) < 2)]
  rw [torusCore, map_mul, circleHom_shear, h]

end FiniteTypeFoundations.TorusSignature

end

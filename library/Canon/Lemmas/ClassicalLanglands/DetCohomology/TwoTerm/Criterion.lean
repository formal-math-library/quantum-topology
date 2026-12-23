import Canon.ClassicalLanglands.DetCohomology.TwoTerm
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The determinant of a map of complexes from its cone matrix

`Matrix.IsTwoTermDet d d' f₀ f₁ δ` holds exactly when the cone of the map is split exact and `δ`
is its determinant, provided the Euler characteristics agree.

## Main statements

* `DetCohomology.TwoTerm.Hom.isQuis_and_det_eq_of_isTwoTermDet`.
* `DetCohomology.TwoTerm.Hom.isTwoTermDet_det`.
-/

open Matrix

namespace DetCohomology.TwoTerm.Hom

universe u

variable {R : Type u} [CommRing R] {C D : TwoTerm R} (f : Hom C D)

/-- The signed determinant of the cone matrix is the one of the block matrix. -/
theorem sign_mul_det_coneBlock (u : Matrix (Fin D.rk₀) (Fin D.rk₁) R)
    (v : Matrix (Fin C.rk₁) (Fin D.rk₁) R) (h : D.rk₀ + C.rk₁ = C.rk₀ + D.rk₁) :
    (-1) ^ (C.rk₁ * (D.rk₁ + 1)) * (coneBlock f.f₀ C.d u v h).det =
      blockDet C D (f.block u v) := by
  have key : ∀ {N : ℕ} (p : D.rk₀ + C.rk₁ = N) (q : C.rk₀ + D.rk₁ = N),
      numberedDet (numbering₂ p) (numbering₂ q) (f.block u v) =
        (coneBlock f.f₀ C.d u v h).det := by
    rintro N rfl q
    rfl
  rw [blockDet, dif_pos h, key]
  rfl

/-- The cone matrix criterion gives a quasi-isomorphism and computes its determinant. -/
theorem isQuis_and_det_eq_of_isTwoTermDet {δ : R}
    (hδ : IsTwoTermDet C.d D.d f.f₀ f.f₁ δ) : f.IsQuis ∧ f.det = δ := by
  obtain ⟨-, h, u, v, huv, hu, rfl⟩ := hδ
  have hdet : IsUnit (coneBlock f.f₀ C.d u v h).det := isUnit_of_mul_isUnit_right hu
  let A := coneBlock f.f₀ C.d u v h
  let ρ : Fin (D.rk₀ + C.rk₁) ≃ Fin D.rk₀ ⊕ Fin C.rk₁ := finSumFinEquiv.symm
  let γ : Fin (D.rk₀ + C.rk₁) ≃ Fin C.rk₀ ⊕ Fin D.rk₁ := (numbering₂ h.symm).symm
  have hA : f.block u v = A.submatrix ρ.symm γ.symm := by
    show f.block u v = ((f.block u v).submatrix ρ γ).submatrix ρ.symm γ.symm
    simp [submatrix_submatrix]
  let s : f.Splitting :=
    { u := u, v := v, inv := A⁻¹.submatrix γ.symm ρ.symm, section_eq := huv
      block_mul_inv := by
        rw [hA, submatrix_mul_equiv, mul_nonsing_inv _ hdet, submatrix_one_equiv]
      inv_mul_block := by
        rw [hA, submatrix_mul_equiv, nonsing_inv_mul _ hdet, submatrix_one_equiv] }
  exact ⟨⟨s⟩, (det_eq s).trans (sign_mul_det_coneBlock f u v h).symm⟩

/-- A quasi-isomorphism of complexes with the same Euler characteristic has the determinant of
its cone matrix. -/
theorem isTwoTermDet_det (hf : f.IsQuis) (h : D.rk₀ + C.rk₁ = C.rk₀ + D.rk₁) :
    IsTwoTermDet C.d D.d f.f₀ f.f₁ f.det := by
  have hu := isUnit_det hf
  obtain ⟨s⟩ := hf
  exact ⟨f.comm, h, s.u, s.v, s.section_eq, hu,
    (det_eq s).trans (sign_mul_det_coneBlock f s.u s.v h).symm⟩

end DetCohomology.TwoTerm.Hom

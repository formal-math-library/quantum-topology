/-
Families on which a bilinear form is unimodular are bases.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Unimodular families

* `Module.Basis.exists_eq_of_isUnit_det`: a family on which a bilinear form has unit determinant
  is a basis.
-/

noncomputable section

/-- A family indexed like a basis on which some bilinear form has a matrix with unit determinant
is a basis. -/
theorem Module.Basis.exists_eq_of_isUnit_det {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M) (B : M →ₗ[R] M →ₗ[R] R)
    (v : ι → M) (h : IsUnit (Matrix.of fun x y => B (v x) (v y)).det) :
    ∃ u : Module.Basis ι R M, ⇑u = v := by
  have hM : Matrix.of (fun x y => B (v x) (v y)) =
      (e.toMatrix v).transpose * LinearMap.toMatrix₂ e e B * e.toMatrix v := by
    ext x y
    rw [Matrix.of_apply]
    conv_lhs => rw [← e.sum_repr (v x), ← e.sum_repr (v y)]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
      LinearMap.toMatrix₂_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hM, Matrix.det_mul, IsUnit.mul_iff] at h
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.2 (by rw [Module.Basis.det_apply]; exact h.2)
  exact ⟨Module.Basis.mk hli hsp.ge, Module.Basis.coe_mk _ _⟩

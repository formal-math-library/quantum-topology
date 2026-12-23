/-
The Euler characteristic of a self-dual vector bundle on a curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Self-dual bundles on a curve

A vector bundle on a curve that is its own dual under a bilinear form has degree zero.

## Main result

* `CurveField.chi_eq_of_selfDual`.
-/

open AlgebraicSet Module
open LinearMap (BilinForm)

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V} {B : BilinForm K V}

/-- A regular matrix has a regular determinant. -/
theorem det_mem_ring {ι : Type*} [Fintype ι] [DecidableEq ι] {x : Place k K} {M : Matrix ι ι K}
    (h : ∀ i j, M i j ∈ x.ring) : M.det ∈ x.ring := by
  have h1 := x.ring.subtype.map_det (Matrix.of fun i j => ⟨M i j, h i j⟩)
  exact (show M.det = _ from h1.symm) ▸ Subtype.coe_prop _

/-- The Gram determinant of a basis of a self-dual lattice has order zero. -/
theorem ord_det_eq_zero_of_selfDual {ι : Type*} [Fintype ι] [DecidableEq ι] (hB : B.Nondegenerate)
    {x : Place k K} {b : Basis ι K V} (hd : ∀ v, v ∈ basisLattice b x ↔
      ∀ u ∈ basisLattice b x, B v u ∈ x.ring) :
    ord x (LinearMap.BilinForm.toMatrix b B).det = 0 := by
  have h1 : (LinearMap.BilinForm.toMatrix b B).det ∈ x.ring := det_mem_ring fun i j => by
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact (hd _).1 (self_mem_basisLattice b x i) _ (self_mem_basisLattice b x j)
  have h2 (i) : B.dualBasis hB b i ∈ basisLattice b x := (hd _).2 fun u hu => by
    rw [← b.sum_repr u, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul]
    exact mul_mem (hu j) (by split_ifs <;> [exact one_mem _; exact zero_mem _])
  let C : Matrix ι ι K := .of fun i l => b.repr (B.dualBasis hB b i) l
  have h3 : C * LinearMap.BilinForm.toMatrix b B = 1 := by
    ext i j
    have h4 := LinearMap.BilinForm.apply_dualBasis_left (B := B) hB b i j
    rw [← b.sum_repr (B.dualBasis hB b i), map_sum, LinearMap.sum_apply] at h4
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [LinearMap.BilinForm.toMatrix_apply, C, Matrix.of_apply, h4, eq_comm]
  have h5 : C.det ∈ x.ring := det_mem_ring fun i j => h2 i j
  have h6 : C.det * (LinearMap.BilinForm.toMatrix b B).det = 1 := by
    rw [← Matrix.det_mul, h3, Matrix.det_one]
  have h7 := right_ne_zero_of_mul_eq_one h6
  have h8 := left_ne_zero_of_mul_eq_one h6
  have h9 := ord_mul x h8 h7
  rw [h6, ord_one] at h9
  have h10 := (mem_ring_iff x h7).1 h1
  have h11 := (mem_ring_iff x h8).1 h5
  omega

variable [IsAlgClosed k] [IsCurveField k K]

/-- **A self-dual bundle has degree zero.** -/
theorem chi_eq_of_selfDual (hL : IsLatticeFamily L) (hB : B.Nondegenerate)
    (hd : ∀ x v, v ∈ L x ↔ ∀ u ∈ L x, B v u ∈ x.ring) :
    chi L = finrank K V * (1 - genus k K : ℤ) := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose bx hbx using hL.exists_basis
  have h2 := (chi_eq b bx hbx hb).2.2
  have h3 (x) : 2 * ord x (b.det (bx x)) = -ord x (LinearMap.BilinForm.toMatrix b B).det := by
    have h4 := ord_det_eq_zero_of_selfDual (x := x) (b := bx x) hB fun v => by
      rw [← hbx]
      exact hd x v
    have h5 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, ← b.det_apply] at h4
    have h6 := (b.isUnit_det (bx x)).ne_zero
    rw [ord_mul x (mul_ne_zero h6 h5) h6, ord_mul x h6 h5] at h4
    omega
  have h4 : 2 * ∑ᶠ x, ord x (b.det (bx x)) = 0 := by
    rw [mul_finsum, finsum_congr h3, finsum_neg_distrib, finsum_ord_eq_zero, neg_zero]
  rw [h2, Fintype.card_fin]
  omega

end CurveField

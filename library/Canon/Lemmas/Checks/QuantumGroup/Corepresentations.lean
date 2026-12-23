/-
Unitary corepresentations: tensor products in leg notation, and unitary equivalence.
-/
import Canon.QuantumGroup.Corepresentation
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Tensor products and intertwiners of unitary corepresentations

Bichon, De Rijdt and Vaes write the tensor product of two corepresentations `v` and `w` on `H` and
`K` as `v₁₃ w₂₃`, an element of `B(H) ⊗ B(K) ⊗ A`, and call `v` and `w` unitarily equivalent when
some unitary intertwines them.  Here the matrices of the library are read as elements of
`M_a(ℂ) ⊗ A`.

* `Checks.Corepresentations.kron_legs_mul`: `UnitaryCorep.tensor` is the product `v₁₃ w₂₃`.
* `Checks.Corepresentations.nonempty_iso_iff_exists_unitary`: isomorphic corepresentations are the
  unitarily equivalent ones.
-/

open CategoryTheory Matrix UnitaryCorep
open scoped ComplexOrder TensorProduct

universe u

namespace Checks.Corepresentations

section Legs

variable (A : Type*) [Ring A] [Algebra ℂ A] (a b : ℕ)

/-- Matrices over `A` as elements of `M_a(ℂ) ⊗ A`. -/
noncomputable def legs :
    Matrix (Fin a) (Fin a) A ≃ₐ[ℂ] Matrix (Fin a) (Fin a) ℂ ⊗[ℂ] A :=
  (matrixEquivTensor (Fin a) ℂ A).trans (Algebra.TensorProduct.comm ℂ A (Matrix (Fin a) (Fin a) ℂ))

/-- The matrix `v` is the element `∑ i j, e_ij ⊗ v_ij`. -/
theorem legs_apply (v : Matrix (Fin a) (Fin a) A) :
    legs A a v = ∑ i, ∑ j, single i j 1 ⊗ₜ v i j := by
  rw [legs, AlgEquiv.trans_apply, matrixEquivTensor_apply, map_sum, Fintype.sum_prod_type]
  rfl

/-- The first and third leg: `x ↦ x₁₃`, from `M_a(ℂ) ⊗ A` to `M_a(ℂ) ⊗ M_b(ℂ) ⊗ A`. -/
noncomputable def leg13 : Matrix (Fin a) (Fin a) ℂ ⊗[ℂ] A →ₐ[ℂ]
    Matrix (Fin a) (Fin a) ℂ ⊗[ℂ] (Matrix (Fin b) (Fin b) ℂ ⊗[ℂ] A) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight

/-- The second and third leg: `y ↦ y₂₃`, from `M_b(ℂ) ⊗ A` to `M_a(ℂ) ⊗ M_b(ℂ) ⊗ A`. -/
noncomputable def leg23 : Matrix (Fin b) (Fin b) ℂ ⊗[ℂ] A →ₐ[ℂ]
    Matrix (Fin a) (Fin a) ℂ ⊗[ℂ] (Matrix (Fin b) (Fin b) ℂ ⊗[ℂ] A) :=
  Algebra.TensorProduct.includeRight

/-- The identification of `M_a(ℂ) ⊗ M_b(ℂ)` with `M_ab(ℂ)`, by the Kronecker product, with a further
factor `A`. -/
noncomputable def kron : Matrix (Fin a) (Fin a) ℂ ⊗[ℂ] (Matrix (Fin b) (Fin b) ℂ ⊗[ℂ] A) ≃ₐ[ℂ]
    Matrix (Fin (a * b)) (Fin (a * b)) ℂ ⊗[ℂ] A :=
  (Algebra.TensorProduct.assoc ℂ ℂ ℂ (Matrix (Fin a) (Fin a) ℂ) (Matrix (Fin b) (Fin b) ℂ)
    A).symm.trans (Algebra.TensorProduct.congr ((kroneckerAlgEquiv (Fin a) (Fin b) ℂ).trans
      (reindexAlgEquiv ℂ ℂ finProdFinEquiv)) AlgEquiv.refl)

variable {A a b}

/-- On matrix units the identification is that of the row-major numbering of pairs. -/
theorem kron_single (i j : Fin a) (k l : Fin b) (x : A) :
    kron A a b (single i j 1 ⊗ₜ (single k l 1 ⊗ₜ x)) =
      single (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) 1 ⊗ₜ x := by
  refine congrArg (· ⊗ₜ[ℂ] x) ?_
  change reindex finProdFinEquiv finProdFinEquiv
    (kroneckerMap (· * ·) (single i j (1 : ℂ)) (single k l (1 : ℂ))) = _
  rw [single_kronecker_single, mul_one]
  exact submatrix_single_equiv ..

/-- The Kronecker product of matrices over `A` is the product of their legs. -/
theorem kron_leg13_mul_leg23 (v : Matrix (Fin a) (Fin a) A) (w : Matrix (Fin b) (Fin b) A) :
    kron A a b (leg13 A a b (legs A a v) * leg23 A a b (legs A b w)) =
      legs A (a * b) (finKron v w) := by
  have h : ∀ (i j : Fin a) (k l : Fin b),
      leg13 A a b (single i j 1 ⊗ₜ v i j) * leg23 A a b (single k l 1 ⊗ₜ w k l) =
        single i j 1 ⊗ₜ (single k l 1 ⊗ₜ (v i j * w k l)) := fun i j k l => by
    simp [leg13, leg23]
  have hs : ∀ (R : Type _) [Semiring R] (f : Fin a → Fin a → R) (g : Fin b → Fin b → R),
      (∑ i, ∑ j, f i j) * ∑ k, ∑ l, g k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j * g k l := fun R _ f g => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_mul_sum ..
  have hl : leg13 A a b (legs A a v) * leg23 A a b (legs A b w) =
      ∑ i, ∑ k, ∑ j, ∑ l, single i j 1 ⊗ₜ (single k l 1 ⊗ₜ (v i j * w k l)) := by
    rw [legs_apply, legs_apply]
    simp only [map_sum]
    refine (hs (Matrix (Fin a) (Fin a) ℂ ⊗[ℂ] (Matrix (Fin b) (Fin b) ℂ ⊗[ℂ] A)) _ _).trans ?_
    simp only [h]
  have hp : ∀ {M : Type _} [AddCommMonoid M] (f : Fin (a * b) → M),
      ∑ p, f p = ∑ i, ∑ k, f (finProdFinEquiv (i, k)) := fun f => by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [hl, legs_apply, hp]
  simp only [map_sum, kron_single, hp, finKron_apply]

end Legs

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- The tensor product of two corepresentations is `v₁₃ w₂₃`. -/
theorem kron_legs_mul (V W : UnitaryCorep G) :
    kron G.carrier V.dim W.dim (leg13 _ _ _ (legs _ _ V.mat) * leg23 _ _ _ (legs _ _ W.mat)) =
      legs _ _ (V.tensor W).mat :=
  kron_leg13_mul_leg23 V.mat W.mat

/-- A positive definite matrix has an inverse square root that is a polynomial in it. -/
theorem exists_polynomial_inv_sqrt {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} (hP : P.PosDef) :
    ∃ p : Polynomial ℝ, (Polynomial.aeval P p).IsHermitian ∧
      Polynomial.aeval P p * P * Polynomial.aeval P p = 1 := by
  have hH : IsSelfAdjoint P := hP.isHermitian
  have hfin := finite_real_spectrum (A := P)
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ x ∈ spectrum ℝ P, p.eval x = (Real.sqrt x)⁻¹ :=
    ⟨Lagrange.interpolate hfin.toFinset id fun x => (Real.sqrt x)⁻¹, fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (hfin.mem_toFinset.2 hx)⟩
  refine ⟨p, ?_, ?_⟩
  · rw [← cfc_polynomial p P hH]
    exact cfc_predicate _ P
  · have h : Polynomial.aeval P p * P * Polynomial.aeval P p =
        Polynomial.aeval P (p * Polynomial.X * p) := by simp
    rw [h, ← cfc_polynomial _ P hH, ← cfc_one ℝ P]
    refine cfc_congr fun x hx => ?_
    have hx0 : 0 < x := by
      obtain ⟨i, rfl⟩ := hP.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
      exact hP.eigenvalues_pos i
    have h0 := (Real.sqrt_pos.2 hx0).ne'
    simp only [Polynomial.eval_mul, Polynomial.eval_X, hp x hx, Pi.one_apply]
    field_simp
    exact (Real.sq_sqrt hx0.le).symm

/-- A polynomial in a self-intertwiner is one. -/
theorem aeval_mem_intertwiners {V : UnitaryCorep G} {P : Matrix (Fin V.dim) (Fin V.dim) ℂ}
    (hP : P ∈ intertwiners V V) (p : Polynomial ℝ) : Polynomial.aeval P p ∈ intertwiners V V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial k c =>
    have hk : ∀ k : ℕ, P ^ k ∈ intertwiners V V := fun k => by
      induction k with
      | zero => exact one_mem_intertwiners V
      | succ k ih => exact mul_mem_intertwiners ih hP
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, ← Complex.coe_smul]
    exact Submodule.smul_mem _ _ (hk k)

/-- Isomorphic corepresentations are unitarily equivalent: if some invertible matrix intertwines
them, so does a unitary one. -/
theorem nonempty_iso_iff_exists_unitary (V W : UnitaryCorep G) :
    Nonempty (V ≅ W) ↔
      ∃ T ∈ intertwiners V W, T.conjTranspose * T = 1 ∧ T * T.conjTranspose = 1 := by
  constructor
  · rintro ⟨e⟩
    set T := Hom.matrix e.hom with hT
    set S := Hom.matrix e.inv with hS
    have hST : S * T = 1 := congrArg Hom.matrix e.hom_inv_id
    have hTS : T * S = 1 := congrArg Hom.matrix e.inv_hom_id
    have hTm : T ∈ intertwiners V W := e.hom.2
    set P := T.conjTranspose * T with hPdef
    have hP : P.PosDef := PosDef.conjTranspose_mul_self T fun x y h => by
      have := congrArg S.mulVec h
      simpa [Matrix.mulVec_mulVec, hST] using this
    have hPm : P ∈ intertwiners V V :=
      mul_mem_intertwiners (conjTranspose_mem_intertwiners hTm) hTm
    obtain ⟨p, hR, hRP⟩ := exists_polynomial_inv_sqrt hP
    have hRm := aeval_mem_intertwiners hPm p
    have hcomm : Polynomial.aeval P p * P = P * Polynomial.aeval P p := by
      have := congrArg (Polynomial.aeval P) (mul_comm p Polynomial.X)
      simpa using this
    set R := Polynomial.aeval P p
    refine ⟨T * R, mul_mem_intertwiners hTm hRm, ?_, ?_⟩
    · rw [conjTranspose_mul, hR.eq, Matrix.mul_assoc, ← Matrix.mul_assoc T.conjTranspose, ← hPdef,
        ← Matrix.mul_assoc, hRP]
    · have hTc : T.conjTranspose = P * S := by
        rw [hPdef, Matrix.mul_assoc, hTS, Matrix.mul_one]
      rw [conjTranspose_mul, hR.eq, hTc, Matrix.mul_assoc, ← Matrix.mul_assoc R R,
        ← Matrix.mul_assoc (R * R), Matrix.mul_assoc R R P, hcomm, ← Matrix.mul_assoc R P, hRP,
        Matrix.one_mul, hTS]
  · rintro ⟨T, hT, h1, h2⟩
    exact ⟨⟨homMk T hT, homMk T.conjTranspose (conjTranspose_mem_intertwiners hT),
      hom_ext h1, hom_ext h2⟩⟩

end Checks.Corepresentations

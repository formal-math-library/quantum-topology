import Canon.AlgebraicGeometry.Hitchin.SpectralCorrespondence
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

noncomputable section

open Polynomial TensorProduct LinearMap

namespace SpectralCorrespondenceSanity

/-- Evaluation `Sym ℚ = ℚ[x] → ℚ` at `x = 1`: the algebra map with `ι c ↦ c`. -/
abbrev ev : SymmetricAlgebra ℚ ℚ →+* ℚ :=
  (SymmetricAlgebra.lift (LinearMap.id (R := ℚ))).toRingHom

/-- The scalar Higgs field `f = c · id ⊗ dz` on `ℚ²`, `f m = m ⊗ c`. -/
def scalarField (c : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] ℚ :=
  (TensorProduct.mk ℚ (Fin 2 → ℚ) ℚ).flip c

/-- The characteristic polynomial of a scalar endomorphism: `det(t - a) = (t - a)ⁿ`. -/
theorem charpoly_smul_one {K N : Type*} [CommRing K] [StrongRankCondition K] [AddCommGroup N]
    [Module K N] [Module.Free K N] [Module.Finite K N] (a : K) :
    (a • 1 : Module.End K N).charpoly = (X + C (-a)) ^ Module.finrank K N := by
  have h := LinearMap.charpoly_sub_smul (0 : Module.End K N) (-a)
  rw [zero_sub, neg_smul, neg_neg, LinearMap.charpoly_zero] at h
  rw [h, X_pow_comp]

/-- `ev (ι c) = c`. -/
theorem ev_ι (c : ℚ) : ev (SymmetricAlgebra.ι ℚ ℚ c) = c :=
  SymmetricAlgebra.lift_ι_apply _ c

/-- `Sym ℚ` is nontrivial (it maps onto `ℚ`). -/
instance : Nontrivial (SymmetricAlgebra ℚ ℚ) := ev.domain_nontrivial

/-- The coordinates of a matrix in Mathlib's standard basis are its entries. -/
theorem stdBasis_repr_apply {K m n : Type*} [CommRing K] [Fintype m] [Fintype n]
    (A : Matrix m n K) (i : m) (j : n) : (Matrix.stdBasis K m n).repr A (i, j) = A i j := by
  simp [Matrix.stdBasis]

/-- `Sym ℚ ⊗ ℚ²` has rank 2 over `Sym ℚ`. -/
theorem finrank_symTensor :
    Module.finrank (SymmetricAlgebra ℚ ℚ) (SymmetricAlgebra ℚ ℚ ⊗[ℚ] (Fin 2 → ℚ)) = 2 := by
  rw [Module.finrank_baseChange, Module.finrank_fin_fun]

/-- For `f = c · id ⊗ dz`, the contracted endomorphism is multiplication by `c · x`. -/
theorem higgsEnd_scalarField (c : ℚ) :
    higgsEnd (scalarField c) = SymmetricAlgebra.ι ℚ ℚ c • 1 := by
  refine TensorProduct.AlgebraTensorModule.ext fun s m => ?_
  simp [higgsEnd, scalarField, TensorProduct.smul_tmul', mul_comm]

/-- For `f = c · id ⊗ dz`, `higgsEnd f` is Mathlib's `Sym Ω`-linear extension of
`m ↦ (c x) ⊗ m`. -/
theorem higgsEnd_eq_liftBaseChange (c : ℚ) :
    higgsEnd (scalarField c) = LinearMap.liftBaseChange (SymmetricAlgebra ℚ ℚ)
      (TensorProduct.mk ℚ (SymmetricAlgebra ℚ ℚ) (Fin 2 → ℚ) (SymmetricAlgebra.ι ℚ ℚ c)) := by
  refine TensorProduct.AlgebraTensorModule.ext fun s m => ?_
  simp [higgsEnd, scalarField]

/-- For `f = 0` the contracted endomorphism is zero. -/
theorem higgsEnd_zero : higgsEnd (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] ℚ) = 0 := by
  refine TensorProduct.AlgebraTensorModule.ext fun s m => ?_
  simp [higgsEnd]

/-- `tr(f^i)` agrees with Mathlib's trace of `(c · id)^i` on `ℚ²`: both are `2cⁱ`. -/
theorem higgsPowerTrace_scalarField (c : ℚ) (i : ℕ) :
    ev (higgsPowerTrace (scalarField c) i) =
      LinearMap.trace ℚ (Fin 2 → ℚ) ((c • 1 : Module.End ℚ (Fin 2 → ℚ)) ^ i) := by
  simp [higgsPowerTrace, higgsEnd_scalarField, smul_pow, LinearMap.trace_one, map_ofNat]

/-- `tr(f³) = 16` for `f = 2 · id` on `ℚ²`. -/
theorem higgsPowerTrace_two_three : ev (higgsPowerTrace (scalarField 2) 3) = 16 := by
  rw [higgsPowerTrace_scalarField, smul_pow, one_pow, map_smul, LinearMap.trace_one,
    Module.finrank_fin_fun]
  norm_num

/-- The `GL_2` Hitchin point of `f = 2 · id` is `(tr f, tr f²) = (4, 8)`. -/
theorem traceHitchinPoint_two :
    ev (traceHitchinPoint (scalarField 2) ⟨0, by simp⟩) = 4 ∧
      ev (traceHitchinPoint (scalarField 2) ⟨1, by simp⟩) = 8 := by
  simp only [traceHitchinPoint, higgsPowerTrace_scalarField, smul_pow, one_pow, map_smul,
    LinearMap.trace_one, Module.finrank_fin_fun]
  norm_num

/-- For `f = 0` the `GL_2` Hitchin point is `0`: every `tr(0^{i+1})` vanishes (`tr(0⁰) = 2`
does not occur). -/
theorem traceHitchinPoint_zero :
    traceHitchinPoint (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] ℚ) = 0 := by
  funext i
  simp [traceHitchinPoint, higgsPowerTrace, higgsEnd_zero]

/-- Simpson's example: for `φ = 0` the characteristic polynomial is `t²`. -/
theorem higgsCharpoly_zero :
    higgsCharpoly (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] ℚ) = X ^ 2 := by
  rw [higgsCharpoly, higgsEnd_zero, LinearMap.charpoly_zero, finrank_symTensor]

/-- `det(t - f)` at `x = 1` agrees with Mathlib's characteristic polynomial of `c · id` on `ℚ²`:
both are `(t - c)²`. -/
theorem higgsCharpoly_scalarField (c : ℚ) :
    (higgsCharpoly (scalarField c)).map ev =
      LinearMap.charpoly (c • 1 : Module.End ℚ (Fin 2 → ℚ)) := by
  rw [higgsCharpoly, higgsEnd_scalarField, charpoly_smul_one, charpoly_smul_one,
    finrank_symTensor, Module.finrank_fin_fun, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, map_neg, ev_ι]

/-- Simpson: for `φ = 0` the Hitchin point is `0` (all `σᵢ` vanish). -/
theorem charHitchinPoint_zero :
    charHitchinPoint (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] ℚ) = 0 := by
  funext i
  have hi := i.isLt
  simp only [Module.finrank_fin_fun] at hi
  simp only [charHitchinPoint, higgsCharpoly_zero, Module.finrank_fin_fun, coeff_X_pow,
    Pi.zero_apply]
  split_ifs with h
  · exact absurd h (by omega)
  · simp

/-- For `f = 3 · id` on `ℚ²`: `σ₁ = tr f = 6` and `σ₂ = det f = 9`. -/
theorem charHitchinPoint_three :
    ev (charHitchinPoint (scalarField 3) ⟨0, by simp⟩) = 6 ∧
      ev (charHitchinPoint (scalarField 3) ⟨1, by simp⟩) = 9 := by
  have hp := higgsCharpoly_scalarField 3
  rw [charpoly_smul_one, Module.finrank_fin_fun] at hp
  simp only [charHitchinPoint, Module.finrank_fin_fun, map_mul, map_pow, map_neg, map_one,
    zero_add, ← Polynomial.coeff_map, hp]
  rw [← C_neg, coeff_X_add_C_pow, coeff_X_add_C_pow]
  norm_num [Nat.choose_one_right, Nat.choose_self, Nat.choose_zero_right]

/-- Simpson's family of endomorphisms of `M` given by a Higgs field `φ : M → M ⊗ Ω`: contraction
with `ℓ ∈ Ω^∨ = T`, `ℓ ↦ (id ⊗ ℓ) ∘ φ`. -/
def contractFamily {R M Ω : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Ω]
    [Module R Ω] (φ : M →ₗ[R] M ⊗[R] Ω) : Module.Dual R Ω →ₗ[R] Module.End R M where
  toFun ℓ := (TensorProduct.rid R M).toLinearMap ∘ₗ ℓ.lTensor M ∘ₗ φ
  map_add' ℓ ℓ' := by ext; simp [LinearMap.lTensor_add]
  map_smul' c ℓ := by ext; simp [LinearMap.lTensor_smul]

/-- For `Ω` free with basis `b`, Simpson's `σ(E, φ) = det(t - φ)` is Mathlib's
`LinearMap.polyCharpoly` of the contraction family `ℓ ↦ (id ⊗ ℓ) ∘ φ` in the dual basis, under
`Sym Ω ≃ MvPolynomial ι R`. Any `R`, any finite free `M`, any `φ` (no commutation). -/
theorem higgsCharpoly_eq_polyCharpoly {R M Ω ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup Ω] [Module R Ω] [Module.Free R M] [Module.Finite R M] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R Ω) (φ : M →ₗ[R] M ⊗[R] Ω) :
    (higgsCharpoly φ).map (SymmetricAlgebra.equivMvPolynomial b).toRingHom =
      (contractFamily φ).polyCharpoly b.dualBasis := by
  classical
  set bM := Module.Free.chooseBasis R M
  rw [LinearMap.polyCharpoly_eq_of_basis _ _ bM, higgsCharpoly,
    ← LinearMap.charpoly_toMatrix _ (Algebra.TensorProduct.basis (SymmetricAlgebra R Ω) bM),
    ← Matrix.charpoly_map, ← MvPolynomial.eval₂Hom_C_eq_bind₁, Matrix.charpoly.univ_map_eval₂Hom]
  congr 1
  refine Matrix.ext fun k l => ?_
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, Matrix.of_apply, Function.curry_apply,
    LinearMap.toMvPolynomial, Matrix.toMvPolynomial, Module.Basis.end_repr_apply,
    Algebra.TensorProduct.basis_apply, higgsEnd, LinearMap.liftBaseChange_tmul, one_smul]
  dsimp only [contractFamily, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [stdBasis_repr_apply, LinearMap.toMatrix_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe]
  generalize φ (bM l) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m ω =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.rid_tmul,
      Algebra.TensorProduct.basis_repr_tmul, map_smul,
      Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul]
    simp [SymmetricAlgebra.equivMvPolynomial, MvPolynomial.X, MvPolynomial.smul_monomial,
      Finset.sum_mul, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_comm]
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, ← Finset.sum_add_distrib]

end SpectralCorrespondenceSanity


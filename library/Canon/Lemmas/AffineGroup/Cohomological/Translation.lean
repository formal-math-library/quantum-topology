/-
Translations of polynomials in matrix entries by matrices with entries in an algebra.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Coaction

/-!
# Translations

For a matrix `M` over a `k`-algebra `R` the substitution `p ↦ p (x M)` is a map
`k[x] → k[x] ⊗ R`.  These compose as matrices multiply, and a functional on polynomials is
contracted against them.

## Main results

* `AffineGroup.translateExt_polyCoact`: translations compose.
* `AffineGroup.eq_of_contract`: contractions with functionals separate `k[x] ⊗ R`.
-/

noncomputable section

open TensorProduct MvPolynomial

namespace AffineGroup

variable {d : ℕ} {k : Type*} [Field k] {R R' : Type*} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- Contraction with a functional on polynomials. -/
def contractWith (ℓ : MvPolynomial (Fin d × Fin d) k →ₗ[k] k) :
    MvPolynomial (Fin d × Fin d) k ⊗[k] R →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap ∘ₗ ℓ.rTensor R

/-- Contraction of a pure tensor. -/
@[simp]
theorem contractWith_tmul (ℓ : MvPolynomial (Fin d × Fin d) k →ₗ[k] k)
    (p : MvPolynomial (Fin d × Fin d) k) (r : R) : contractWith ℓ (p ⊗ₜ r) = ℓ p • r := by
  simp [contractWith]

/-- Contraction commutes with algebra maps. -/
theorem contractWith_map (ℓ : MvPolynomial (Fin d × Fin d) k →ₗ[k] k) (f : R →ₐ[k] R')
    (z : MvPolynomial (Fin d × Fin d) k ⊗[k] R) :
    f (contractWith ℓ z) = contractWith ℓ (Algebra.TensorProduct.map (AlgHom.id k _) f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Contraction is linear over the coefficients. -/
theorem contractWith_mul (ℓ : MvPolynomial (Fin d × Fin d) k →ₗ[k] k)
    (z : MvPolynomial (Fin d × Fin d) k ⊗[k] R) (r : R) :
    contractWith ℓ (z * (1 ⊗ₜ r)) = contractWith ℓ z * r := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p s => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- Contractions separate points. -/
theorem eq_of_contract {z w : MvPolynomial (Fin d × Fin d) k ⊗[k] R}
    (h : ∀ ℓ, contractWith ℓ z = contractWith ℓ w) : z = w := by
  classical
  let b := MvPolynomial.basisMonomials (Fin d × Fin d) k
  refine (TensorProduct.equivFinsuppOfBasisLeft (N := R) b).injective (Finsupp.ext fun i ↦ ?_)
  have hco : ∀ z : MvPolynomial (Fin d × Fin d) k ⊗[k] R,
      TensorProduct.equivFinsuppOfBasisLeft b z i = contractWith (b.coord i) z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p r => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [hco, hco, h]

/-- Translations commute with algebra maps. -/
theorem map_polyCoact (f : R →ₐ[k] R') (M : Fin d → Fin d → R)
    (q : MvPolynomial (Fin d × Fin d) k) :
    Algebra.TensorProduct.map (AlgHom.id k _) f (polyCoact k M q) =
      polyCoact k (fun i j ↦ f (M i j)) q := by
  rw [← AlgHom.comp_apply]
  congr 1
  exact MvPolynomial.algHom_ext fun p ↦ by simp [polyCoact]

/-- The extension of a translation to `k[x] ⊗ R`. -/
def translateExt (M : Fin d → Fin d → R) :
    MvPolynomial (Fin d × Fin d) k ⊗[k] R →ₐ[k] MvPolynomial (Fin d × Fin d) k ⊗[k] R :=
  Algebra.TensorProduct.lift (polyCoact k M) Algebra.TensorProduct.includeRight
    fun _ _ ↦ Commute.all _ _

/-- The extension fixes the coefficients. -/
@[simp]
theorem translateExt_one_tmul (M : Fin d → Fin d → R) (r : R) :
    translateExt (k := k) M (1 ⊗ₜ r) = 1 ⊗ₜ r := by
  simp [translateExt]

/-- The extension on a pure tensor. -/
theorem translateExt_tmul (M : Fin d → Fin d → R) (p : MvPolynomial (Fin d × Fin d) k) (r : R) :
    translateExt (k := k) M (p ⊗ₜ r) = polyCoact k M p * (1 ⊗ₜ r) := by
  simp [translateExt]

/-- Translations compose as matrices multiply. -/
theorem translateExt_polyCoact (M N : Fin d → Fin d → R)
    (q : MvPolynomial (Fin d × Fin d) k) :
    translateExt (k := k) M (polyCoact k N q) = polyCoact k (fun i j ↦ ∑ l, M i l * N l j) q := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  simp only [polyCoact, AlgHom.comp_apply, aeval_X, map_sum, translateExt_tmul, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.tmul_sum]
  exact Finset.sum_comm

/-- Translation by the identity matrix. -/
theorem polyCoact_one (q : MvPolynomial (Fin d × Fin d) k) :
    polyCoact k (fun i j ↦ (1 : Matrix (Fin d) (Fin d) R) i j) q = q ⊗ₜ 1 := by
  rw [← Algebra.TensorProduct.includeLeft_apply (S := k) (R := k)]
  congr 1
  exact MvPolynomial.algHom_ext fun p ↦ by
    simp [polyCoact, Matrix.one_apply, TensorProduct.tmul_ite, Finset.sum_ite_eq']

/-- Translating and then evaluating at the identity matrix is evaluation. -/
theorem contractWith_eval_polyCoact (M : Fin d → Fin d → R)
    (q : MvPolynomial (Fin d × Fin d) k) :
    contractWith (aeval fun p : Fin d × Fin d ↦
      (1 : Matrix (Fin d) (Fin d) k) p.1 p.2).toLinearMap (polyCoact k M q) =
        aeval (fun p : Fin d × Fin d ↦ M p.1 p.2) q := by
  have h : (Algebra.TensorProduct.lid k R).toAlgHom.comp ((Algebra.TensorProduct.map
      (aeval fun p : Fin d × Fin d ↦ (1 : Matrix (Fin d) (Fin d) k) p.1 p.2)
      (AlgHom.id k R)).comp (polyCoact k M)) = aeval fun p : Fin d × Fin d ↦ M p.1 p.2 :=
    MvPolynomial.algHom_ext fun p ↦ by simp [polyCoact, Matrix.one_apply, ite_smul]
  rw [← h]
  rfl

end AffineGroup

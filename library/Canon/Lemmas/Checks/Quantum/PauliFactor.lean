import Canon.Quantum.Pauli
import Canon.Quantum.QubitSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Pauli operators on one factor of a tensor product of qubits

Rowell and Wang (*Mathematics of topological quantum computing*, Section 4.5) put a qubit `ℂ²` at
each site, take the tensor product of these spaces as the Hilbert space, and let the Pauli matrix
`σᵅ` with an index `k` act by `σᵅ` on the factor `k` and by the identity on the others. The library
writes the Hilbert space by the coefficients at the bit strings. Here its Pauli operators are shown
to be these operators.

* `Checks.PauliFactor.toQubitSpace`: the tensor product of the qubits in its basis of bit strings.
* `Checks.PauliFactor.pauliX_onFactor`, `Checks.PauliFactor.pauliY_onFactor`,
  `Checks.PauliFactor.pauliZ_onFactor`: the Pauli operators act by the three matrices on one factor.
-/

namespace Checks.PauliFactor

open Quantum PiTensorProduct
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The tensor product of one qubit for each site is the space of the register: the tensor product
of basis vectors goes to the basis vector of their bit string. -/
noncomputable def toQubitSpace : (⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) ≃ₗ[ℂ] QubitSpace ι :=
  (Basis.piTensorProduct fun _ : ι => (EuclideanSpace.basisFun (ZMod 2) ℂ).toBasis).equiv
    (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis (Equiv.refl _)

/-- The coefficient of a tensor product of vectors at a bit string is the product of theirs. -/
theorem toQubitSpace_tprod (v : ι → EuclideanSpace ℂ (ZMod 2)) (x : ι → ZMod 2) :
    toQubitSpace ι (tprod ℂ v) x = ∏ i, v i (x i) := by
  have h : (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.repr (toQubitSpace ι (tprod ℂ v)) =
      (Basis.piTensorProduct fun _ : ι =>
        (EuclideanSpace.basisFun (ZMod 2) ℂ).toBasis).repr (tprod ℂ v) := by
    rw [toQubitSpace, Module.Basis.equiv, LinearEquiv.trans_apply, Equiv.refl_symm,
      Module.Basis.reindex_refl, LinearEquiv.apply_symm_apply]
  simpa using DFunLike.congr_fun h x

/-- The operator that acts by the matrix `A` on the factor `e` of the tensor product and by the
identity on the others. -/
noncomputable def onFactor (e : ι) (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) →ₗ[ℂ] ⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2) :=
  PiTensorProduct.map (Function.update (fun _ => LinearMap.id) e (Matrix.toLpLin 2 2 A))

/-- A matrix that acts on one factor acts on one bit. -/
theorem toQubitSpace_onFactor (e : ι) (A : Matrix (ZMod 2) (ZMod 2) ℂ)
    (t : ⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) (x : ι → ZMod 2) :
    toQubitSpace ι (onFactor e A t) x =
      ∑ b, A (x e) b * toQubitSpace ι t (Function.update x e b) := by
  induction t using PiTensorProduct.induction_on with
  | add t u ht hu =>
    simp only [map_add, PiLp.add_apply, ht, hu, mul_add, Finset.sum_add_distrib]
  | smul_tprod c v =>
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, onFactor, PiTensorProduct.map_tprod,
      toQubitSpace_tprod, mul_left_comm _ c, ← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    have h (b : ZMod 2) : ∏ i, v i (Function.update x e b i) =
        v e b * ∏ i ∈ Finset.univ.erase e, v i (x i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [h, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    · rw [Function.update_self, Matrix.toLpLin_apply]
      rfl
    · exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), LinearMap.id_apply]

/-- The Pauli matrix `σˣ` on the two basis states of a qubit. -/
def sigmaX : Matrix (ZMod 2) (ZMod 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σʸ` on the two basis states of a qubit. -/
def sigmaY : Matrix (ZMod 2) (ZMod 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σᶻ` on the two basis states of a qubit. -/
def sigmaZ : Matrix (ZMod 2) (ZMod 2) ℂ := !![1, 0; 0, -1]

/-- A bit is zero or one. -/
theorem eq_zero_or_eq_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by
  decide

/-- An operator whose matrix changes one bit only is the operator of a matrix on one factor. -/
theorem toEuclideanCLM_onFactor {e : ι} {A : Matrix (ZMod 2) (ZMod 2) ℂ}
    {M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : ∀ x b, M x (Function.update x e b) = A (x e) b)
    (hM : ∀ x y, M x y ≠ 0 → Function.update x e (y e) = y)
    (t : ⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) M (toQubitSpace ι t) = toQubitSpace ι (onFactor e A t) := by
  ext x
  rw [toQubitSpace_onFactor, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [← hA]
  symm
  refine Finset.sum_of_injOn (Function.update x e) (fun a _ b _ h => ?_) (by simp) ?_ fun _ _ => rfl
  · simpa using congrFun h e
  · refine fun y _ hy => ?_
    by_contra h
    exact hy ⟨y e, Finset.mem_coe.2 (Finset.mem_univ _), hM x y (left_ne_zero_of_mul h)⟩

omit [Fintype ι] in
/-- Flipping the bit `e` of `y` gives `x` exactly when the two agree but for that bit. -/
theorem update_eq_iff (e : ι) (x y : ι → ZMod 2) :
    x = y + Pi.single e 1 ↔ Function.update x e (y e) = y ∧ x e = y e + 1 := by
  constructor
  · rintro rfl
    refine ⟨funext fun i => ?_, by simp⟩
    by_cases h : i = e
    · subst h
      simp
    · simp [h]
  · rintro ⟨h, h'⟩
    funext i
    by_cases hi : i = e
    · subst hi
      simp [h']
    · simpa [hi] using congrFun h i

/-- The Pauli operator `σˣ` at a site acts by the Pauli matrix `σˣ` on the qubit there and by the
identity on the others. -/
theorem pauliX_onFactor (e : ι) (t : ⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) :
    pauliX e (toQubitSpace ι t) = toQubitSpace ι (onFactor e sigmaX t) := by
  refine toEuclideanCLM_onFactor (fun x b => ?_) (fun x y h => ?_) t
  · simp only [Matrix.of_apply, update_eq_iff, Function.update_self, true_and]
    rcases eq_zero_or_eq_one (x e) with h | h <;> rcases eq_zero_or_eq_one b with rfl | rfl <;>
      rw [h]
    · exact if_neg (by decide)
    · exact if_pos (by decide)
    · exact if_pos (by decide)
    · exact if_neg (by decide)
  · exact ((update_eq_iff e x y).1 (by simpa using h)).1

/-- The Pauli operator `σʸ` at a site acts by the Pauli matrix `σʸ` on the qubit there and by the
identity on the others. -/
theorem pauliY_onFactor (e : ι) (t : ⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) :
    pauliY e (toQubitSpace ι t) = toQubitSpace ι (onFactor e sigmaY t) := by
  refine toEuclideanCLM_onFactor (fun x b => ?_) (fun x y h => ?_) t
  · simp only [Matrix.of_apply, update_eq_iff, Function.update_self, true_and]
    rcases eq_zero_or_eq_one (x e) with h | h <;> rcases eq_zero_or_eq_one b with rfl | rfl <;>
      rw [h]
    · exact if_neg (by decide)
    · exact (if_pos (by decide)).trans (if_neg (by decide))
    · exact (if_pos (by decide)).trans (if_pos rfl)
    · exact if_neg (by decide)
  · exact ((update_eq_iff e x y).1 (by by_contra h'; exact h (if_neg h'))).1

/-- The Pauli operator `σᶻ` at a site acts by the Pauli matrix `σᶻ` on the qubit there and by the
identity on the others. -/
theorem pauliZ_onFactor (e : ι) (t : ⨂[ℂ] _ : ι, EuclideanSpace ℂ (ZMod 2)) :
    pauliZ e (toQubitSpace ι t) = toQubitSpace ι (onFactor e sigmaZ t) := by
  refine toEuclideanCLM_onFactor (fun x b => ?_) (fun x y h => ?_) t
  · by_cases hb : x e = b
    · subst hb
      rw [Function.update_eq_self, Matrix.diagonal_apply_eq]
      rcases eq_zero_or_eq_one (x e) with h | h <;> rw [h]
      · exact if_pos rfl
      · exact if_neg (by decide)
    · rw [Matrix.diagonal_apply_ne _ fun h => hb (by simpa using congrFun h e)]
      rcases eq_zero_or_eq_one (x e) with h | h <;> rcases eq_zero_or_eq_one b with rfl | rfl <;>
        rw [h] at hb ⊢
      · exact absurd rfl hb
      · rfl
      · rfl
      · exact absurd rfl hb
  · obtain rfl : x = y := by
      by_contra h'
      exact h (Matrix.diagonal_apply_ne _ h')
    exact Function.update_eq_self e x

end Checks.PauliFactor

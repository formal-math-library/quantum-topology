import Canon.Lemmas.DerivedGeometry.DeRhamLine.Thickening
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The crystal of the Weyl algebra corepresents evaluation

Let `M` be free over `k[X]` on a sequence `b` with `d (b j) = b (j + 1)`, as is the Weyl algebra
with `b j = ∂^j`. For an `A`-module `N`, a linear map `φ : A ⊗ M → N` gives compatible elements
`∑_{j<m} e^j/j! ⊗ φ (1 ⊗ b j)` of `A[e]/e^m ⊗ N`; every compatible family comes from exactly one
`φ`.
-/

noncomputable section

open Polynomial TensorProduct

namespace DerivedGeometry.DeRhamLine

universe u v w

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k[X] A] [Algebra ℚ A]
variable {N : Type w} [AddCommGroup N] [Module A N]

variable (k A) in
/-- The truncated exponential series with coefficients `v`. -/
def expSection (v : ℕ → N) (m : ℕ) : Thickening k A m ⊗[A] N :=
  ∑ j ∈ Finset.range m, dividedPow (Thickening.eps k A m) j ⊗ₜ v j

/-- The coefficient of `e^i` in `A[e]/e^m ⊗ N`. -/
def sectionCoeff (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k[X] A]
    (N : Type w) [AddCommGroup N] [Module A N] (m i : ℕ) : Thickening k A m ⊗[A] N →ₗ[A] N :=
  (TensorProduct.lid A N).toLinearMap ∘ₗ (Thickening.coeff k A m i).rTensor N

omit [Algebra ℚ A] in
/-- The coefficient of `e^i` of a pure tensor. -/
theorem sectionCoeff_tmul (m i : ℕ) (x : Thickening k A m) (n : N) :
    sectionCoeff k A N m i (x ⊗ₜ n) = Thickening.coeff k A m i x • n := by
  simp [sectionCoeff]

omit [Algebra ℚ A] in
/-- An element is determined by its coefficients below `m`. -/
theorem ext_sectionCoeff {m : ℕ} {x y : Thickening k A m ⊗[A] N}
    (h : ∀ i < m, sectionCoeff k A N m i x = sectionCoeff k A N m i y) : x = y := by
  have key : ∀ z : Thickening k A m ⊗[A] N,
      ∑ i ∈ Finset.range m, (Thickening.eps k A m ^ i) ⊗ₜ sectionCoeff k A N m i z = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, tmul_add, Finset.sum_add_distrib, hz, hz']
    | tmul t n =>
      simp only [sectionCoeff_tmul, ← smul_tmul, ← sum_tmul, Algebra.smul_def]
      rw [Thickening.sum_coeff]
  rw [← key x, ← key y]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

omit [Algebra ℚ A] in
/-- Truncation keeps the coefficients in range. -/
theorem sectionCoeff_proj {m n i : ℕ} (h : n ≤ m) (hi : i < n) (x : Thickening k A m ⊗[A] N) :
    sectionCoeff k A N n i ((Thickening.proj k A h).toLinearMap.rTensor N x) =
      sectionCoeff k A N m i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a =>
    rw [LinearMap.rTensor_tmul, sectionCoeff_tmul, sectionCoeff_tmul]
    congr 1
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective t
    refine (congrArg (Thickening.coeff k A n i) ?_).trans
      ((Thickening.coeff_mk hi p).trans (Thickening.coeff_mk (lt_of_lt_of_le hi h) p).symm)
    have he : eval₂ (Thickening.incl k A n) (Thickening.eps k A n) ((X : A[X]) ^ m) = 0 := by
      rw [eval₂_X_pow]
      exact pow_eq_zero_of_le h Thickening.eps_pow
    exact (AdjoinRoot.lift_mk he p).trans (AdjoinRoot.aeval_eq (f := (X : A[X]) ^ n) p)

/-- The coefficients of an exponential series. -/
theorem sectionCoeff_expSection (v : ℕ → N) {m i : ℕ} (hi : i < m) :
    sectionCoeff k A N m i (expSection k A v m) = algebraMap ℚ A (i.factorial : ℚ)⁻¹ • v i := by
  rw [expSection, map_sum]
  have h : ∀ j, sectionCoeff k A N m i (dividedPow (Thickening.eps k A m) j ⊗ₜ v j) =
      if i = j then algebraMap ℚ A (j.factorial : ℚ)⁻¹ • v j else 0 := fun j => by
    have hd : dividedPow (Thickening.eps k A m) j =
        algebraMap ℚ A (j.factorial : ℚ)⁻¹ • Thickening.eps k A m ^ j := by
      rw [Algebra.smul_def]
      rfl
    rw [sectionCoeff_tmul, hd, map_smul, Thickening.coeff_eps_pow hi, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hi)]

/-- Compatible families are the exponential series, each in exactly one way. -/
theorem existsUnique_expSection (s : ∀ m, Thickening k A m ⊗[A] N)
    (hs : ∀ {m n} (h : n ≤ m), (Thickening.proj k A h).toLinearMap.rTensor N (s m) = s n) :
    ∃! v : ℕ → N, ∀ m, expSection k A v m = s m := by
  have hinv : ∀ i : ℕ, algebraMap ℚ A (i.factorial : ℚ)⁻¹ * (i.factorial : A) = 1 := fun i => by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero), map_one]
  refine ⟨fun i => (i.factorial : A) • sectionCoeff k A N (i + 1) i (s (i + 1)), fun m => ?_,
    fun v hv => funext fun i => ?_⟩
  · refine ext_sectionCoeff fun i hi => ?_
    rw [sectionCoeff_expSection _ hi, smul_smul, hinv, one_smul, ← hs (Nat.succ_le_of_lt hi),
      sectionCoeff_proj _ (Nat.lt_succ_self i)]
  · rw [← hv (i + 1), sectionCoeff_expSection v (Nat.lt_succ_self i), smul_smul, mul_comm, hinv,
      one_smul]

section Free

variable [Algebra k A] [IsScalarTower k k[X] A]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]
variable (b : Module.Basis ℕ k[X] M)

omit [Algebra k A] [IsScalarTower k k[X] A] [Module k M] [IsScalarTower k k[X] M] in
/-- **Corepresentation.** Linear maps out of `A ⊗ M` are the compatible families of sections of
`A[e]/e^m ⊗ N`. -/
theorem existsUnique_linearMap (s : ∀ m, Thickening k A m ⊗[A] N)
    (hs : ∀ {m n} (h : n ≤ m), (Thickening.proj k A h).toLinearMap.rTensor N (s m) = s n) :
    ∃! φ : A ⊗[k[X]] M →ₗ[A] N, ∀ m, expSection k A (fun j => φ (1 ⊗ₜ b j)) m = s m := by
  obtain ⟨v, hv, huniq⟩ := existsUnique_expSection s hs
  refine ⟨(b.baseChange A).constr A v, fun m => ?_, fun φ hφ => (b.baseChange A).ext fun j => ?_⟩
  · rw [← hv m]
    exact congrArg (expSection k A · m) (funext fun j => by
      rw [← Module.Basis.baseChange_apply, Module.Basis.constr_basis])
  · rw [Module.Basis.constr_basis, ← huniq _ hφ, Module.Basis.baseChange_apply]

end Free

end DerivedGeometry.DeRhamLine

end

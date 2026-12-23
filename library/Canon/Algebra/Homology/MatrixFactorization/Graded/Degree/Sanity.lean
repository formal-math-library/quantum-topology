import Canon.Algebra.Homology.MatrixFactorization.Graded.Degree
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests of homogeneous elements and maps of free graded modules

The ring is `ℚ[x]` with `x` in degree `1`, the modules free on one or two vectors.
-/

namespace GradedFreeModuleTests

open MvPolynomial

/-- In the module `ℚ[x]` with its generator `1` in degree `d`, the element `1` is homogeneous of
degree `n` only for `n = d`. -/
theorem isHomogeneous_singleton_one_iff (d n : ℤ) :
    (Module.Basis.singleton PUnit.{1} (MvPolynomial (Fin 1) ℚ)).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ fun _ : Fin 1 => (1 : ℤ)) (fun _ => d) n 1 ↔ n = d := by
  refine ⟨fun h => ?_, fun h _ => ?_⟩
  · have h1 := h PUnit.unit
    rw [Module.Basis.singleton_repr] at h1
    have e := IsWeightedHomogeneous.inj_right one_ne_zero (isWeightedHomogeneous_one ℚ _) h1
    simp only at e
    omega
  · rw [Module.Basis.singleton_repr, h, sub_self]
    exact isWeightedHomogeneous_one ℚ _

/-- The element `1 + x` is homogeneous of no degree. -/
theorem not_isHomogeneous_one_add_X (d n : ℤ) :
    ¬ (Module.Basis.singleton PUnit.{1} (MvPolynomial (Fin 1) ℚ)).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ fun _ : Fin 1 => (1 : ℤ)) (fun _ => d) n (1 + X 0) := by
  intro h
  have h1 := h PUnit.unit
  rw [Module.Basis.singleton_repr] at h1
  have e0 := h1 (d := 0) (by simp)
  have e1 := h1 (d := Finsupp.single 0 1) (by simp [coeff_X, MvPolynomial.coeff_one, eq_comm])
  simp [Finsupp.weight_single] at e0 e1
  omega

/-- Multiplication by `x` from the module with generator in degree `d` to the one with generator
in degree `d'` has degree `k` only for `k = 1 + d' - d`. -/
theorem mulLeft_X_isHomogeneous_iff (d d' k : ℤ) :
    (LinearMap.mulLeft (MvPolynomial (Fin 1) ℚ) (X 0 : MvPolynomial (Fin 1) ℚ)).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ fun _ : Fin 1 => (1 : ℤ))
      (Module.Basis.singleton PUnit.{1} (MvPolynomial (Fin 1) ℚ)) (fun _ => d)
      (Module.Basis.singleton PUnit.{1} (MvPolynomial (Fin 1) ℚ)) (fun _ => d') k ↔
      k = 1 + d' - d := by
  refine ⟨fun h => ?_, fun hk n x hx i => ?_⟩
  · have h1 := h d 1 ((isHomogeneous_singleton_one_iff d d).2 rfl) PUnit.unit
    rw [Module.Basis.singleton_repr, LinearMap.mulLeft_apply, mul_one] at h1
    have e := IsWeightedHomogeneous.inj_right (X_ne_zero 0)
      (isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (1 : ℤ)) 0) h1
    simp only at e
    omega
  · have h1 := hx PUnit.unit
    rw [Module.Basis.singleton_repr] at h1 ⊢
    rw [LinearMap.mulLeft_apply, show n + k - d' = 1 + (n - d) by omega]
    exact (isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (1 : ℤ)) 0).mul h1

/-- The identity from generator degree `1` to generator degree `0` lowers degrees by `1`, so it is
not a map of degree `0`. -/
theorem not_id_isHomogeneous_zero :
    ¬ (LinearMap.id : MvPolynomial (Fin 1) ℚ →ₗ[MvPolynomial (Fin 1) ℚ]
      MvPolynomial (Fin 1) ℚ).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ fun _ : Fin 1 => (1 : ℤ))
      (Module.Basis.singleton PUnit.{1} (MvPolynomial (Fin 1) ℚ)) (fun _ => 1)
      (Module.Basis.singleton PUnit.{1} (MvPolynomial (Fin 1) ℚ)) (fun _ => 0) 0 := fun h => by
  have := (isHomogeneous_singleton_one_iff 0 (1 + 0)).1
    (h 1 1 ((isHomogeneous_singleton_one_iff 1 1).2 rfl))
  omega

/-- The identity of a free graded module has degree `0`, whatever the pieces are. -/
theorem id_isHomogeneous_zero {R : Type} [CommRing R] {σ : Type} [SetLike σ R] (𝒜 : ℤ → σ)
    {ι M : Type} [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (deg : ι → ℤ) :
    (LinearMap.id : M →ₗ[R] M).IsHomogeneous 𝒜 b deg b deg 0 := fun n x hx => by
  rw [add_zero]
  exact hx

/-- In `ℚ[x]²` with generators in degrees `0` and `1` the sum of the generators is homogeneous of
no degree: every coordinate counts, and each is shifted by the degree of its own generator. -/
theorem not_isHomogeneous_basisFun_sum (n : ℤ) :
    ¬ (Pi.basisFun (MvPolynomial (Fin 1) ℚ) (Fin 2)).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ fun _ : Fin 1 => (1 : ℤ)) ![0, 1] n (fun _ => 1) := by
  intro h
  have e0 := IsWeightedHomogeneous.inj_right one_ne_zero (isWeightedHomogeneous_one ℚ _)
    (by simpa using h 0)
  have e1 := IsWeightedHomogeneous.inj_right one_ne_zero (isWeightedHomogeneous_one ℚ _)
    (by simpa using h 1)
  omega

/-- In the same module each generator has its own degree. -/
theorem isHomogeneous_basisFun (i : Fin 2) :
    (Pi.basisFun (MvPolynomial (Fin 1) ℚ) (Fin 2)).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ fun _ : Fin 1 => (1 : ℤ)) ![0, 1] ((i : ℕ) : ℤ)
      (Pi.single i 1) := by
  intro j
  rw [Pi.basisFun_repr]
  fin_cases i <;> fin_cases j <;>
    simp [isWeightedHomogeneous_one, (weightedHomogeneousSubmodule ℚ _ _).zero_mem]

/-- Elements of one degree are closed under addition, and a ring element of degree `k` raises the
degree by `k`. -/
theorem isHomogeneous_add_and_smul {R : Type} [CommRing R] {σ : Type} [SetLike σ R]
    [AddSubmonoidClass σ R] (𝒜 : ℤ → σ) [SetLike.GradedMul 𝒜] {ι M : Type} [AddCommGroup M]
    [Module R M] (b : Module.Basis ι R M) (deg : ι → ℤ) {n k : ℤ} {x y : M} {r : R}
    (hx : b.IsHomogeneous 𝒜 deg n x) (hy : b.IsHomogeneous 𝒜 deg n y) (hr : r ∈ 𝒜 k) :
    b.IsHomogeneous 𝒜 deg n (x + y) ∧ b.IsHomogeneous 𝒜 deg (k + n) (r • x) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [map_add]
    exact add_mem (hx i) (hy i)
  · rw [map_smul, show k + n - deg i = k + (n - deg i) by ring]
    exact SetLike.GradedMul.mul_mem hr (hx i)

end GradedFreeModuleTests

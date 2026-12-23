import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Units of `ℂ ⊗ R`

An element of `ℂ ⊗ R` is `a + b i` with `a` and `b` in `R`, and it is a unit only if `a² + b²` is a
unit of `R`.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Complex conjugation on `ℂ ⊗ R`. -/
abbrev conjTensor (R : Type*) [CommRing R] [Algebra ℝ R] : ℂ ⊗[ℝ] R →ₐ[ℝ] ℂ ⊗[ℝ] R :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ R)

/-- `conjTensor` on a pure tensor. -/
theorem conjTensor_tmul (z : ℂ) (r : R) : conjTensor R (z ⊗ₜ r) = starRingEnd ℂ z ⊗ₜ r :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- Every element of `ℂ ⊗ R` is `a + b i`. -/
theorem exists_re_im (w : ℂ ⊗[ℝ] R) : ∃ a b : R, w = 1 ⊗ₜ a + Complex.I ⊗ₜ b := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul z r =>
    refine ⟨z.re • r, z.im • r, ?_⟩
    rw [← smul_tmul, ← smul_tmul, ← add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [tmul_add, tmul_add]; abel⟩

/-- `(a + b i) (a - b i) = a² + b²`. -/
theorem mul_conjTensor (a b : R) : (1 ⊗ₜ a + Complex.I ⊗ₜ b : ℂ ⊗[ℝ] R) *
    conjTensor R (1 ⊗ₜ a + Complex.I ⊗ₜ b) = 1 ⊗ₜ (a * a + b * b) := by
  have h : Complex.I ⊗ₜ[ℝ] (a * b) + (-Complex.I) ⊗ₜ[ℝ] (a * b) = 0 := by
    rw [← add_tmul, add_neg_cancel, zero_tmul]
  rw [map_add, conjTensor_tmul, conjTensor_tmul, map_one, Complex.conj_I, mul_add, add_mul, add_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_neg, Complex.I_mul_I,
    neg_neg]
  rw [mul_comm b a, tmul_add, add_assoc, ← add_assoc (Complex.I ⊗ₜ _), h, zero_add]

/-- A unit of `ℂ ⊗ R` is `a + b i` with a unit `a² + b²` of `R`. -/
theorem exists_re_im_unit (u : (ℂ ⊗[ℝ] R)ˣ) : ∃ (a b : R) (n : Rˣ),
    (u : ℂ ⊗[ℝ] R) = 1 ⊗ₜ a + Complex.I ⊗ₜ b ∧ a * a + b * b = n := by
  obtain ⟨a, b, hab⟩ := exists_re_im (u : ℂ ⊗[ℝ] R)
  obtain ⟨c, d, hcd⟩ := exists_re_im ((u⁻¹ : (ℂ ⊗[ℝ] R)ˣ) : ℂ ⊗[ℝ] R)
  have h : (a * a + b * b) * (c * c + d * d) = 1 := by
    apply Algebra.TensorProduct.includeRight_injective (R := ℝ) (A := ℂ)
      (algebraMap ℝ ℂ).injective
    rw [map_mul, map_one]
    change (1 : ℂ) ⊗ₜ[ℝ] (a * a + b * b) * 1 ⊗ₜ (c * c + d * d) = 1
    rw [← mul_conjTensor, ← mul_conjTensor, ← hab, ← hcd, mul_mul_mul_comm, ← map_mul,
      Units.mul_inv, map_one, mul_one]
  exact ⟨a, b, ⟨_, _, h, by rw [mul_comm, h]⟩, hab, rfl⟩

/-- The element of a commutative ring that is the unit `r` on the part cut out by the idempotent `e`
and `1` on the other part. -/
def partUnit {S : Type*} [CommRing S] (r : Sˣ) (e : S) (he : e * e = e) : Sˣ where
  val := r * e + (1 - e)
  inv := (r⁻¹ : Sˣ) * e + (1 - e)
  val_inv := by linear_combination (e * e) * r.mul_inv + he * (2 - r - (r⁻¹ : Sˣ))
  inv_val := by linear_combination (e * e) * r.inv_mul + he * (2 - r - (r⁻¹ : Sˣ))

end ComplementaryLemmas.ShimuraClassical

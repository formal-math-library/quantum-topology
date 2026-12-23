/-
The quaternionic spinors of Seiberg–Witten theory as the complex plane of the Pauli matrices.
-/
import Canon.Geometry.Manifold.Spinc.Frame
import Canon.Lemmas.SeibergWitten.ConjugationChain

/-!
# The spin representation by Pauli matrices

The spin representation of three-space is `ℂ²` with its standard Hermitian product, on which the
vectors of an oriented orthonormal basis act by `-i σ₁, -i σ₂, -i σ₃` for the Pauli matrices.  The
library works with quaternions and the complex structure of a unit vector `n`.  For every `n` this
is the same representation.

## Main results

* `Checks.SpinorPlane.exists_linearEquiv`: the identification of `ℂ²` with the quaternions.
-/

open Quaternion SeibergWitten Matrix

namespace Checks.SpinorPlane

/-- The quaternion with the complex coordinates `z` in the basis `1, j`. -/
def ofPair (z : Fin 2 → ℂ) : ℍ[ℝ] := ⟨(z 0).re, -(z 1).im, (z 1).re, -(z 0).im⟩

/-- **The spin representation by Pauli matrices.** For every unit vector `n` the quaternions, with
the complex structure of `n`, are the complex plane `ℂ²` with its standard Hermitian product, and a
vector `v` acts by `-i (v₁ σ₁ + v₂ σ₂ + v₃ σ₃)`.  So the quadratic map at `ψ` has the value
`(i / 2) ⟨(v₁ σ₁ + v₂ σ₂ + v₃ σ₃) ψ, ψ⟩` at `v`. -/
theorem exists_linearEquiv (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    ∃ Φ : (Fin 2 → ℂ) ≃ₗ[ℝ] ℍ[ℝ], (∀ c z, Φ (c • z) = spinorSMul n c (Φ z)) ∧
      (∀ z w, spinorInner n (Φ z) (Φ w) = z ⬝ᵥ star w) ∧
      (∀ v z, clifford v (Φ z) =
        Φ (-Complex.I • ((∑ k, (v k : ℂ) • SpincFrame.pauli k) *ᵥ z))) ∧
      ∀ z v, quadratic n (Φ z) v =
        Complex.I / 2 * (((∑ k, (v k : ℂ) • SpincFrame.pauli k) *ᵥ z) ⬝ᵥ star z) := by
  have hr (z : Fin 2 → ℂ) : (ofPair z).re = (z 0).re := rfl
  have hi (z : Fin 2 → ℂ) : (ofPair z).imI = -(z 1).im := rfl
  have hj (z : Fin 2 → ℂ) : (ofPair z).imJ = (z 1).re := rfl
  have hk (z : Fin 2 → ℂ) : (ofPair z).imK = -(z 0).im := rfl
  obtain ⟨q, hq, hqn⟩ := exists_normSq_eq_one_conjugating
    (a := ![0, 0, 1]) (b := n) (by simp [dotProduct, Fin.sum_univ_three]) hn
  have hq1 : q * star q = 1 := by rw [Quaternion.self_mul_star, hq, Quaternion.coe_one]
  have hq2 : star q * q = 1 := by rw [Quaternion.star_mul_self, hq, Quaternion.coe_one]
  have hn' : q * imQ n = imQ ![0, 0, 1] * q := by
    rw [hqn, ← mul_assoc, ← mul_assoc, hq1, one_mul]
  let g (p : ℍ[ℝ]) : Fin 2 → ℂ := ![⟨p.re, -p.imK⟩, ⟨p.imJ, -p.imI⟩]
  have hg (p : ℍ[ℝ]) : ofPair (g p) = p := by ext <;> simp [hr, hi, hj, hk, g]
  let Φ : (Fin 2 → ℂ) ≃ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun z => ofPair z * q
      map_add' := fun z w => by
        rw [← add_mul]
        congr 1
        ext <;> simp [hr, hi, hj, hk, add_comm]
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← smul_mul_assoc]
        congr 1
        ext <;> simp [hr, hi, hj, hk]
      invFun := fun p => g (p * star q)
      left_inv := fun z => by
        change g (ofPair z * q * star q) = z
        rw [mul_assoc, hq1, mul_one]
        funext i
        fin_cases i <;> simp [g, hr, hi, hj, hk]
      right_inv := fun p => by
        change ofPair (g (p * star q)) * q = p
        rw [hg, mul_assoc, hq2, mul_one] }
  have h₁ (c : ℂ) (z : Fin 2 → ℂ) : Φ (c • z) = spinorSMul n c (Φ z) := by
    change ofPair (c • z) * q = ofPair z * q * ((c.re : ℍ[ℝ]) - c.im • imQ n)
    have : q * ((c.re : ℍ[ℝ]) - c.im • imQ n) = ((c.re : ℍ[ℝ]) - c.im • imQ ![0, 0, 1]) * q := by
      rw [mul_sub, sub_mul, mul_smul_comm, hn', smul_mul_assoc, Quaternion.coe_commutes]
    rw [mul_assoc, this, ← mul_assoc]
    congr 1
    ext <;> simp [hr, hi, hj, hk, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have h₂ (z w : Fin 2 → ℂ) : spinorInner n (Φ z) (Φ w) = z ⬝ᵥ star w := by
    have h (z w : Fin 2 → ℂ) : (Φ z * star (Φ w)).re = (z ⬝ᵥ star w).re := by
      change (ofPair z * q * star (ofPair w * q)).re = _
      rw [StarMul.star_mul, mul_assoc, ← mul_assoc q, hq1, one_mul]
      simp [hr, hi, hj, hk, dotProduct, Fin.sum_univ_two]
      ring
    refine Complex.ext (h z w) ?_
    change (Φ z * star (spinorSMul n Complex.I (Φ w))).re = _
    rw [← h₁, h]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have h₃ (v : Fin 3 → ℝ) (z : Fin 2 → ℂ) :
      clifford v (Φ z) = Φ (-Complex.I • ((∑ k, (v k : ℂ) • SpincFrame.pauli k) *ᵥ z)) := by
    change imQ v * (ofPair z * q) = ofPair _ * q
    rw [← mul_assoc]
    congr 1
    ext <;> simp [hr, hi, hj, hk, SpincFrame.pauli, imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  refine ⟨Φ, h₁, h₂, h₃, fun z v => ?_⟩
  rw [quadratic, h₃, h₂, smul_dotProduct, smul_eq_mul]
  ring

end Checks.SpinorPlane

import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsTensorContraction
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The integral of polynomial forms over the interval

Over a `ℚ`-algebra a polynomial form on `Δ¹` has an integral, which vanishes outside degree one
and takes the differential of a form to the difference of its values at the two ends.

## Main definitions

* `DerivedGeometry.PolynomialForm.intervalIntegral`: the integral.

## Main results

* `DerivedGeometry.PolynomialForm.intervalIntegral_d`: the fundamental theorem of calculus.
-/

universe u

open MvPolynomial

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k]

/-- Every form on the interval is a polynomial plus a one-form. -/
theorem exists_eq_algebraMap_add_ι (w : PolynomialForm k 1) :
    ∃ (p : MvPolynomial (Fin 1) k) (v : Fin 1 → MvPolynomial (Fin 1) k),
      w = algebraMap _ (PolynomialForm k 1) p + ExteriorAlgebra.ι _ v := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap p => exact ⟨p, 0, by simp⟩
  | ι v => exact ⟨0, v, by simp⟩
  | add a b ha hb =>
    obtain ⟨p, v, rfl⟩ := ha
    obtain ⟨q, v', rfl⟩ := hb
    exact ⟨p + q, v + v', by simp only [map_add]; abel⟩
  | mul a b ha hb =>
    obtain ⟨p, v, rfl⟩ := ha
    obtain ⟨q, v', rfl⟩ := hb
    refine ⟨p * q, p • v' + q • v, ?_⟩
    rw [add_mul, mul_add, mul_add, map_mul, map_add, map_smul, map_smul,
      show ExteriorAlgebra.ι (MvPolynomial (Fin 1) k) v * ExteriorAlgebra.ι _ v' = 0 from ?_,
      add_zero, ← Algebra.commutes q (ExteriorAlgebra.ι _ v), ← Algebra.smul_def,
      ← Algebra.smul_def]
    · abel
    · have hv : ∀ x : Fin 1 → MvPolynomial (Fin 1) k, x = x 0 • Pi.single 0 1 := fun x => by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
      rw [hv v, hv v', map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
        smul_zero]

variable [Algebra ℚ k]

/-- The linear map that takes `tⁿ` to `1 / n`. -/
noncomputable def divExponent : MvPolynomial (Fin 1) k →ₗ[k] k :=
  (MvPolynomial.basisMonomials (Fin 1) k).constr k fun e => algebraMap ℚ k ((e 0 : ℚ)⁻¹)

theorem divExponent_monomial (e : Fin 1 →₀ ℕ) (a : k) :
    divExponent (monomial e a) = a * algebraMap ℚ k ((e 0 : ℚ)⁻¹) := by
  have h : monomial e a = a • MvPolynomial.basisMonomials (Fin 1) k e := by simp [smul_monomial]
  rw [h, map_smul, divExponent, Module.Basis.constr_basis, smul_eq_mul]

/-- The integral of a form over the interval, zero on functions. -/
noncomputable def intervalIntegral : PolynomialForm k 1 →ₗ[k] k :=
  divExponent ∘ₗ
    ((ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 1) k)
      (M := Fin 1 → MvPolynomial (Fin 1) k)).restrictScalars k).toLinearMap ∘ₗ contraction 0

theorem intervalIntegral_ι (v : Fin 1 → MvPolynomial (Fin 1) k) :
    intervalIntegral (ExteriorAlgebra.ι _ v : PolynomialForm k 1) = divExponent (v 0 * X 0) := by
  show divExponent (ExteriorAlgebra.algebraMapInv (contraction 0
    (ExteriorAlgebra.ι _ v : PolynomialForm k 1))) = _
  rw [contraction_ι, ExteriorAlgebra.algebraMap_leftInverse _ (eulerField 0 v), eulerField_apply]
  simp [centred]

theorem intervalIntegral_algebraMap (p : MvPolynomial (Fin 1) k) :
    intervalIntegral (algebraMap _ (PolynomialForm k 1) p) = 0 := by
  show divExponent (ExteriorAlgebra.algebraMapInv (contraction 0
    (algebraMap _ (PolynomialForm k 1) p))) = _
  rw [contraction_algebraMap, map_zero, map_zero]

/-- The integral vanishes outside degree one. -/
theorem intervalIntegral_of_deg {a : ℤ} (ha : a ≠ -1) {w : PolynomialForm k 1}
    (hw : w ∈ deg k 1 a) : intervalIntegral w = 0 := by
  rcases mem_deg_iff.1 hw with rfl | ⟨i, hi, hform⟩
  · exact map_zero _
  match i, hi with
  | 0, _ =>
    change w ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
      (M := Fin 1 → MvPolynomial (Fin 1) k)) ^ 0 at hform
    rw [pow_zero] at hform
    obtain ⟨p, rfl⟩ := Submodule.mem_one.1 hform
    exact intervalIntegral_algebraMap p
  | 1, hi => exact absurd (by simpa using hi) ha
  | i + 2, _ =>
    have h0 : LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
        (M := Fin 1 → MvPolynomial (Fin 1) k)) ^ (i + 2) ≤ ⊥ := by
      rw [pow_succ, Submodule.mul_le]
      rintro x hx _ ⟨v, rfl⟩
      have hx' : x ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
          (M := Fin 1 → MvPolynomial (Fin 1) k)) ^ i *
            LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
              (M := Fin 1 → MvPolynomial (Fin 1) k)) := by rwa [← pow_succ]
      clear hx
      induction hx' using Submodule.mul_induction_on' with
      | mem_mul_mem y _ z hz =>
        obtain ⟨v', rfl⟩ := hz
        have hv : ∀ x : Fin 1 → MvPolynomial (Fin 1) k, x = x 0 • Pi.single 0 1 := fun x => by
          funext i
          obtain rfl : i = 0 := Subsingleton.elim _ _
          simp
        rw [mul_assoc, hv v, hv v', map_smul, map_smul, smul_mul_smul_comm,
          ExteriorAlgebra.ι_sq_zero, smul_zero, mul_zero]
        exact zero_mem _
      | add y _ z _ hy hz =>
        rw [add_mul]
        exact add_mem hy hz
    rw [show w = 0 from (Submodule.mem_bot _).1 (h0 hform), map_zero]

/-- **Fundamental theorem of calculus.** -/
theorem intervalIntegral_d (w : PolynomialForm k 1) :
    intervalIntegral (d w) = vertexValue 1 w - vertexValue 0 w := by
  obtain ⟨p, v, rfl⟩ := exists_eq_algebraMap_add_ι w
  have hv : ∀ i : Fin 2,
      vertexValue i (ExteriorAlgebra.ι _ v : PolynomialForm k 1) = 0 := fun i => by
    simp [vertexValue, ExteriorAlgebra.algebraMapInv]
  have hdv : intervalIntegral (d (ExteriorAlgebra.ι _ v : PolynomialForm k 1)) = 0 := by
    have hdeg : (ExteriorAlgebra.ι _ v : PolynomialForm k 1) ∈ form k 1 1 := by
      show ExteriorAlgebra.ι _ v ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
        (M := Fin 1 → MvPolynomial (Fin 1) k)) ^ 1
      rw [pow_one]
      exact ⟨v, rfl⟩
    exact intervalIntegral_of_deg (a := -((2 : ℕ) : ℤ)) (by decide)
      (by rw [deg_neg]; exact d_form hdeg)
  rw [map_add, map_add, hdv, add_zero, map_add, map_add, hv, hv, add_zero, add_zero,
    d_algebraMap, intervalIntegral_ι]
  have hval : ∀ i : Fin 2, vertexValue i (algebraMap _ (PolynomialForm k 1) p) =
      MvPolynomial.aeval (fun j : Fin 1 => if j.succ = i then (1 : k) else 0) p := fun i => by
    simp [vertexValue]
  rw [hval, hval, gradient_apply]
  clear hval
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, map_add, map_add, map_add, hp, hq]
    abel
  | monomial e a =>
    have he : e = Finsupp.single 0 (e 0) := by
      refine Finsupp.ext fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp
    obtain ⟨n, rfl⟩ : ∃ n, e = Finsupp.single 0 n := ⟨_, he⟩
    rw [pderiv_monomial, Finsupp.single_eq_same, aeval_monomial, aeval_monomial]
    rcases n with _ | n
    · simp
    · rw [← Finsupp.single_tsub, Nat.add_sub_cancel, X, monomial_mul, mul_one,
        ← Finsupp.single_add, divExponent_monomial, Finsupp.single_eq_same, mul_assoc,
        show ((n + 1 : ℕ) : k) = algebraMap ℚ k ((n + 1 : ℕ) : ℚ) from (map_natCast _ _).symm,
        ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), map_one, mul_one]
      simp [-Finsupp.single_add]

end DerivedGeometry.PolynomialForm

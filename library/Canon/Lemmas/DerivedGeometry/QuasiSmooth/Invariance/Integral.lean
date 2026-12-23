import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsTensorContraction
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Integrals of one-forms on the interval

Over a `ℚ`-algebra `t ^ n dt` has integral `1 / (n + 1)`; forms of the other degrees have
integral zero, and the integral of a differential is the difference of the end values.

* `DerivedGeometry.PolynomialForm.integral`: the integral;
* `DerivedGeometry.PolynomialForm.integral_d`: the fundamental theorem;
* `DerivedGeometry.PolynomialForm.integral_of_mem`: the other degrees.
-/

universe u

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k]

/-- The coefficient of `dt` in a form on the interval. -/
noncomputable def dtCoefficient : PolynomialForm k 1 →ₗ[k] MvPolynomial (Fin 1) k :=
  (ExteriorAlgebra.algebraMapInv.toLinearMap.comp
    (CliffordAlgebra.contractLeft
      (LinearMap.proj 0 : (Fin 1 → MvPolynomial (Fin 1) k) →ₗ[MvPolynomial (Fin 1) k]
        MvPolynomial (Fin 1) k))).restrictScalars k

theorem dtCoefficient_algebraMap (p : MvPolynomial (Fin 1) k) :
    dtCoefficient (algebraMap _ (PolynomialForm k 1) p) = 0 := by
  simp [dtCoefficient, CliffordAlgebra.contractLeft_algebraMap]

theorem dtCoefficient_ι_mul (v : Fin 1 → MvPolynomial (Fin 1) k) (y : PolynomialForm k 1) :
    dtCoefficient (ExteriorAlgebra.ι _ v * y) = v 0 * ExteriorAlgebra.algebraMapInv y := by
  show ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft _
    (CliffordAlgebra.ι _ v * y)) = _
  rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_mul, map_smul]
  simp [ExteriorAlgebra.algebraMapInv]

theorem dtCoefficient_ι (v : Fin 1 → MvPolynomial (Fin 1) k) :
    dtCoefficient (ExteriorAlgebra.ι _ v) = v 0 := by
  have h := dtCoefficient_ι_mul v 1
  rwa [mul_one, map_one, mul_one] at h

/-- The coefficient of a differential is the derivative of the value. -/
theorem dtCoefficient_d (w : PolynomialForm k 1) :
    dtCoefficient (d w) = MvPolynomial.pderiv 0 (ExteriorAlgebra.algebraMapInv w) := by
  have hd : ∀ v : Fin 1 → MvPolynomial (Fin 1) k,
      d (CliffordAlgebra.ι _ v : PolynomialForm k 1) = 0 := fun v => by
    show d (ExteriorAlgebra.ι _ v) = 0
    rw [ι_eq_sum, Fintype.sum_unique, d_mul, d_dt, mul_zero, add_zero, d_algebraMap, ι_eq_sum,
      Fintype.sum_unique, mul_assoc]
    simp [dt]
  have hinv : ∀ y : PolynomialForm k 1, ExteriorAlgebra.algebraMapInv (d y) = 0 := fun y => by
    induction y using induction' with
    | hmap q => simp [d_algebraMap, ExteriorAlgebra.algebraMapInv]
    | hdt i => simp [d_dt]
    | hmul a b ha hb => simp [d_mul, ha, hb]
    | hadd a b ha hb => simp [ha, hb]
  induction w using CliffordAlgebra.left_induction with
  | algebraMap p =>
    simp [d_algebraMap, dtCoefficient_ι, gradient_apply, ExteriorAlgebra.algebraMapInv]
  | add a b ha hb => simp [ha, hb]
  | ι_mul x v _ =>
    rw [d_mul, hd, zero_mul, zero_add, parity, CliffordAlgebra.involute_ι, neg_mul, map_neg]
    show -dtCoefficient (ExteriorAlgebra.ι _ v * d x) = _
    rw [dtCoefficient_ι_mul, hinv, map_mul]
    simp [ExteriorAlgebra.algebraMapInv]

variable [Algebra ℚ k]

/-- The integral over the interval of a polynomial. -/
noncomputable def polynomialIntegral : MvPolynomial (Fin 1) k →ₗ[k] k :=
  (MvPolynomial.basisMonomials (Fin 1) k).constr k fun n => algebraMap ℚ k (1 / ((n 0 : ℚ) + 1))

theorem polynomialIntegral_monomial (n : Fin 1 →₀ ℕ) (c : k) :
    polynomialIntegral (MvPolynomial.monomial n c) = c * algebraMap ℚ k (1 / ((n 0 : ℚ) + 1)) := by
  rw [← mul_one c, ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul]
  congr 1
  · simp
  · exact (MvPolynomial.basisMonomials (Fin 1) k).constr_basis k _ n

/-- The fundamental theorem for polynomials. -/
theorem polynomialIntegral_pderiv (p : MvPolynomial (Fin 1) k) :
    polynomialIntegral (MvPolynomial.pderiv 0 p) =
      MvPolynomial.aeval (fun _ => (1 : k)) p - MvPolynomial.aeval (fun _ => (0 : k)) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]; abel
  | monomial n c =>
    rw [MvPolynomial.pderiv_monomial, polynomialIntegral_monomial, MvPolynomial.aeval_monomial,
      MvPolynomial.aeval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_one, Fin.prod_univ_one, one_pow, mul_one, Algebra.algebraMap_self_apply]
    rcases hn : n 0 with _ | l
    · simp
    · rw [Finsupp.tsub_apply, hn, Finsupp.single_eq_same, Nat.add_sub_cancel, zero_pow
        (Nat.succ_ne_zero l), mul_zero, sub_zero, mul_assoc,
        show ((l + 1 : ℕ) : k) = algebraMap ℚ k ((l : ℚ) + 1) by simp, ← map_mul,
        mul_one_div, div_self (by positivity), map_one, mul_one]

/-- The integral over the interval. -/
noncomputable def integral : PolynomialForm k 1 →ₗ[k] k :=
  polynomialIntegral.comp dtCoefficient

/-- The integral of a differential is the difference of the end values. -/
theorem integral_d (w : PolynomialForm k 1) :
    integral (d w) = vertexValue 1 w - vertexValue 0 w := by
  rw [integral, LinearMap.comp_apply, dtCoefficient_d, polynomialIntegral_pderiv]
  rw [show (fun _ : Fin 1 => (1 : k)) = fun i => if i.succ = (1 : Fin 2) then 1 else 0 from
    funext fun i => by rw [Subsingleton.elim i 0]; rfl]
  simp [vertexValue]

/-- Forms of degree other than one have integral zero. -/
theorem integral_of_mem {a : ℤ} (ha : a ≠ -1) {w : PolynomialForm k 1} (hw : w ∈ deg k 1 a) :
    integral w = 0 := by
  rcases mem_deg_iff.1 hw with rfl | ⟨i, rfl, hw'⟩
  · exact map_zero _
  rw [integral, LinearMap.comp_apply]
  suffices dtCoefficient w = 0 by rw [this, map_zero]
  rcases i with _ | _ | l
  · change w ∈ (LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
      (M := Fin 1 → MvPolynomial (Fin 1) k))) ^ 0 at hw'
    rw [pow_zero] at hw'
    obtain ⟨p, rfl⟩ := Submodule.mem_one.1 hw'
    exact dtCoefficient_algebraMap p
  · omega
  · have hle : (LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
        (M := Fin 1 → MvPolynomial (Fin 1) k))) ^ (l + 1 + 1) ≤
        LinearMap.ker (ExteriorAlgebra.algebraMapInv.toLinearMap.comp
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (MvPolynomial (Fin 1) k)
            (Fin 1 → MvPolynomial (Fin 1) k))) (LinearMap.proj 0))) := by
      rw [pow_succ', Submodule.mul_le]
      rintro _ ⟨v, rfl⟩ q hq
      show dtCoefficient (ExteriorAlgebra.ι _ v * q) = 0
      have hle' : (LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
          (M := Fin 1 → MvPolynomial (Fin 1) k))) ^ (l + 1) ≤
            LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 1) k)
              (M := Fin 1 → MvPolynomial (Fin 1) k)).toLinearMap := by
        rw [pow_succ, Submodule.mul_le]
        rintro p - q ⟨v, rfl⟩
        simp [ExteriorAlgebra.algebraMapInv]
      rw [dtCoefficient_ι_mul, show ExteriorAlgebra.algebraMapInv q = 0 from hle' hq, mul_zero]
    exact hle hw'

end DerivedGeometry.PolynomialForm

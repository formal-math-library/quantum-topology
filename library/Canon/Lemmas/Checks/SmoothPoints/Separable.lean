/-
The minimal polynomial of a function on an irreducible algebraic set over an affine space.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integral

/-!
# The minimal polynomial of a function over an affine space

Let the irreducible algebraic set of the prime ideal `P` be finite over the affine space with the
coordinates `Y i`.  The minimal polynomial of a polynomial `H` over the functions on the affine
space gives an element of `P`; its roots over a point are values of `H` at the points above, and
outside of a hypersurface it has no multiple roots.

## Main results

* `Checks.SmoothPoints.exists_monic_separable`.
-/

open MvPolynomial FurtherTheory

namespace Checks.SmoothPoints

/-- An irreducible monic polynomial and its derivative generate an ideal that contains a constant
other than zero. -/
theorem exists_mul_add_mul_derivative_eq {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CharZero A] {m : Polynomial A} (hm : m.Monic) (hirr : Irreducible m) :
    ∃ (c : A) (a b : Polynomial A), c ≠ 0 ∧ a * m + b * m.derivative = Polynomial.C c := by
  let K := FractionRing A
  have hK : Irreducible (m.map (algebraMap A K)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.1 hirr
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  obtain ⟨a, b, hab⟩ := hK.separable
  obtain ⟨s, hs, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a
  obtain ⟨t, ht, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b
  set a₀ := IsLocalization.integerNormalization (nonZeroDivisors A) a
  set b₀ := IsLocalization.integerNormalization (nonZeroDivisors A) b
  refine ⟨s * t, Polynomial.C t * a₀, Polynomial.C s * b₀, nonZeroDivisors.ne_zero (mul_mem hs ht),
    Polynomial.map_injective _ (IsFractionRing.injective A K) ?_⟩
  rw [Polynomial.derivative_map] at hab
  have h := congrArg (fun p => Polynomial.C (algebraMap A K (s * t)) * p) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, Algebra.smul_def,
    Polynomial.algebraMap_apply, map_mul, mul_one] at h ⊢
  rw [← h]
  ring

/-- An irreducible monic polynomial has no multiple roots for the values of the parameters outside
of a hypersurface. -/
theorem exists_ne_zero_separable {d : ℕ} {m : Polynomial (MvPolynomial (Fin d) ℂ)} (hm : m.Monic)
    (hirr : Irreducible m) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧ ∀ y, eval y c ≠ 0 → (m.map (eval y)).Separable := by
  obtain ⟨c, a, b, hc, key⟩ := exists_mul_add_mul_derivative_eq hm hirr
  refine ⟨c, hc, fun y hy => ⟨Polynomial.C (eval y c)⁻¹ * a.map (eval y),
    Polynomial.C (eval y c)⁻¹ * b.map (eval y), ?_⟩⟩
  have h := congrArg (Polynomial.map (eval y)) key
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at h
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ hy, Polynomial.C_1]

variable {σ : Type*} [Finite σ] {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime] {d : ℕ}
  {φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P}

/-- **The minimal polynomial of a function over an affine space.** -/
theorem exists_monic_separable (hinj : Function.Injective φ) (hint : φ.IsIntegral)
    {Y : Fin d → MvPolynomial σ ℂ} (hY : ∀ i, Ideal.Quotient.mk P (Y i) = φ (X i))
    (H : MvPolynomial σ ℂ) :
    ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧
      (∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧ ∀ y, eval y c ≠ 0 → (m.map (eval y)).Separable) ∧
      m.eval₂ (aeval Y : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom H ∈ P ∧
      ∀ y t, (m.map (eval y)).IsRoot t → ∃ x, (∀ p ∈ P, eval x p = 0) ∧
        (fun i => eval x (Y i)) = y ∧ eval x H = t := by
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ P) := φ.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hH : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P H) := hint _
  have hφ : (Ideal.Quotient.mk P).comp
      (aeval Y : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom = φ.toRingHom :=
    MvPolynomial.ringHom_ext (fun z => by simp; rfl) fun i => by simpa using hY i
  have hmk : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Ideal.Quotient.mk P
      (q.eval₂ (aeval Y : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom H) =
        Polynomial.aeval (Ideal.Quotient.mk P H) q := fun q => by
    rw [Polynomial.hom_eval₂, hφ]
    rfl
  obtain ⟨m₁, -, -, hval, hlift⟩ := exists_monic_isRoot hinj hint hY H
  have hm₁ : Polynomial.aeval (Ideal.Quotient.mk P H) m₁ = 0 := by
    rw [← hmk, Ideal.Quotient.eq_zero_iff_mem, ← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
      mem_vanishingIdeal_iff]
    intro x hx
    have h := hval x fun p hp => by simpa [aeval_eq_eval] using mem_zeroLocus_iff.1 hx p hp
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at h
    rw [aeval_eq_eval, Polynomial.hom_eval₂, ← h]
    congr 1
    exact MvPolynomial.ringHom_ext (fun z => by simp) fun i => by simp
  refine ⟨minpoly _ (Ideal.Quotient.mk P H), minpoly.monic hH,
    exists_ne_zero_separable (minpoly.monic hH) (minpoly.irreducible hH), ?_, fun y t ht => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, minpoly.aeval]
  · obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hH hm₁
    refine hlift y t ?_
    rw [Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, ht.eq_zero, zero_mul]

end Checks.SmoothPoints

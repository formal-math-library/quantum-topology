/-
Integrals of Chern characters of the Hodge bundle.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Integral
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Chern characters from Chern classes

By Newton's identities the power sums of the Chern roots are polynomials in the Chern classes.

## Main results

* `GromovWitten.aeval_chernCharacterPolynomial`: the values of the polynomials for `ch_{2j+1}`.
* `GromovWitten.aeval_esymm_chernCharacterPolynomial`: the same with Mathlib's symmetric polynomials.
* `GromovWitten.hodgeCharIntegral_eq_integral`: the numbers `hodgeCharIntegral` are the integrals.
-/

open Finset FurtherTheory MvPolynomial StableMappingClass.Moduli StableNodalCurve

noncomputable section

namespace GromovWitten

section Newton

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Newton's identities**: if `∑ p_m t^m` is the logarithmic derivative of `∑ c_i t^i`, the
polynomial for `ch_{2j+1}` takes the value `p_{2j} / (2j+1)!` at the classes `c_i`. -/
theorem aeval_chernCharacterPolynomial {c p : ℕ → A} (hc : c 0 = 1)
    (h : ∀ m : ℕ, (m + 1) * c (m + 1) = ∑ x ∈ HasAntidiagonal.antidiagonal m, p x.1 * c x.2) (j : ℕ) :
    aeval c (chernCharacterPolynomial j) = algebraMap ℚ A (1 / (2 * j + 1).factorial) * p (2 * j) := by
  set e : PowerSeries (MvPolynomial ℕ ℚ) := .mk fun i => if i = 0 then 1 else X i with he
  set φ : MvPolynomial ℕ ℚ →+* A := (aeval c).toRingHom
  have hφ : ∀ i, φ (PowerSeries.coeff i e) = c i := fun i => by
    rw [he, PowerSeries.coeff_mk]
    split_ifs with hi
    · rw [map_one, hi, hc]
    · exact aeval_X c i
  have hd : PowerSeries.map φ (PowerSeries.derivative _ e) = .mk p * PowerSeries.map φ e := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, hφ, PowerSeries.coeff_mul,
      map_add, map_natCast, map_one, mul_comm, h]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, hφ]
  have he1 : e * e.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit e 1 (by simp [he])
  rw [chernCharacterPolynomial, map_mul, aeval_C]
  refine congrArg _ ((PowerSeries.coeff_map φ (2 * j) _).symm.trans ?_)
  rw [map_mul, hd, mul_assoc, ← map_mul, he1, map_one, mul_one, PowerSeries.coeff_mk]

/-- **Agreement with Mathlib**: for the elementary symmetric polynomials of the Chern roots, the
polynomial for `ch_{2j+1}` is the power sum over `(2j+1)!`. -/
theorem aeval_esymm_chernCharacterPolynomial (σ : Type*) [Fintype σ] (j : ℕ) :
    aeval (esymm σ ℚ) (chernCharacterPolynomial j) =
      C (1 / (2 * j + 1).factorial : ℚ) * psum σ ℚ (2 * j + 1) := by
  rw [aeval_chernCharacterPolynomial (p := fun m => (-1) ^ m * psum σ ℚ (m + 1)) (esymm_zero σ ℚ)
    fun m => ?_, pow_mul, neg_one_sq, one_pow, one_mul, algebraMap_eq]
  rw [← Nat.cast_add_one, mul_esymm_eq_sum, mul_sum]
  refine (sum_nbij' (fun x => (x.2, x.1 + 1)) (fun a => (a.2 - 1, a.1)) (fun x hx => ?_)
    (fun a ha => ?_) (fun _ _ => rfl) (fun a ha => ?_) fun x hx => ?_).symm
  · rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal]
    omega
  · rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
    rw [HasAntidiagonal.mem_antidiagonal]
    omega
  · rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
    exact Prod.ext rfl (by simp only; omega)
  · obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hx
    have hs : (-1 : MvPolynomial σ ℚ) ^ (x.1 + x.2 + 1 + 1 + x.2) = (-1) ^ x.1 := by
      rw [show x.1 + x.2 + 1 + 1 + x.2 = x.1 + (x.2 + 1 + (x.2 + 1)) by ring, pow_add,
        Even.neg_one_pow ⟨x.2 + 1, rfl⟩, mul_one]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, hs]
    ring

end Newton

variable {g n : ℕ}

/-- The power sums that Newton's identities give for even classes are even. -/
theorem mem_evenRing_of_newton {X : Type 1} [TopologicalSpace X] {c : ℕ → evenRing X}
    {s : ℕ → ComplexCohomology X} (h0 : c 0 = 1)
    (hs : ∀ m, ((m + 1 : ℕ) : ℂ) • (c (m + 1) : ComplexCohomology X) =
      ∑ p ∈ HasAntidiagonal.antidiagonal m, (-1 : ℂ) ^ p.1 • (s (p.1 + 1) * c p.2)) (m : ℕ) :
    s (m + 1) ∈ evenRing X := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have := hs m
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (-1 : ℂ) ^ i • (s (i + 1) * (c j : ComplexCohomology X))), sum_range_succ,
    Nat.sub_self, h0, Subalgebra.coe_one, mul_one, ← sub_eq_iff_eq_add'] at this
  have hm : s (m + 1) = (-1 : ℂ) ^ m • (-1 : ℂ) ^ m • s (m + 1) := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [hm, ← this]
  exact (evenRing X).smul_mem ((evenRing X).sub_mem ((evenRing X).smul_mem (c (m + 1)).2 _)
    (sum_mem fun i hi => (evenRing X).smul_mem ((evenRing X).mul_mem (ih i (mem_range.1 hi))
      (c (m - i)).2) _)) _

/-- **The integral of a product of Chern characters** is the integral over `M̄_{g,n}` of the classes
`ch_{2j+1} = s_{2j+1} / (2j+1)!` of the Hodge bundle, where the power sums `s_m` of the Chern roots
come from the Chern classes by Newton's identities, and of `ψ_1^{k_1} ⋯ ψ_n^{k_n}`. -/
theorem hodgeCharIntegral_eq_integral {c s : ℕ → ComplexCohomology (Moduli g n)}
    (hc : IsHodgeClasses c) (hs : ∀ m, ((m + 1 : ℕ) : ℂ) • c (m + 1) =
      ∑ p ∈ HasAntidiagonal.antidiagonal m, (-1 : ℂ) ^ p.1 • (s (p.1 + 1) * c p.2))
    (l : List ℕ) (k : Fin n → ℕ) :
    (hodgeCharIntegral g l (univ.val.map k) : ℂ) = DeligneMumford.integral g n
      ((l.map fun j => ((2 * j + 1).factorial : ℂ)⁻¹ • s (2 * j + 1)).prod *
        (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  obtain rfl : c = fun j => (hodgeClass g n j).1 := funext (eq_hodgeClass_of_isHodgeClasses hc)
  have h0 : hodgeClass g n 0 = 1 := Subtype.ext hc.2.1
  have hm := mem_evenRing_of_newton h0 hs
  let _ : Algebra ℚ (evenRing (Moduli g n)) := Algebra.compHom _ (algebraMap ℚ ℂ)
  have _ : IsScalarTower ℚ ℂ (evenRing (Moduli g n)) := .of_algebraMap_eq fun _ => rfl
  have hch := aeval_chernCharacterPolynomial h0 (p := fun m => (-1 : ℂ) ^ m • ⟨s (m + 1), hm m⟩)
    fun m => Subtype.ext ?_
  · rw [hodgeCharIntegral, ← eq_ratCast (algebraMap ℚ ℂ), map_hodgeIntegral,
      hodgeIntegral_eq_integral, aeval_map_algebraMap]
    congr 2
    rw [Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map,
      SubmonoidClass.coe_list_prod, List.map_map]
    refine congrArg _ (List.map_congr_left fun j _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, hch, pow_mul, neg_one_sq, one_pow, one_smul,
      ← Algebra.smul_def, ← algebraMap_smul ℂ, Subalgebra.coe_smul]
    simp
  · rw [← Nat.cast_add_one, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, Subalgebra.coe_smul, hs m]
    simp

end GromovWitten

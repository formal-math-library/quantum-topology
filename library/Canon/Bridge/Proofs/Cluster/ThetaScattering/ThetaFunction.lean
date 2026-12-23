import Canon.Bridge.Proofs.Cluster.ThetaScattering.Main
import Canon.Bridge.Proofs.MullerSkein.Seed

/-!
# The theta functions of a seed as sums of the quantum theta coefficients

For a seed over the integral Laurent polynomials with `Λ * B = d • (inclusion)` a theta function
of the exponent `m`, a Laurent polynomial, is the sum of the monomials with the coefficients of
the quantum theta function of `m` of any quantum scattering diagram of the seed.

## Main statements

* `Cluster.QuantumSeed.finite_support_and_eq_of_isThetaFunction`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open scoped LaurentPolynomial
open Canon.QuantumSeed (qUnit seriesExponent seriesPairing)

/-- Evaluation at the variable is the identity. -/
theorem eval₂_intCast_eq_self {v : ℤ[T;T⁻¹]ˣ} (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (p : ℤ[T;T⁻¹]) : LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) v p = p := by
  have hT : ∀ n : ℤ, ((v ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, hv, ← LaurentPolynomial.T_add]
    | pred n ih =>
      have hinv : ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [hv, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      rw [zpow_sub_one, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add, sub_eq_add_neg]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, hT]
    simp

/-- The powers of the variable in the rational functions. -/
theorem laurentHom_zpow {v : ℤ[T;T⁻¹]ˣ} (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (n : ℤ) :
    laurentHom ((v ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = ((qUnit ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  have h := map_laurentHom_pow hv 1
  rw [pow_one, Nat.cast_one, zpow_one] at h
  rw [← h, ← map_zpow]
  rfl

namespace QuantumSeed

variable {v : ℤ[T;T⁻¹]ˣ} {F : Type*} [DivisionRing F] [Algebra ℤ[T;T⁻¹] F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- A theta function of a seed is the sum of the monomials with the coefficients of the quantum
theta function, which has finitely many. -/
theorem finite_support_and_eq_of_isThetaFunction (S : QuantumSeed v F ex)
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) {d : ℕ}
    (h : IsScalarCompatible S.B S.Λ (d : ℤ)) {𝔇 : ScatteringDiagram S.B ℤ[T;T⁻¹]}
    (h𝔇 : 𝔇.IsQuantumClusterDiagram (v ^ d)) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQpos : ∀ j ∈ ex, 0 < Q j) {m : ι → ℤ} {θ : F}
    (hθ : (toOther (Equiv.refl ι) (fun _ => Iff.rfl) S).IsThetaFunction m θ) :
    (Function.support (𝔇.quantumTheta (v ^ d) Q m)).Finite ∧
      θ = ∑ᶠ a : ι → ℤ, 𝔇.quantumTheta (v ^ d) Q m a • S.M a := by
  classical
  obtain ⟨s, P, hs, hP, rfl⟩ := hθ
  set R := toOther (Equiv.refl ι) (fun _ => Iff.rfl) S with hR
  have hB : R.B = S.B := rfl
  have hΛ : R.Λ = S.Λ := rfl
  rw [hB, hΛ] at hP
  have hq : Units.map laurentHom.toMonoidHom (v ^ d) = qUnit ^ (d : ℤ) := map_laurentHom_pow hv d
  have hfin := h.finite_support_quantumTheta laurentHom_injective hq h𝔇 hP
    (fun n hn => by rw [hs n hn, map_zero]) hQ hQpos
  refine ⟨hfin, ?_⟩
  have hcoef : ∀ ν : ex →₀ ℕ, 𝔇.quantumTheta (v ^ d) Q m (m + wallExponent S.B ν) =
      ((v ^ seriesPairing S.B S.Λ ν m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * P ν := fun ν =>
    laurentHom_injective (by
      rw [h.map_quantumTheta_eq hq h𝔇 hP hQ hQpos ν, map_mul, laurentHom_zpow hv])
  rw [finsum_eq_sum_of_support_subset _ (s := s.image fun ν => m + wallExponent S.B ν) ?_,
    Finset.sum_image fun a _ b _ e => h.wallExponent_injective (add_left_cancel e)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [hcoef, R.M_mul, eval₂_intCast_eq_self hv, smul_smul, mul_comm]
    rfl
  · intro a ha
    obtain ⟨ν, rfl⟩ : ∃ ν : ex →₀ ℕ, a = m + wallExponent S.B ν := by
      by_contra! hc
      exact ha (by
        change _ • _ = (0 : F)
        rw [IsScalarCompatible.quantumTheta_eq_zero_of_forall_ne hc, zero_smul])
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by_contra fun hν => ha ?_))
    change _ • _ = (0 : F)
    rw [hcoef, hs ν hν, mul_zero, zero_smul]

end QuantumSeed

end Cluster

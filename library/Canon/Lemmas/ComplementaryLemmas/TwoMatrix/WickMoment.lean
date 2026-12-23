import Canon.Lemmas.ComplementaryLemmas.TorusState.Gaussian
import Canon.Probability.RandomMatrix.TwoMatrixModel
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Wick moments and the Gaussian functional

* `moment_X_mul_eq_sum`: integration by parts for the Gaussian functional.
* `wickMoment_eq_moment`: the Wick moment of order `k` of a polynomial is the Gaussian functional of
  its part of degree `2k`.
-/

open MvPolynomial

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix ComplementaryLemmas.Gaussian

variable {σ : Type*} [Fintype σ] {G : σ → σ → ℂ}

/-- The value of a finite sum of derivations. -/
theorem derivation_sum_apply {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : Finset ι) (D : ι → Derivation k A A) (a : A) : (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- A derivation with constant coefficients is a combination of partial derivatives. -/
theorem constDer_eq_sum (e : σ → ℂ) (p : MvPolynomial σ ℂ) :
    constDer e p = ∑ v, e v • pderiv v p := by
  classical
  have h : constDer e = ∑ v, e v • pderiv (R := ℂ) v := by
    refine MvPolynomial.derivation_ext fun m => ?_
    rw [constDer_X, derivation_sum_apply, Finset.sum_eq_single m]
    · rw [Derivation.smul_apply, pderiv_X_self, smul_eq_C_mul, mul_one]
    · intro v _ hv
      rw [Derivation.smul_apply, pderiv_X_of_ne hv.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ m) h
  rw [h, derivation_sum_apply]
  rfl

/-- **Integration by parts** for the Gaussian functional. -/
theorem moment_X_mul_eq_sum (hG : ∀ u v, G u v = G v u) (u : σ) (p : MvPolynomial σ ℂ) :
    moment hG (X u * p) = ∑ v, G u v * moment hG (pderiv v p) := by
  rw [moment_X_mul, constDer_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]

/-- The value of the Laplacian. -/
theorem laplacian_apply (G : σ → σ → ℂ) (p : MvPolynomial σ ℂ) :
    laplacian G p = ∑ u, ∑ v, G u v • pderiv u (pderiv v p) := by
  simp [laplacian, LinearMap.sum_apply]

/-- The Laplacian lowers the degree by two. -/
theorem laplacian_isHomogeneous (G : σ → σ → ℂ) {p : MvPolynomial σ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (laplacian G p).IsHomogeneous (n - 2) := by
  rw [laplacian_apply]
  refine IsHomogeneous.sum _ _ _ fun u _ => IsHomogeneous.sum _ _ _ fun v _ => ?_
  rw [smul_eq_C_mul]
  have h := (isHomogeneous_C σ (G u v)).mul ((hp.pderiv (i := v)).pderiv (i := u))
  rwa [zero_add, Nat.sub_sub] at h

/-- The Gaussian functional of the Laplacian of a homogeneous polynomial. -/
theorem moment_laplacian (hG : ∀ u v, G u v = G v u) {p : MvPolynomial σ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : moment hG (laplacian G p) = n * moment hG p := by
  have h := congrArg (moment hG) hp.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h
  rw [← h, laplacian_apply]
  simp only [moment_X_mul_eq_sum, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hG]

/-- The constant term of an iterated Laplacian of a homogeneous polynomial. -/
theorem constantCoeff_laplacian_pow (hG : ∀ u v, G u v = G v u) (k : ℕ) :
    ∀ {p : MvPolynomial σ ℂ} {n : ℕ}, p.IsHomogeneous n → constantCoeff ((laplacian G ^ k) p) =
      if n = 2 * k then (2 : ℂ) ^ k * k.factorial * moment hG p else 0 := by
  induction k with
  | zero =>
    intro p n hp
    split_ifs with h
    · rw [h, mul_zero, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      have h1 : moment hG p = coeff 0 p := by
        rw [hp, ← mul_one (C _), ← smul_eq_C_mul, map_smul, moment_one]
        simp
      rw [h1, pow_zero, Module.End.one_apply, constantCoeff_eq]
      simp
    · rw [pow_zero, Module.End.one_apply, constantCoeff_eq]
      exact hp.coeff_eq_zero (by simpa using Ne.symm h)
  | succ k ih =>
    intro p n hp
    rw [pow_succ, Module.End.mul_apply]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h0 : laplacian G p = 0 := by
        have h1 (v : σ) : ∃ c, pderiv v p = C c := by
          refine ⟨_, totalDegree_eq_zero_iff_eq_C.1
            ((totalDegree_zero_iff_isHomogeneous σ).2 ?_)⟩
          have h2 := hp.pderiv (i := v)
          rwa [show n - 1 = 0 by omega] at h2
        rw [laplacian_apply]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        obtain ⟨c, hc⟩ := h1 v
        rw [hc, pderiv_C, smul_zero]
      rw [h0, map_zero, map_zero, if_neg (by omega)]
    · rw [ih (laplacian_isHomogeneous G hp), moment_laplacian hG hp]
      by_cases h : n = 2 * (k + 1)
      · rw [if_pos (by omega), if_pos h, h, Nat.factorial_succ]
        push_cast
        ring
      · rw [if_neg (by omega), if_neg h]

/-- The Wick moment of order `k` is the Gaussian functional of the part of degree `2k`. -/
theorem wickMoment_eq_moment (hG : ∀ u v, G u v = G v u) (k : ℕ) (p : MvPolynomial σ ℂ) :
    wickMoment G k p = moment hG (homogeneousComponent (2 * k) p) := by
  have h (n : ℕ) : wickMoment G k (homogeneousComponent n p) =
      if n = 2 * k then moment hG (homogeneousComponent n p) else 0 := by
    rw [wickMoment, constantCoeff_laplacian_pow hG k (homogeneousComponent_isHomogeneous n p)]
    split_ifs with hn
    · have h1 : (2 : ℂ) ^ k * k.factorial ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.2 k.factorial_ne_zero)
      rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
    · rw [mul_zero]
  have h2 : wickMoment G k p = ∑ n ∈ Finset.range (p.totalDegree + 1),
      wickMoment G k (homogeneousComponent n p) := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    simp only [wickMoment, map_sum, Finset.mul_sum]
  rw [h2, Finset.sum_congr rfl fun n _ => h n, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hk), map_zero]

end ComplementaryLemmas.TwoMatrix

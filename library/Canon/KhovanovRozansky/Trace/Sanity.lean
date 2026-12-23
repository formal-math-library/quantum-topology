import Canon.KhovanovRozansky.Trace
import Canon.KhovanovRozansky.CohomologyRing
import Canon.Lemmas.KhovanovRozansky.CohomologyRingGrading
import Canon.Algebra.Homology.MatrixFactorization.GradedCohomology
import Mathlib.Tactic

/-!
# Tests for the trace map of `ℚ[X]/(Xⁿ)`

For `n ≥ 1` the trace map `CohomologyRing.trace n ζ` takes the class of a polynomial `p` to `ζ`
times the coefficient of `X^{n-1}` in `p`.  So it takes `X^{n-1}` to `ζ` and the other powers of
`X` to `0`, and no other linear form does; it vanishes on the homogeneous elements of
`CohomologyRing n` of degree other than `2 n - 2`; and the pairing `(a, b) ↦ ε (a b)` is
nondegenerate exactly when `ζ ≠ 0`, the source's assumption.  Carried to the Milnor ring of
`x^{n+1}` by the identification `xⁱ ↦ Xⁱ` of `CohomologyRing n` it has the same values on the
powers of `x`.  It is the trace of the older part of the library over `ℚ`.
-/

namespace KhovanovRozansky

open Polynomial

namespace CohomologyRing

/-- Value. For `n ≥ 1` the trace of the class of a polynomial is `ζ` times its coefficient of
`X^{n-1}`, whatever the degree of the polynomial. -/
theorem trace_mk {n : ℕ} (hn : 1 ≤ n) (ζ : ℚ) (p : ℚ[X]) :
    CohomologyRing.trace n ζ (AdjoinRoot.mk (Polynomial.X ^ n : ℚ[X]) p) = ζ * p.coeff (n - 1) := by
  have h : CohomologyRing.trace n ζ (AdjoinRoot.mk (Polynomial.X ^ n : ℚ[X]) p) =
      ζ * (p %ₘ Polynomial.X ^ n).coeff (n - 1) := by
    change ζ * (AdjoinRoot.modByMonicHom (monic_X_pow n) (AdjoinRoot.mk _ p)).coeff (n - 1) = _
    rw [AdjoinRoot.modByMonicHom_mk]
  rw [h]
  congr 1
  conv_rhs => rw [← modByMonic_add_div p (Polynomial.X ^ n : ℚ[X])]
  rw [coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- Value. The trace of the top power `X^{n-1}` of the generator is `ζ`. -/
theorem trace_root_pow_pred {n : ℕ} (hn : 1 ≤ n) (ζ : ℚ) :
    CohomologyRing.trace n ζ (AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ^ (n - 1)) = ζ := by
  have h := trace_mk hn ζ (Polynomial.X ^ (n - 1))
  rwa [map_pow, AdjoinRoot.mk_X, coeff_X_pow_self, mul_one] at h

/-- Degenerate case. For `n = 0`, outside the source's range, the algebra is zero and the trace
is the zero map. -/
theorem trace_zero_left (ζ : ℚ) : CohomologyRing.trace 0 ζ = 0 := by
  refine LinearMap.ext fun a => ?_
  have h1 : (1 : AdjoinRoot (Polynomial.X ^ 0 : ℚ[X])) = 0 := by
    have := root_pow_self 0
    rwa [pow_zero] at this
  rw [← mul_one a, h1, mul_zero, map_zero, map_zero]

/-- Value. The trace of every other power `Xⁱ` of the generator is `0`: of the basis elements
with `i ≤ n - 2`, and of the vanishing powers with `i ≥ n`. -/
theorem trace_root_pow_of_ne {n i : ℕ} (hi : i ≠ n - 1) (ζ : ℚ) :
    CohomologyRing.trace n ζ (AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ^ i) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [trace_zero_left, LinearMap.zero_apply]
  · have h := trace_mk hn ζ (Polynomial.X ^ i)
    rwa [map_pow, AdjoinRoot.mk_X, coeff_X_pow, if_neg (fun e => hi e.symm), mul_zero] at h

/-- Property. The values on the basis determine the trace: a linear form on `ℚ[X]/(Xⁿ)` that
takes `X^{n-1}` to `ζ` and `Xⁱ` to `0` for `i ≤ n - 2` is the trace map. -/
theorem eq_trace {n : ℕ} (hn : 1 ≤ n) (ζ : ℚ) (f : AdjoinRoot (Polynomial.X ^ n : ℚ[X]) →ₗ[ℚ] ℚ)
    (htop : f (AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ^ (n - 1)) = ζ)
    (hlow : ∀ i, i + 2 ≤ n → f (AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ^ i) = 0) :
    f = CohomologyRing.trace n ζ := by
  refine (powBasis n).ext fun i => ?_
  rw [powBasis_apply]
  by_cases hi : (i : ℕ) = n - 1
  · rw [hi, htop, trace_root_pow_pred hn]
  · rw [hlow i (by have := i.2; omega), trace_root_pow_of_ne hi]

/-- Example. For `n = 2`, the cohomology of the 2-sphere, the trace of `a + b X` is `ζ b`. -/
theorem trace_two (ζ a b : ℚ) :
    CohomologyRing.trace 2 ζ
      (AdjoinRoot.mk (Polynomial.X ^ 2 : ℚ[X]) (C a + C b * Polynomial.X)) = ζ * b := by
  rw [trace_mk (by norm_num)]
  simp

/-- Value. For `n = 3` and `ζ = 5` the trace of `2 + 3 X + 7 X² + 11 X³ = 2 + 3 X + 7 X²` is
`35`. -/
theorem trace_three_five :
    CohomologyRing.trace 3 5 (AdjoinRoot.mk (Polynomial.X ^ 3 : ℚ[X])
      (C 2 + C 3 * Polynomial.X + C 7 * Polynomial.X ^ 2 + C 11 * Polynomial.X ^ 3)) = 35 := by
  rw [trace_mk (by norm_num)]
  simp
  norm_num

/-- Value. For `n = 1` the algebra is `ℚ` and the trace of the unit is `ζ`. -/
theorem trace_one_one (ζ : ℚ) : CohomologyRing.trace 1 ζ 1 = ζ := by
  have h := trace_root_pow_pred (le_refl 1) ζ
  rwa [Nat.sub_self, pow_zero] at h

/-- Non-example. For `n ≥ 2` the trace of the unit is `0`, so a linear form that does not vanish
at the unit, such as the constant term, is not a trace map, whatever `ζ` is. -/
theorem ne_trace_of_apply_one_ne_zero {n : ℕ} (hn : 2 ≤ n) (ζ : ℚ)
    (f : AdjoinRoot (Polynomial.X ^ n : ℚ[X]) →ₗ[ℚ] ℚ) (hf : f 1 ≠ 0) :
    f ≠ CohomologyRing.trace n ζ := by
  rintro rfl
  have h := trace_root_pow_of_ne (n := n) (i := 0) (by omega) ζ
  rw [pow_zero] at h
  exact hf h

/-- Property. The trace is homogeneous of degree `2 - 2 n` for the grading of `CohomologyRing n`:
it vanishes on the part of degree `d` of the algebra unless `d = 2 n - 2`. -/
theorem trace_eq_zero_of_mem {n : ℕ} {d : ℤ} (hd : d ≠ 2 * (n : ℤ) - 2) (ζ : ℚ)
    {a : AdjoinRoot (Polynomial.X ^ n : ℚ[X])} (ha : a ∈ (CohomologyRing n).2.1.1 d) :
    CohomologyRing.trace n ζ a = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [trace_zero_left, LinearMap.zero_apply]
  · rcases eq_smul_X_pow_or_eq_zero ha with ⟨c, i, hi, rfl⟩ | rfl
    · have hne : i ≠ n - 1 := by
        rintro rfl
        exact hd (by rw [← hi]; push_cast [Nat.cast_sub hn]; ring)
      rw [map_smul, CohomologyRing.X, trace_root_pow_of_ne hne, smul_zero]
    · exact map_zero _

/-- Property. With the source's assumption `ζ ≠ 0` the pairing `(a, b) ↦ ε (a b)` is
nondegenerate, the Frobenius property of the algebra, and with `ζ = 0` it is not: the assumption
is what makes the trace a Frobenius form. -/
theorem forall_exists_trace_mul_ne_zero_iff {n : ℕ} (hn : 1 ≤ n) (ζ : ℚ) :
    (∀ a : AdjoinRoot (Polynomial.X ^ n : ℚ[X]), a ≠ 0 →
      ∃ b, CohomologyRing.trace n ζ (a * b) ≠ 0) ↔ ζ ≠ 0 := by
  constructor
  · rintro h rfl
    have h1 : AdjoinRoot.mk (Polynomial.X ^ n : ℚ[X]) 1 ≠ 0 := by
      intro h0
      have hdvd : (Polynomial.X ^ n : ℚ[X]) ∣ 1 := AdjoinRoot.mk_eq_zero.1 h0
      have hdeg := natDegree_le_of_dvd hdvd one_ne_zero
      rw [natDegree_X_pow, natDegree_one] at hdeg
      omega
    obtain ⟨b, hb⟩ := h _ h1
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [← map_mul, trace_mk hn, zero_mul] at hb
    exact hb rfl
  · intro hζ a ha
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    have hp : ¬ (Polynomial.X ^ n : ℚ[X]) ∣ p := fun hdvd => ha (AdjoinRoot.mk_eq_zero.2 hdvd)
    rw [X_pow_dvd_iff] at hp
    push Not at hp
    obtain ⟨d, hdn, hd⟩ := hp
    refine ⟨AdjoinRoot.mk _ (Polynomial.X ^ (n - 1 - d)), ?_⟩
    rw [← map_mul, trace_mk hn, coeff_mul_X_pow', if_pos (by omega),
      show n - 1 - (n - 1 - d) = d by omega]
    exact mul_ne_zero hζ hd

/-- Value. The identification of the Milnor ring of `x^{n+1}` with `ℚ[X]/(Xⁿ)`, the last
component of `CohomologyRing n`, carries the trace to the linear form with value `ζ` at `x^{n-1}`
and `0` at the other powers of `x`. -/
theorem trace_milnor_root_pow {n : ℕ} (hn : 1 ≤ n) (ζ : ℚ) (i : ℕ) :
    CohomologyRing.trace n ζ ((CohomologyRing n).2.2.2.2.1
      (AdjoinRoot.root (derivative (Polynomial.X ^ (n + 1) : ℚ[X])) ^ i)) =
      if i = n - 1 then ζ else 0 := by
  rw [map_pow, (CohomologyRing n).2.2.2.2.2.1]
  split_ifs with h
  · rw [h, trace_root_pow_pred hn]
  · exact trace_root_pow_of_ne h ζ

/-- Link. The trace map is the trace of the older part of the library over `ℚ`, for the same non-zero
`ζ`. -/
theorem trace_eq_traceMap (n : ℕ) (ζ : ℚˣ) : CohomologyRing.trace n (ζ : ℚ) = traceMap ℚ n ζ := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rfl

end CohomologyRing

end KhovanovRozansky

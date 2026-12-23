import Canon.Algebra.Vertex.FreeBoson.Gaussian
import Canon.Lemmas.ComplementaryLemmas.FreeBoson.PolynomialModes
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Trace

open Complex MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FreeBoson

private lemma lie_smul_end {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ)
    (A B : Module.End ℂ V) : ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma smul_lie_end {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ)
    (A B : Module.End ℂ V) : ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private abbrev P : Type := MvPolynomial (Option ℕ) ℂ

noncomputable def chiralBosonPolynomial : ChiralBoson (MvPolynomial (Option ℕ) ℂ) where
  q := LinearMap.mulLeft ℂ (X none)
  a := ComplementaryLemmas.polynomialMode
  lie_a_zero_q := (ComplementaryLemmas.lie_polynomialMode_mulLeft 0).trans (if_pos rfl)
  lie_a_q := fun n hn => (ComplementaryLemmas.lie_polynomialMode_mulLeft n).trans (if_neg hn)
  lie_a_a := ComplementaryLemmas.lie_polynomialMode
  eventually_a_eq_zero := ComplementaryLemmas.eventually_polynomialMode_eq_zero

theorem exists_chiralBoson_polynomial :
    ∃ φ : ChiralBoson P, φ.q = LinearMap.mulLeft ℂ (X none) ∧
      φ.a 0 = (pderiv none : Derivation ℂ P P).toLinearMap :=
  ⟨chiralBosonPolynomial, rfl, rfl⟩

theorem chiralBosonPolynomial_lie_apply_one :
    ⁅chiralBosonPolynomial.a 0, chiralBosonPolynomial.q⁆ (1 : P) = 1 ∧ (1 : P) ≠ 0 := by
  rw [chiralBosonPolynomial.lie_a_zero_q]
  exact ⟨rfl, one_ne_zero⟩

theorem nonempty_chiralBoson_punit : Nonempty (ChiralBoson PUnit) :=
  ⟨⟨0, fun _ => 0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ => ⟨0, fun _ _ => Subsingleton.elim _ _⟩⟩⟩

theorem not_nonempty_chiralBoson_complex : ¬ Nonempty (ChiralBoson ℂ) := by
  rintro ⟨b⟩
  have h := congrArg (LinearMap.trace ℂ ℂ) b.lie_a_zero_q
  rw [Ring.lie_def, map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at h
  simp at h

theorem ChiralBoson.derivative_laurentPart {V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ : ChiralBoson V) (k : ℤ) :
    (k : ℂ) • HVertexOperator.coeff φ.laurentPart k + (if k = 0 then φ.a 0 else 0) = φ.a (-k) := by
  simp only [ChiralBoson.laurentPart, VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff]
  by_cases hk : k = 0
  · simp only [hk, Int.cast_zero, ↓reduceIte, zero_smul, zero_add, neg_zero]
  · simp only [hk, ↓reduceIte, smul_smul,
      mul_inv_cancel₀ (Int.cast_ne_zero.mpr hk : (k : ℂ) ≠ 0), one_smul, add_zero]

theorem ChiralBoson.lie_coeff_laurentPart {V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ : ChiralBoson V) (k : ℤ) (hk : k ≠ 0) :
    ⁅HVertexOperator.coeff φ.laurentPart k, HVertexOperator.coeff φ.laurentPart (-k)⁆ =
      (k : ℂ)⁻¹ • 1 := by
  have hc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [ChiralBoson.laurentPart, VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff, hk,
    neg_eq_zero, ↓reduceIte, neg_neg, lie_smul_end, smul_lie_end, φ.lie_a_a, neg_add_cancel,
    Int.cast_neg, smul_smul]
  congr 1
  field_simp

/-- The bracket of the mode `a_m` with the coefficient of `z^k` in the field is `δ_{m,k}`, for the
constant term as for the others: this is `[J(w), ϕ(z)] = δ(w - z)`. -/
theorem ChiralBoson.lie_a_coeff_laurentPart {V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ : ChiralBoson V) (m k : ℤ) :
    ⁅φ.a m, HVertexOperator.coeff φ.laurentPart k⁆ = if m = k then 1 else 0 := by
  simp only [ChiralBoson.laurentPart, VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff]
  by_cases hk : k = 0
  · subst hk
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, φ.lie_a_zero_q]
    · simp only [hm, ↓reduceIte, φ.lie_a_q m hm]
  · simp only [hk, ↓reduceIte, lie_smul_end, φ.lie_a_a, ← sub_eq_add_neg, sub_eq_zero]
    by_cases hm : m = k
    · simp only [hm, ↓reduceIte, smul_smul,
        inv_mul_cancel₀ (Int.cast_ne_zero.mpr hk : (k : ℂ) ≠ 0), one_smul]
    · simp only [hm, ↓reduceIte, smul_zero]

/-- Like `∂/∂ϕ₀` the charge lowers the powers of the constant term `ϕ₀` of the field, so that the
vertex operator `exp(pϕ)` raises the charge by `p`. -/
theorem ChiralBoson.lie_a_zero_coeff_laurentPart_zero_pow {V : Type*} [AddCommGroup V]
    [Module ℂ V] (φ : ChiralBoson V) (n : ℕ) :
    ⁅φ.a 0, HVertexOperator.coeff φ.laurentPart 0 ^ (n + 1)⁆ =
      ((n : ℂ) + 1) • HVertexOperator.coeff φ.laurentPart 0 ^ n := by
  have h := φ.lie_a_coeff_laurentPart 0 0
  rw [if_pos rfl, Ring.lie_def, sub_eq_iff_eq_add] at h
  induction n with
  | zero => rw [zero_add, pow_one, pow_zero, Ring.lie_def, h]; simp
  | succ n ih =>
    rw [Ring.lie_def, sub_eq_iff_eq_add] at ih ⊢
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc _ (φ.a 0), h, smul_mul_assoc, ← pow_succ,
      mul_add, mul_one, ← mul_assoc, Nat.cast_succ, add_smul ((n : ℂ) + 1) 1, one_smul]
    abel

/-- On polynomials the constant term of the field is the multiplication by `x`, and the coefficient
of `z` is that by `x₀`. -/
theorem coeff_laurentPart_chiralBosonPolynomial :
    HVertexOperator.coeff chiralBosonPolynomial.laurentPart 0 = LinearMap.mulLeft ℂ (X none) ∧
      HVertexOperator.coeff chiralBosonPolynomial.laurentPart 1 =
        LinearMap.mulLeft ℂ (X (some 0)) := by
  simp only [ChiralBoson.laurentPart, VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff]
  simp [chiralBosonPolynomial, ComplementaryLemmas.polynomialMode]

theorem momentumWinding_injective_iff (R : ℝ) :
    Function.Injective (momentumWinding R) ↔ R ≠ 0 := by
  constructor
  · rintro hinj rfl
    have h0 : momentumWinding 0 (1, 0) = momentumWinding 0 0 := by
      rw [map_zero]
      exact Prod.ext (by simp [momentumWinding]) (by simp [momentumWinding])
    exact absurd (hinj h0) (by simp [Prod.ext_iff])
  · rintro hR ⟨n, m⟩ ⟨n', m'⟩ h
    have h' : ((n : ℝ) / R + m * R / 2, (n : ℝ) / R - m * R / 2) =
        ((n' : ℝ) / R + m' * R / 2, (n' : ℝ) / R - m' * R / 2) := h
    rw [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    have hn : (n : ℝ) / R = n' / R := by linarith
    have hm : (m : ℝ) * R / 2 = m' * R / 2 := by linarith
    rw [div_left_inj' hR, Int.cast_inj] at hn
    rw [div_left_inj' two_ne_zero] at hm
    have hm' := mul_right_cancel₀ hR hm
    rw [Int.cast_inj] at hm'
    rw [hn, hm']

theorem ChiralBoson.coeff_creationPart {V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ : ChiralBoson V) (k : ℤ) :
    HVertexOperator.coeff (creationPart φ.a) k =
      if 0 < k then HVertexOperator.coeff φ.laurentPart k else 0 := by
  simp only [creationPart, ChiralBoson.laurentPart, VertexOperator.of_coeff,
    HVertexOperator.coeff_of_coeff]
  by_cases h : 0 < k
  · simp only [h, h.ne', ↓reduceIte]
  · simp only [h, ↓reduceIte]

theorem coeff_creationPart_mode_vacuum (R : ℝ) :
    HVertexOperator.coeff (creationPart (mode R)) 2 (vertexState 0) =
        Finsupp.single 0 ((2 : ℂ)⁻¹ • X (Sum.inl 1)) ∧
      HVertexOperator.coeff (creationPart (mode R)) 0 = 0 := by
  simp only [creationPart, VertexOperator.of_coeff, HVertexOperator.coeff_of_coeff]
  constructor
  · simp [mode, oscillatorMode, vertexState, Finsupp.smul_single]
  · simp only [lt_self_iff_false, ↓reduceIte]

theorem coherentWavefunctional_vertexState (nm nm' : ℤ × ℤ) (lam lamBar : ℕ → ℂ) :
    coherentWavefunctional (vertexState nm) nm' lam lamBar = if nm = nm' then 1 else 0 := by
  unfold coherentWavefunctional vertexState
  rw [Finsupp.single_apply]
  split_ifs <;> simp only [map_one, map_zero]

theorem coherentWavefunctional_one_oscillator (R : ℝ) (lam lamBar : ℕ → ℂ) :
    coherentWavefunctional (mode R (-2) (vertexState 0)) 0 lam lamBar = 2 * I * lam 1 ∧
      coherentWavefunctional (modeBar R (-1) (vertexState 0)) 0 lam lamBar = I * lamBar 0 := by
  have h2 : mode R (-2) (vertexState 0) = Finsupp.single 0 (X (Sum.inl 1)) := by
    simp [mode, oscillatorMode, vertexState]
  rw [h2]
  constructor
  · simp only [coherentWavefunctional, Finsupp.single_eq_same, aeval_X, Sum.elim_inl,
      Nat.cast_one]
    ring
  · simp [coherentWavefunctional, modeBar, oscillatorMode, vertexState]

theorem hasDerivAt_coherentWavefunctional_sq (R : ℝ) (nm : ℤ × ℤ) (lam lamBar : ℕ → ℂ) :
    HasDerivAt (fun t => coherentWavefunctional (Finsupp.single nm (X (Sum.inl 0) ^ 2)) nm
        (Function.update lam 0 t) lamBar)
      (I * coherentWavefunctional (mode R 1 (Finsupp.single nm (X (Sum.inl 0) ^ 2))) nm lam lamBar)
      (lam 0) := by
  have h1 : (fun t => coherentWavefunctional (Finsupp.single nm (X (Sum.inl 0) ^ 2)) nm
      (Function.update lam 0 t) lamBar) = fun t => -1 * t ^ 2 := by
    funext t
    simp [coherentWavefunctional, mul_pow, I_sq]
  have h2 : coherentWavefunctional (mode R 1 (Finsupp.single nm (X (Sum.inl 0) ^ 2))) nm lam
      lamBar = 2 * (I * lam 0) := by
    simp [coherentWavefunctional, mode, oscillatorMode, Derivation.leibniz_pow]
  have hd : HasDerivAt (fun t : ℂ => -1 * t ^ 2) (-1 * ((2 : ℕ) * lam 0 ^ (2 - 1))) (lam 0) :=
    (hasDerivAt_pow 2 (lam 0)).const_mul (-1)
  rw [h1, h2]
  refine hd.congr_deriv ?_
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  linear_combination (-2 * lam 0) * I_mul_I

end FreeBoson

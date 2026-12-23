/-
Tests of the normalization scalars of a label set.
-/
import Canon.CategoryTheory.Monoidal.Fusion.NormalizationScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Tests of the normalization scalars

* The example of the source: the super lines, with the labels `0`, `1` of `ℤ/2`, the quantum
  dimensions `1` and `-1` and `X = √2`, have the choice `k(0) = 2 ^ (-1/4)`,
  `k(1) = i * 2 ^ (-1/4)`; the constant `1` is not a choice for them.
* A choice exists exactly when no `dim_q(a) / X` vanishes; then no quantum dimension and not `X`
  is zero.
* The freedom of the choice: two choices differ by a sign at every label, and the sign may be
  changed at any set of labels.
-/

namespace NormalizationScalarsSanity

variable {L : Type*} {d : L → ℂ} {X : ℂ}

/-! ### The super lines -/

/-- The number `2 ^ (-1/4)` is the inverse of the square root of the square root of `2`, the
form in which it is written below. -/
theorem rpow_eq : (2 : ℝ) ^ (-(1 / 4) : ℝ) = (Real.sqrt (Real.sqrt 2))⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The square of `2 ^ (-1/4)` is `1 / √2`. -/
theorem inv_sqrt_sqrt_sq : ((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) ^ 2 = (Real.sqrt 2)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]

/-- The example of the source: for the super lines, with the labels `0` and `1` of `ℤ/2`, the
quantum dimensions `1` and `-1` and the total quantum order `X = √2`, the scalars
`k(0) = 2 ^ (-1/4)` and `k(1) = i * 2 ^ (-1/4)` are a choice of normalization scalars. -/
theorem exists_superLines :
    ∃ N : NormalizationScalars (fun a : ZMod 2 => if a = 0 then (1 : ℂ) else -1)
        ((Real.sqrt 2 : ℝ) : ℂ),
      (N.k 0 : ℂ) = ((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) ∧
        (N.k 1 : ℂ) = Complex.I * ((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) := by
  have h2 : Real.sqrt (Real.sqrt 2) ≠ 0 := by positivity
  have hc : (((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero h2
  have hsq : (((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) : ℂ) ^ 2 = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_sqrt_sqrt_sq, Complex.ofReal_inv, one_div]
  refine ⟨⟨fun a => if a = 0 then Units.mk0 _ hc else
    Units.mk0 _ (mul_ne_zero Complex.I_ne_zero hc), fun a => ?_⟩, ?_, ?_⟩
  · by_cases h : a = 0
    · simp only [h, if_true, Units.val_mk0]
      exact hsq
    · simp only [h, if_false, Units.val_mk0]
      rw [mul_pow, Complex.I_sq, hsq]
      ring
  · simp
  · simp [show (1 : ZMod 2) ≠ 0 from by decide]

/-- The constant `1` is not a choice of normalization scalars for the super lines: the square of
`k(0)` is `1 / √2` and not `1`. -/
theorem not_exists_superLines_one :
    ¬ ∃ N : NormalizationScalars (fun a : ZMod 2 => if a = 0 then (1 : ℂ) else -1)
        ((Real.sqrt 2 : ℝ) : ℂ), (N.k 0 : ℂ) = 1 := by
  rintro ⟨N, h⟩
  have h0 := N.k_sq 0
  rw [h, if_pos rfl, one_pow, one_div] at h0
  have h1 : ((1 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_one]
    exact h0
  have h2 : (1 : ℝ) = (Real.sqrt 2)⁻¹ := Complex.ofReal_injective h1
  have h3 : Real.sqrt 2 = 1 := by
    rw [← inv_inj, ← h2, inv_one]
  have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h3] at h4
  norm_num at h4

/-! ### Existence -/

/-- Where a choice of normalization scalars exists, no quantum dimension vanishes and the total
quantum order is not zero: these are the standing assumptions of the source. -/
theorem NormalizationScalars.ne_zero (N : NormalizationScalars d X) (a : L) :
    d a ≠ 0 ∧ X ≠ 0 := by
  have h : d a / X ≠ 0 := by
    rw [← N.k_sq a]
    exact pow_ne_zero 2 (N.k a).ne_zero
  exact ⟨fun h0 => h (by rw [h0, zero_div]), fun h0 => h (by rw [h0, div_zero])⟩

/-- A choice of normalization scalars exists exactly when no `s(a) = dim_q(a) / X` vanishes. -/
theorem nonempty_iff : Nonempty (NormalizationScalars d X) ↔ ∀ a, d a / X ≠ 0 := by
  constructor
  · rintro ⟨N⟩ a
    rw [← N.k_sq a]
    exact pow_ne_zero 2 (N.k a).ne_zero
  · intro h
    choose f hf using fun a => IsAlgClosed.exists_pow_nat_eq (d a / X) two_pos
    have hne : ∀ a, f a ≠ 0 := fun a h0 => h a (by rw [← hf a, h0, zero_pow two_ne_zero])
    exact ⟨⟨fun a => Units.mk0 (f a) (hne a), fun a => hf a⟩⟩

/-! ### The freedom of the choice -/

/-- Two choices of normalization scalars differ by a sign at every label: `k(a)` is one of the
two square roots of `s(a)`. -/
theorem NormalizationScalars.eq_or_eq_neg (N N' : NormalizationScalars d X) (a : L) :
    N'.k a = N.k a ∨ N'.k a = -N.k a := by
  have h : (N'.k a : ℂ) ^ 2 = (N.k a : ℂ) ^ 2 := (N'.k_sq a).trans (N.k_sq a).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by rw [h1, Units.val_neg]))

/-- The square root is chosen for every label on its own: changing the sign of `k(a)` at the
labels of any set gives a choice of normalization scalars again. -/
theorem NormalizationScalars.exists_neg_on (N : NormalizationScalars d X) (s : Set L) :
    ∃ N' : NormalizationScalars d X, (∀ a ∈ s, N'.k a = -N.k a) ∧ ∀ a ∉ s, N'.k a = N.k a := by
  classical
  refine ⟨⟨fun a => if a ∈ s then -N.k a else N.k a, fun a => ?_⟩, fun a ha => if_pos ha,
    fun a ha => if_neg ha⟩
  by_cases ha : a ∈ s
  · rw [if_pos ha, Units.val_neg, neg_sq]
    exact N.k_sq a
  · rw [if_neg ha]
    exact N.k_sq a

/-- A choice of normalization scalars is never the only one when there is a label: changing all
the signs gives another choice. -/
theorem NormalizationScalars.exists_ne [Nonempty L] (N : NormalizationScalars d X) :
    ∃ N' : NormalizationScalars d X, N' ≠ N := by
  obtain ⟨N', h, -⟩ := NormalizationScalars.exists_neg_on N Set.univ
  refine ⟨N', fun h' => ?_⟩
  obtain ⟨a⟩ := ‹Nonempty L›
  have h1 := h a (Set.mem_univ a)
  rw [h'] at h1
  have h2 : (N.k a : ℂ) = -(N.k a : ℂ) := by
    conv_lhs => rw [h1, Units.val_neg]
  have h3 : (2 : ℂ) * (N.k a : ℂ) = 0 := by linear_combination h2
  exact (N.k a).ne_zero ((mul_eq_zero.1 h3).resolve_left two_ne_zero)

end NormalizationScalarsSanity

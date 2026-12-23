import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open Polynomial

namespace ComplementaryLemmas.TateSen

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedField E] [NormedAlgebra ℚ_[p] E]

/-- In a normed field extension of `ℚ_p` the norm of `p` is `p⁻¹`. -/
theorem norm_natCast_p : ‖(p : E)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] E), norm_algebraMap', Padic.norm_p]

/-- Two different multiples `c π^i`, `c' π^j`, `i, j < d`, of powers of an element `π` of norm
`p^{-1/d}` with `c, c' ∈ ℚ_p` non-zero have different norms. -/
theorem eq_of_norm_smul_pow_eq {π : E} {d : ℕ} (hπ : ‖π‖ ^ d = (p : ℝ)⁻¹) {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hi : i < d) (hj : j < d)
    (h : ‖a • π ^ i‖ = ‖b • π ^ j‖) : i = j := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  rw [norm_smul, norm_smul, norm_pow, norm_pow, Padic.norm_eq_zpow_neg_valuation ha,
    Padic.norm_eq_zpow_neg_valuation hb] at h
  have h' := congrArg (· ^ d) h
  simp only [mul_pow, ← pow_mul] at h'
  rw [mul_comm i d, mul_comm j d, pow_mul, pow_mul, hπ, ← zpow_natCast (_ ^ _) d,
    ← zpow_natCast (_ ^ _) d, ← zpow_mul, ← zpow_mul, ← zpow_natCast _ i, ← zpow_natCast _ j,
    inv_zpow', inv_zpow', ← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne',
    zpow_right_inj₀ hp0 hp1.ne'] at h'
  have h2 : ((i : ℤ) - j) = d * (b.valuation - a.valuation) := by linarith
  have h3 : (d : ℤ) ∣ (i : ℤ) - j := ⟨_, h2⟩
  have h4 : (i : ℤ) - j = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h3 ?_
    rw [abs_lt]
    omega
  omega

variable [IsUltrametricDist E]

/-- The norm of `∑_{j < d} c_j π^j`, `c_j ∈ ℚ_p`, `‖π‖ = p^{-1/d}`, bounds the norm of each term. -/
theorem norm_smul_pow_le_norm_sum {π : E} {d : ℕ} (hπ : ‖π‖ ^ d = (p : ℝ)⁻¹) (c : ℕ → ℚ_[p])
    {i : ℕ} (hi : i < d) : ‖c i • π ^ i‖ ≤ ‖∑ j ∈ Finset.range d, c j • π ^ j‖ := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range d) (fun j => ‖c j • π ^ j‖)
    ⟨i, Finset.mem_range.2 hi⟩
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at hπ
    exact (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)).ne hπ
  by_cases hck : c k = 0
  · have h0 := hmax i (Finset.mem_range.2 hi)
    simp only [hck, zero_smul, norm_zero] at h0
    exact h0.trans (norm_nonneg _)
  · refine (hmax i (Finset.mem_range.2 hi)).trans (le_of_eq ?_)
    refine (IsNonarchimedean.apply_sum_eq_of_lt (f := (norm : E → ℝ)) (l := fun j => c j • π ^ j)
      IsUltrametricDist.isNonarchimedean_norm (fun a => (norm_neg a).symm) hk ?_).symm
    intro j hj hjk
    refine lt_of_le_of_ne (hmax j hj) fun h => hjk ?_
    have hcj : c j ≠ 0 := by
      intro hcj
      simp only [hcj, zero_smul, norm_zero] at h
      exact (norm_ne_zero_iff.2 (smul_ne_zero hck (pow_ne_zero k hπ0))) h.symm
    exact eq_of_norm_smul_pow_eq hπ hcj hck (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) h

/-- If `∑_{j < d} c_j π^j` has norm at most `1`, `‖π‖ = p^{-1/d}`, then all `c_j` are `p`-adic
integers. -/
theorem norm_coeff_le_one {π : E} {d : ℕ} (hπ : ‖π‖ ^ d = (p : ℝ)⁻¹) (c : ℕ → ℚ_[p])
    (h : ‖∑ j ∈ Finset.range d, c j • π ^ j‖ ≤ 1) {i : ℕ} (hi : i < d) : ‖c i‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 := (norm_smul_pow_le_norm_sum hπ c hi).trans h
  by_contra hlt
  push Not at hlt
  have hc : c i ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    linarith
  have hc' : (p : ℝ) ≤ ‖c i‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hc] at hlt ⊢
    have h2 : (0 : ℤ) < -(c i).valuation := by
      rwa [← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp1] at hlt
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ _ := zpow_le_zpow_right₀ hp1.le (by omega)
  have hπ1 : ‖π‖ < 1 := by
    by_contra hge
    push Not at hge
    have := one_le_pow₀ hge (n := d)
    rw [hπ] at this
    exact absurd this (not_le.2 (inv_lt_one_of_one_lt₀ hp1))
  have hπ0 : 0 < ‖π‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, zero_pow (by omega)] at hπ
    exact (inv_pos.2 hp0).ne hπ
  have h3 : (p : ℝ)⁻¹ < ‖π‖ ^ i := by
    rw [← hπ]
    exact pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hi
  rw [norm_smul, norm_pow] at h1
  have h4 : (1 : ℝ) < ‖c i‖ * ‖π‖ ^ i := by
    calc (1 : ℝ) = p * (p : ℝ)⁻¹ := (mul_inv_cancel₀ hp0.ne').symm
      _ < p * ‖π‖ ^ i := by gcongr
      _ ≤ ‖c i‖ * ‖π‖ ^ i := by gcongr
  linarith

omit [NormedAlgebra ℚ_[p] E] hp in
/-- In an ultrametric field `‖ζ^j - 1‖ ≤ ‖ζ - 1‖` for a root of unity `ζ`. -/
theorem norm_pow_sub_one_le {ζ : E} (hζ : ‖ζ‖ ≤ 1) (j : ℕ) : ‖ζ ^ j - 1‖ ≤ ‖ζ - 1‖ := by
  rw [← geom_sum_mul ζ j, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hζ

omit [NormedAlgebra ℚ_[p] E] in
/-- All primitive `p^{n+1}`-th roots of unity have the same distance from `1`. -/
theorem norm_sub_one_eq {n : ℕ} {ζ η : E} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hη : IsPrimitiveRoot η (p ^ (n + 1))) : ‖η - 1‖ = ‖ζ - 1‖ := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1 : ∀ {ζ η : E}, IsPrimitiveRoot ζ (p ^ (n + 1)) → IsPrimitiveRoot η (p ^ (n + 1)) →
      ‖η - 1‖ ≤ ‖ζ - 1‖ := by
    intro ζ η hζ hη
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη.pow_eq_one
    exact norm_pow_sub_one_le (hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one.le i
  exact le_antisymm (h1 hζ hη) (h1 hη hζ)

/-- `‖ζ - 1‖^{φ(p^{n+1})} = p⁻¹` for `ζ` a primitive `p^{n+1}`-th root of unity in an ultrametric
extension of `ℚ_p`. -/
theorem norm_sub_one_pow {n : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ (n + 1)).totient = (p : ℝ)⁻¹ := by
  have hprod := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [eval_one_cyclotomic_prime_pow, eval_prod] at hprod
  have hn := congrArg norm hprod
  rw [norm_prod, norm_natCast_p] at hn
  rw [hn, ← hζ.card_primitiveRoots]
  refine (Finset.prod_eq_pow_card fun μ hμ => ?_).symm
  rw [eval_sub, eval_X, eval_C, norm_sub_rev]
  exact norm_sub_one_eq hζ ((mem_primitiveRoots (pow_pos hp.out.pos _)).1 hμ)

end ComplementaryLemmas.TateSen

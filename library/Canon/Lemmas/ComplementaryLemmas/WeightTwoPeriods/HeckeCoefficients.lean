import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.EichlerIntegral
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeFormula
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Hecke operators of weight two on `q`-expansions

For `f = ∑ c_m qᵐ` in `S₂(Γ₀(N))` the coefficient of `qᵏ` in `Tₙ f` is `∑ a c_{nk/a²}` over the
common divisors `a` of `n` and `k` that are prime to `N`. In particular the first coefficient of
`Tₙ f` is the `n`-th coefficient of `f`.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.coeff_gamma0Hecke`
* `ComplementaryLemmas.WeightTwoPeriods.coeff_one_gamma0Hecke`
* `ComplementaryLemmas.WeightTwoPeriods.coe_gamma0Hecke_prime`
-/

noncomputable section

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex Function.Periodic
open scoped MatrixGroups ModularForm

namespace ComplementaryLemmas.WeightTwoPeriods

variable {N : ℕ}

/-- The sum of the `m`-th powers of the `d`-th roots of unity is `d` or `0`. -/
theorem sum_exp_eq_ite {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    ∑ b ∈ Finset.range d, exp (2 * Real.pi * I / d) ^ (m * b) = if d ∣ m then (d : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp d hd
  generalize exp (2 * Real.pi * I / d) = ζ at hζ
  simp_rw [pow_mul]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).2 h]
    simp
  · have h1 : ζ ^ m ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd m).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm m d, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- The value of `f ∣[2] (a b; 0 d)` at `τ` is `(a / d) f((aτ + b) / d)`. -/
theorem slash_heckeMatrix_apply (f : ℍ → ℂ) {a d : ℕ} (h : a * d ≠ 0) (b : ℤ) (τ σ : ℍ)
    (hσ : (σ : ℂ) = (a * τ + b) / d) :
    (f ∣[(2 : ℤ)] ModularForm.heckeMatrix a d b) τ = a / d * f σ := by
  obtain ⟨g, hg⟩ : ∃ g, g = ModularForm.heckeMatrix a d b := ⟨_, rfl⟩
  have hval : g.val = !![(a : ℝ), b; 0, d] := by
    rw [hg, val_heckeMatrix h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h
  have hdet : g.det.val = a * d := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hval, Matrix.det_fin_two_of]; ring
  have hpos : 0 < g.det.val := by
    rw [hdet]; exact_mod_cast Nat.pos_of_ne_zero h
  have hgτ : g • τ = σ := UpperHalfPlane.ext (by
    rw [coe_smul_of_det_pos hpos, num, denom, hval, hσ]; simp)
  rw [← hg, ModularForm.slash_apply, hgτ, UpperHalfPlane.σ, if_pos hpos,
    ContinuousAlgEquiv.refl_apply, hdet, denom, hval]
  simp
  field_simp

/-- The `q`-expansion of `∑ f ∣[2] (a b; 0 d)` over `0 ≤ b < d`. -/
theorem hasSum_sum_slash_heckeMatrix (f : CuspForm (Gamma0 N) 2) {a d : ℕ} (h : a * d ≠ 0)
    (τ : ℍ) :
    HasSum (fun k ↦ (if a ∣ k then (a : ℂ) * (qExpansion 1 f).coeff (d * (k / a)) else 0) *
      qParam 1 τ ^ k)
      (∑ b ∈ Finset.range d, (⇑f ∣[(2 : ℤ)] ModularForm.heckeMatrix a d b) τ) := by
  have h1 := one_mem_strictPeriods_gamma0 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul h
  have hd : d ≠ 0 := right_ne_zero_of_mul h
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨w, hw⟩ : ∃ w, w = exp (2 * Real.pi * I * (a * τ) / d) := ⟨_, rfl⟩
  have hwd : w ^ d = qParam 1 τ ^ a := by
    rw [hw, qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ofReal_one]
    congr 1
    field_simp
  have key (b : ℕ) : HasSum (fun m ↦ (a / d * (qExpansion 1 f).coeff m * w ^ m) *
      exp (2 * Real.pi * I / d) ^ (m * b)) ((⇑f ∣[(2 : ℤ)] ModularForm.heckeMatrix a d b) τ) := by
    obtain ⟨σ, hσ⟩ : ∃ σ : ℍ, (σ : ℂ) = (a * τ + (b : ℤ)) / d := by
      refine ⟨⟨(a * τ + (b : ℤ)) / d, ?_⟩, rfl⟩
      have hτ := τ.im_pos
      simp only [div_natCast_im, add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero,
        Int.cast_natCast, coe_im]
      positivity
    have hq : qParam 1 σ = w * exp (2 * Real.pi * I / d) ^ b := by
      rw [hw, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, ofReal_one, hσ]
      congr 1
      push_cast
      field_simp
    rw [slash_heckeMatrix_apply f h b τ σ hσ]
    convert! (ModularForm.hasSum_qExpansion (f := f) one_pos h1 σ).mul_left (a / d : ℂ) using 1
    ext m
    rw [hq, mul_pow, ← pow_mul, mul_comm b m]
    ring
  have hs := hasSum_sum (s := Finset.range d) fun b _ ↦ key b
  simp_rw [← Finset.mul_sum, sum_exp_eq_ite hd] at hs
  rw [← (mul_right_injective₀ hd).hasSum_iff (by
    intro m hm
    rw [if_neg fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩, mul_zero])] at hs
  rw [← (mul_right_injective₀ ha).hasSum_iff (by
    intro m hm
    rw [if_neg fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩, zero_mul])]
  convert! hs using 1
  ext j
  simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _
    (Nat.pos_of_ne_zero ha), pow_mul, hwd]
  field_simp

/-- The coefficient of `qᵏ` in `Tₙ f`, `f = ∑ c_m qᵐ`, is `∑ a c_{dk/a}` over `ad = n`, `a ∣ k`,
`(a, N) = 1`. -/
theorem coeff_gamma0Hecke [NeZero N] (f : CuspForm (Gamma0 N) 2) (n k : ℕ) :
    (qExpansion 1 (CuspForm.gamma0Hecke N n f)).coeff k =
      ∑ p ∈ n.divisorsAntidiagonal with p.1.Coprime N ∧ p.1 ∣ k,
        (p.1 : ℂ) * (qExpansion 1 f).coeff (p.2 * (k / p.1)) := by
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine (ModularFormClass.qExpansion_coeff_unique (c := fun k ↦
    ∑ p ∈ n.divisorsAntidiagonal with p.1.Coprime N, if p.1 ∣ k then
      (p.1 : ℂ) * (qExpansion 1 f).coeff (p.2 * (k / p.1)) else 0) one_pos
    (one_mem_strictPeriods_gamma0 N) (fun τ ↦ ?_) k).symm
  have hs := hasSum_sum (s := {p ∈ n.divisorsAntidiagonal | p.1.Coprime N}) fun p hp ↦
    hasSum_sum_slash_heckeMatrix f (a := p.1) (d := p.2) (by
      have h := Nat.mem_divisorsAntidiagonal.1 (Finset.mem_filter.1 hp).1
      rw [h.1]
      exact h.2) τ
  simp_rw [smul_eq_mul, Finset.sum_mul, coe_gamma0Hecke, Finset.sum_apply]
  exact hs

/-- The first coefficient of `Tₙ f` is the `n`-th coefficient of `f`. -/
theorem coeff_one_gamma0Hecke [NeZero N] (f : CuspForm (Gamma0 N) 2) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (CuspForm.gamma0Hecke N n f)).coeff 1 = (qExpansion 1 f).coeff n := by
  rw [coeff_gamma0Hecke, Finset.sum_eq_single_of_mem (1, n)]
  · simp
  · simp [hn]
  · rintro ⟨a, d⟩ h hne
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Nat.dvd_one] at h
    obtain ⟨⟨rfl, -⟩, -, rfl⟩ := h
    exact absurd (by rw [one_mul]) hne

/-- For `n` prime to `N` the operator `Tₙ` is given by the formula of level one. -/
theorem coe_gamma0Hecke_of_coprime [NeZero N] (f : CuspForm (Gamma0 N) 2) {n : ℕ}
    (hn : n.Coprime N) :
    ⇑(CuspForm.gamma0Hecke N n f) = ModularForm.heckeOperator 2 n f := by
  rw [coe_gamma0Hecke, ModularForm.heckeOperator, Finset.filter_true_of_mem]
  intro p hp
  exact hn.coprime_dvd_left ⟨p.2, (Nat.mem_divisorsAntidiagonal.1 hp).1.symm⟩

/-- For a prime `p` the operator `T_p` is the one in the definition of the Eichler–Shimura curve. -/
theorem coe_gamma0Hecke_prime [NeZero N] (f : CuspForm (Gamma0 N) 2) {p : ℕ} (hp : p.Prime) :
    ⇑(CuspForm.gamma0Hecke N p f) = ModularCurve.heckeFormula N p f := by
  rw [ModularCurve.heckeFormula]
  split_ifs with h
  · rw [coe_gamma0Hecke, Finset.sum_eq_single_of_mem (1, p)]
    · simp [hp.ne_zero]
    · rintro ⟨a, d⟩ had hne
      obtain ⟨had, hN⟩ := Finset.mem_filter.1 had
      obtain ⟨rfl, -⟩ := Nat.mem_divisorsAntidiagonal.1 had
      obtain rfl : a = 1 := hN.eq_one_of_dvd ((Nat.dvd_mul_right a d).trans h)
      exact absurd (by rw [one_mul]) hne
  · exact coe_gamma0Hecke_of_coprime f ((Nat.Prime.coprime_iff_not_dvd hp).2 h)

end ComplementaryLemmas.WeightTwoPeriods

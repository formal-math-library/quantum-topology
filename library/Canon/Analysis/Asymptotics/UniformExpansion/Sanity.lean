import Canon.Analysis.Asymptotics.UniformExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

namespace HasUniformAsymptoticExpansion

open scoped Real Topology

open Filter Asymptotics

variable {J : Type*} [Fintype J] [Nonempty J]

/-! ### The error bound of the source -/

/-- The sum of the expansion with the series truncated after `e = E`, at the integer `r`. -/
noncomputable def partialSum (c d : J → ℝ) (b : J → ℂ) (a : J → ℕ → ℂ) (E r : ℕ) : ℂ :=
  ∑ j, Complex.exp (2 * π * Complex.I * r * c j) * ((r : ℝ) ^ d j : ℝ) * b j *
    (1 + ∑ e ∈ Finset.Icc 1 E, a j e * (r : ℂ) ^ (-(e : ℤ)))

/-- The expansion in the words of the source: for every `E` there are a constant `C > 0` and an
integer `R` such that the truncation at `E` approximates `f r` within `C * r ^ (D - E - 1)` for
all integers `r ≥ R`, where `D` is the greatest exponent. -/
theorem iff_exists_bound (f : ℕ → ℂ) (c d : J → ℝ) (b : J → ℂ) (a : J → ℕ → ℂ) :
    HasUniformAsymptoticExpansion f c d b a ↔ ∀ E : ℕ, ∃ C > 0, ∃ R : ℕ, ∀ r ≥ R,
      ‖f r - partialSum c d b a E r‖ ≤
        C * (r : ℝ) ^ (Finset.univ.sup' Finset.univ_nonempty d - E - 1) := by
  refine forall_congr' fun E => ?_
  rw [isBigO_iff']
  refine exists_congr fun C => and_congr_right fun _ => ?_
  rw [eventually_atTop]
  refine exists_congr fun R => forall_congr' fun r => forall_congr' fun _ => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _)]
  rfl

/-! ### Examples -/

/-- Example: a single oscillating power `e^{2πi r c} r^d b` is its own expansion, with all
higher coefficients zero. -/
theorem single (c d : ℝ) (b : ℂ) :
    HasUniformAsymptoticExpansion
      (fun r : ℕ => Complex.exp (2 * π * Complex.I * r * c) * ((r : ℝ) ^ d : ℝ) * b)
      (fun _ : Unit => c) (fun _ => d) (fun _ => b) fun _ _ => 0 := fun E =>
  (isBigO_zero _ atTop).congr_left fun r => by simp

/-- Example: the sequence `(-1)^r r + 1` has the two-term expansion with phases `1/2` and `0`,
exponents `1` and `0` and coefficients `1`, all higher coefficients being zero. -/
theorem neg_one_pow_mul_add_one :
    HasUniformAsymptoticExpansion (fun r : ℕ => (-1 : ℂ) ^ r * r + 1)
      (![1 / 2, 0] : Fin 2 → ℝ) ![1, 0] ![1, 1] fun _ _ => 0 := fun E =>
  (isBigO_zero _ atTop).congr_left fun r => by
    have h : Complex.exp (2 * π * Complex.I * r * 2⁻¹) = (-1) ^ r := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
      congr 1
      ring
    simp [Fin.sum_univ_two, h]

/-- Example: the sequence `i^r` is the single oscillating term with phase `1/4`, since
`e^{2πi r / 4} = i^r`. -/
theorem I_pow :
    HasUniformAsymptoticExpansion (fun r : ℕ => Complex.I ^ r)
      (fun _ : Unit => 1 / 4) (fun _ => 0) (fun _ => 1) fun _ _ => 0 := fun E =>
  (isBigO_zero _ atTop).congr_left fun r => by
    have h : Complex.exp (2 * π * Complex.I * r * 4⁻¹) = Complex.I ^ r := by
      rw [show 2 * (π : ℂ) * Complex.I * r * 4⁻¹ = (r : ℂ) * (π / 2 * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    simp [h]

/-- The series `∑_{1 ≤ e ≤ E} a e r^{-e}` with `a 1 = 1` and `a e = 0` for `e ≥ 2` is `r⁻¹`
as soon as `E ≥ 1`. -/
theorem sum_Icc_ite_mul_zpow (a : ℕ → ℂ) (h1 : a 1 = 1) (h2 : ∀ e, 2 ≤ e → a e = 0) (r : ℂ)
    {E : ℕ} (hE : 1 ≤ E) : ∑ e ∈ Finset.Icc 1 E, a e * r ^ (-(e : ℤ)) = r⁻¹ := by
  rw [Finset.sum_eq_single 1]
  · rw [h1, one_mul, Nat.cast_one, zpow_neg_one]
  · intro e he hne
    rw [h2 e (by have := (Finset.mem_Icc.1 he).1; omega), zero_mul]
  · intro hn
    exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hE⟩) hn

/-- Example: the sequence `1 + 1/r` has the expansion `1 + a¹ r⁻¹` with `a¹ = 1`. The
truncation at `E = 0` leaves the error `1/r`, of the order `r^{-1}` that the definition
allows and of no smaller order. The coefficient `a⁰`, here `1`, plays no part. -/
theorem one_add_inv :
    HasUniformAsymptoticExpansion (fun r : ℕ => 1 + (r : ℂ)⁻¹)
      (fun _ : Unit => 0) (fun _ => 0) (fun _ => 1) fun _ e => if e ≤ 1 then 1 else 0 := by
  intro E
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun r => ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sup'_singleton]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _)]
    simp [Real.rpow_neg_one]
  · refine (isBigO_zero _ atTop).congr_left fun r => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [sum_Icc_ite_mul_zpow (fun e => if e ≤ 1 then 1 else 0) (if_pos le_rfl)
      (fun e he => if_neg (by omega)) (r : ℂ) hE]
    simp

/-- Example: the sequence `r + 2` is `r (1 + r⁻¹) + 1`, an expansion with the two exponents
`1` and `0`. Its truncation at `E = 0` leaves the error `1`, which is of the order `r^{D - 1}`
for the greatest exponent `D = 1` and not for the least. -/
theorem natCast_add_two :
    HasUniformAsymptoticExpansion (fun r : ℕ => (r : ℂ) + 2)
      (![0, 0] : Fin 2 → ℝ) ![1, 0] ![1, 1] ![fun e => if e = 1 then 1 else 0, fun _ => 0] := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (![1, 0] : Fin 2 → ℝ) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ => by fin_cases j <;> simp)
      (Finset.le_sup' (![1, 0] : Fin 2 → ℝ) (Finset.mem_univ 0))
  intro E
  rw [hsup]
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun r => ?_)
    simp [Fin.sum_univ_two]
    norm_num
  · refine (isBigO_zero _ atTop).congr' (eventually_atTop.2 ⟨1, fun r hr => ?_⟩) EventuallyEq.rfl
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sum_Icc_ite_mul_zpow (fun e => if e = 1 then 1 else 0) (if_pos rfl)
      (fun e he => if_neg (by omega)) (r : ℂ) hE]
    simp
    field_simp
    ring

/-! ### First properties -/

/-- Property: the phases `c j` matter only modulo the integers. -/
theorem add_intCast_iff (f : ℕ → ℂ) (c d : J → ℝ) (b : J → ℂ) (a : J → ℕ → ℂ) (n : J → ℤ) :
    HasUniformAsymptoticExpansion f (fun j => c j + n j) d b a ↔
      HasUniformAsymptoticExpansion f c d b a := by
  have h : ∀ (r : ℕ) (j : J), Complex.exp (2 * π * Complex.I * r * ((c j + n j : ℝ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * r * (c j : ℂ)) := fun r j => by
    have e : 2 * (π : ℂ) * Complex.I * r * ((c j + n j : ℝ) : ℂ) =
        2 * π * Complex.I * r * (c j : ℂ) + ((r * n j : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [HasUniformAsymptoticExpansion, h]

/-- Property: multiplying the sequence by a constant multiplies the coefficients `b j` by
it. -/
theorem const_mul {f : ℕ → ℂ} {c d : J → ℝ} {b : J → ℂ} {a : J → ℕ → ℂ}
    (h : HasUniformAsymptoticExpansion f c d b a) (z : ℂ) :
    HasUniformAsymptoticExpansion (fun r => z * f r) c d (fun j => z * b j) a := fun E =>
  ((h E).const_mul_left z).congr_left fun r => by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Property: the leading coefficient is determined by the sequence. If `f` has an expansion
with the single exponent `d` and no oscillation, then `f r / r^d` tends to `b`. -/
theorem tendsto_div_rpow {f : ℕ → ℂ} {d : ℝ} {b : ℂ} {a : Unit → ℕ → ℂ}
    (h : HasUniformAsymptoticExpansion f (fun _ : Unit => 0) (fun _ => d) (fun _ => b) a) :
    Tendsto (fun r : ℕ => f r / ((r : ℝ) ^ d : ℝ)) atTop (𝓝 b) := by
  have h0 : (fun r : ℕ => f r - (((r : ℝ) ^ d : ℝ) : ℂ) * b) =O[atTop]
      fun r : ℕ => (r : ℝ) ^ (d - 1) := by
    refine ((h 0).congr_left fun r => ?_).congr_right fun r => ?_
    · simp
    · simp
  have h1 : (fun r : ℕ => (r : ℝ) ^ (d - 1)) =o[atTop] fun r : ℕ => (r : ℝ) ^ d := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr h0
      exact absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hr) d).ne'
    · refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      rw [Function.comp_apply, Real.rpow_sub_one hr0.ne', div_div_cancel_left' 
        (Real.rpow_pos_of_pos hr0 d).ne']
  have h2 : (fun r : ℕ => f r - (((r : ℝ) ^ d : ℝ) : ℂ) * b) =o[atTop]
      fun r : ℕ => (((r : ℝ) ^ d : ℝ) : ℂ) :=
    Complex.isLittleO_ofReal_right.2 (h0.trans_isLittleO h1)
  have h3 := h2.tendsto_div_nhds_zero.add_const b
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : (((r : ℝ) ^ d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast hr) d).ne'
  field_simp
  ring

/-- Non-example: the sequence `r` has no expansion with the single exponent `0` and no
oscillation, whatever the coefficients. -/
theorem not_natCast (b : ℂ) (a : Unit → ℕ → ℂ) :
    ¬HasUniformAsymptoticExpansion (fun r : ℕ => (r : ℂ)) (fun _ : Unit => 0) (fun _ => 0)
      (fun _ => b) a := fun h => by
  have h1 := (tendsto_div_rpow h).norm
  simp only [Real.rpow_zero, Complex.ofReal_one, div_one, Complex.norm_natCast] at h1
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ h1

end HasUniformAsymptoticExpansion

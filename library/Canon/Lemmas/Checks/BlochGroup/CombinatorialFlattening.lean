/-
Flattenings `(z; p, q)` are Neumann's combinatorial flattenings.
-/
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# Flattenings as triples of logarithms

Neumann (p. 7) calls a triple `(log z + p π i, log z' + q π i, log z'' + r π i)` of sum zero, with
integers `p`, `q`, `r` and `z' = 1 / (1 - z)`, `z'' = 1 - 1 / z`, a combinatorial flattening of the
ideal simplex with parameter `z`.  The library keeps `z` and two of the integers.  The
log-parameters give a bijection between the two.

## Main statements

* `Checks.CombinatorialFlattening.exists_equiv`
-/

open Complex FlattenedBloch
open scoped Real

noncomputable section

namespace Checks.CombinatorialFlattening

/-- A combinatorial flattening of the ideal simplex with parameter `z`, as on p. 7 of Neumann's
paper. -/
def IsCombinatorialFlattening (z : ℂ) (w : Fin 3 → ℂ) : Prop :=
  (∃ p q r : ℤ, w 0 = log z + p * π * I ∧ w 1 = log (1 / (1 - z)) + q * π * I ∧
    w 2 = log (1 - 1 / z) + r * π * I) ∧ w 0 + w 1 + w 2 = 0

/-- A number whose exponential has the square of `c` as its square is `log c` moved by half
periods. -/
theorem exists_eq_log_add {w c : ℂ} (hc : c ≠ 0) (h : exp w ^ 2 = c ^ 2) :
    ∃ n : ℤ, w = log c + n * π * I := by
  have h2 : exp (2 * w) = exp (2 * log c) := by
    rw [two_mul, two_mul, exp_add, exp_add, exp_log hc, ← sq, ← sq, h]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
  exact ⟨n, by linear_combination hn / 2⟩

/-- The square of the exponential does not see half periods. -/
theorem exp_add_int_sq (a : ℂ) (n : ℤ) : exp (a + n * π * I) ^ 2 = exp a ^ 2 := by
  rw [← exp_nat_mul, ← exp_nat_mul]
  refine exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  push_cast
  ring

/-- The log-parameters of a flattening are a combinatorial flattening. -/
theorem isCombinatorialFlattening_logParam (F : Flattening) :
    IsCombinatorialFlattening F.z.1 F.logParam := by
  obtain ⟨⟨z, h0, h1⟩, p, q⟩ := F
  have h1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hw (a b : ℂ) : exp (-a - b) ^ 2 = (exp a ^ 2)⁻¹ * (exp b ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, exp_add, exp_neg, exp_neg, mul_pow, inv_pow, inv_pow]
  obtain ⟨m, hm⟩ := exists_eq_log_add (w := -log (1 - z) + q * π * I) (one_div_ne_zero h1')
    (by rw [exp_add_int_sq, exp_neg, exp_log h1', one_div])
  obtain ⟨r, hr⟩ := exists_eq_log_add
    (w := -(log z + p * π * I) - (-log (1 - z) + q * π * I)) (c := 1 - 1 / z)
    (by rw [one_sub_div h0]; exact div_ne_zero (sub_ne_zero.2 h1) h0)
    (by
      rw [hw, exp_add_int_sq, exp_add_int_sq, exp_neg, exp_log h1', exp_log h0]
      field_simp
      ring)
  exact ⟨⟨p, m, r, rfl, hm, hr⟩, by simp [Flattening.logParam]⟩

/-- **Flattenings are combinatorial flattenings**: a flattening is the same as an ideal simplex,
given by its parameter, with a combinatorial flattening of it, the triple of log-parameters. -/
theorem exists_equiv :
    ∃ e : Flattening ≃ {x : PreBloch.Shape × (Fin 3 → ℂ) // IsCombinatorialFlattening x.1.1 x.2},
      ∀ F, (e F).1 = (F.z, F.logParam) := by
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hint {a : ℂ} {m n : ℤ} (h : a + m * π * I = a + n * π * I) : m = n := by
    have h' : (m : ℂ) * (π * I) = n * (π * I) := by linear_combination h
    exact_mod_cast mul_right_cancel₀ hpi h'
  refine ⟨Equiv.ofBijective (fun F => ⟨(F.z, F.logParam), isCombinatorialFlattening_logParam F⟩)
    ⟨fun F G h => ?_, ?_⟩, fun _ => rfl⟩
  · obtain ⟨z, p, q⟩ := F
    obtain ⟨z', p', q'⟩ := G
    obtain ⟨rfl, hw⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain rfl : p = p' := hint (congrFun hw 0)
    obtain rfl : q = q' := hint (congrFun hw 1)
    rfl
  · rintro ⟨⟨⟨z, h0, h1⟩, w⟩, ⟨p, q, r, hp, hq, -⟩, hs⟩
    have h1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    obtain ⟨m, hm⟩ := exists_eq_log_add (w := -log (1 - z)) (one_div_ne_zero h1')
      (by rw [exp_neg, exp_log h1', one_div])
    refine ⟨⟨⟨z, h0, h1⟩, p, q - m⟩, Subtype.ext (Prod.ext rfl (funext fun i => ?_))⟩
    have e0 : log z + p * π * I = w 0 := hp.symm
    have e1 : -log (1 - z) + ((q - m : ℤ) : ℂ) * π * I = w 1 := by
      push_cast
      linear_combination hm - hq
    fin_cases i
    · exact e0
    · exact e1
    · change -(log z + p * π * I) - (-log (1 - z) + ((q - m : ℤ) : ℂ) * π * I) = w 2
      rw [e0, e1]
      linear_combination -hs

end Checks.CombinatorialFlattening

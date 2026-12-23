import Canon.Diagram.RationalTangle
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The value of a continued fraction as a reduced fraction

Numerator and denominator of the value of a continued fraction are coprime, so they are those of
any reduced fraction with the same value, up to a common sign.

## Main results

* `Diagram.isCoprime_fraction`
* `Diagram.exists_units_fraction_eq`
-/

namespace Diagram

/-- The two entries of the value of a continued fraction are coprime. -/
theorem isCoprime_fraction (l : List ℤ) : IsCoprime (fraction l).1 (fraction l).2 := by
  induction l with
  | nil => exact isCoprime_one_left
  | cons a l ih =>
    simpa [fraction, add_comm, mul_comm] using ih.symm.add_mul_left_left a

/-- If the value of a continued fraction equals the reduced fraction `p / q`, `p ≠ 0`, then its
entries are `σ p` and `σ q` for a sign `σ`. -/
theorem exists_units_fraction_eq {l : List ℤ} {p q : ℤ} (hp : p ≠ 0) (hpq : IsCoprime p q)
    (h : (fraction l).1 * q = (fraction l).2 * p) :
    ∃ σ : ℤˣ, fraction l = ((σ : ℤ) * p, (σ : ℤ) * q) := by
  have h1 : (fraction l).1 ∣ p := (isCoprime_fraction l).dvd_of_dvd_mul_left ⟨q, h.symm⟩
  have h2 : p ∣ (fraction l).1 := hpq.dvd_of_dvd_mul_right ⟨(fraction l).2, by rw [h, mul_comm]⟩
  obtain ⟨σ, hσ⟩ := associated_of_dvd_dvd h2 h1
  refine ⟨σ, Prod.ext (by rw [← hσ, mul_comm]) (mul_left_cancel₀ hp ?_)⟩
  linear_combination -h + q * hσ.symm

end Diagram

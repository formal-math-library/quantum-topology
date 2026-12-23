import Canon.Braid.ExponentSum
import Canon.Burau.Basic
import Canon.Lemmas.Burau.Laurent

/-!
# The Alexander polynomial of a closed braid

The Alexander polynomial of the closure of a braid `β` on `m` strands is the quotient of the
determinant of `ρ̄(β) - 1`, for the reduced Burau matrix `ρ̄(β)`, by `1 + t + ⋯ + t^(m-1)`. An
Alexander polynomial is only defined up to a factor `± t^k`; for a knot the factor is fixed by
the conditions `Δ(t⁻¹) = Δ(t)` and `Δ(1) = 1`.

## Main definitions

* `Burau.alexanderQuotient β`: the Alexander polynomial of the closure of the braid `β`, as
  the quotient of the determinant of `ρ̄(β) - 1` by `1 + t + ⋯ + t^(m-1)`.
* `Burau.alexander β`: the normalised Alexander polynomial of the closure of the braid `β`.

## Main statements

* `Burau.existsUnique_sum_range_T_mul_eq_det`: the quotient exists and is unique, for a braid
  on at least one strand.

The properties of these notions are proved in `Canon.Lemmas.Burau`.
-/

open LaurentPolynomial

namespace Burau

/-- The determinant of `ρ̄(β) - 1`, for the reduced Burau matrix `ρ̄(β)` of a braid `β` on
`m ≥ 1` strands, is divisible by `1 + t + ⋯ + t^(m-1)` in the ring of integral Laurent
polynomials, and the quotient is unique: exactly one Laurent polynomial `Δ` satisfies
`(1 + t + ⋯ + t^(m-1)) · Δ = det(ρ̄(β) - 1)`. -/
theorem existsUnique_sum_range_T_mul_eq_det {m : ℕ} (hm : m ≠ 0) (β : Braid.BraidGroup m) :
    ∃! Δ : LaurentPolynomial ℤ, (∑ j ∈ Finset.range m, T (j : ℤ)) * Δ =
      Matrix.det ((reducedBurau m β :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hρ : ∀ i : Fin n, ((reducedBurau (n + 1)) (Braid.BraidGroup.σ (n := n + 1) i)).val =
      reducedMat (T 1) i := fun i => by
    rw [reducedBurau, Braid.BraidGroup.lift_σ]
    rfl
  have key := sum_range_T_mul_eq_det_sub_one (reducedBurau (n + 1)) hρ β
  exact ⟨_, key, fun Δ h =>
    mul_left_cancel₀ (sum_range_T_ne_zero (Nat.succ_pos n)) (h.trans key.symm)⟩

/-- The Alexander polynomial of the closure of a braid `β` on `m` strands, computed from the
reduced Burau matrix `ρ̄(β)` of the braid: the quotient of the determinant of `ρ̄(β) - 1` by
`1 + t + ⋯ + t^(m-1)`, that is the Laurent polynomial `Δ` with
`(1 + t + ⋯ + t^(m-1)) · Δ = det(ρ̄(β) - 1)`. For `m ≥ 1` there is exactly one such `Δ`, by
`Burau.existsUnique_sum_range_T_mul_eq_det`.

See more: birman-brendle-braids-survey p.47
Convention: the fraction is exact division in the integral Laurent polynomials, the quotient `Δ` being given by `(1 + t + ⋯ + t^(m-1)) · Δ = det(ρ̄(β) - 1)`; on no strand, `m = 0`, a case the source does not treat, the divisor is `0`, no such `Δ` exists, and the value is `1`.
-/
noncomputable def alexanderQuotient {m : ℕ} (β : Braid.BraidGroup m) : LaurentPolynomial ℤ :=
  if hm : m = 0 then 1
  else Exists.choose
    (existsUnique_sum_range_T_mul_eq_det hm β :
      ∃! Δ : LaurentPolynomial ℤ, (∑ j ∈ Finset.range m, T (j : ℤ)) * Δ =
        Matrix.det ((reducedBurau m β :
          Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) - 1))

open Classical in
/-- The normalised Alexander polynomial of the closure of a braid `β` on `m` strands. The
Alexander polynomial `Burau.alexanderQuotient β` of the closure is determined only up to a
factor `± t^k`, a unit of the ring of integral Laurent polynomials. If exactly one of its
multiples `Δ` by a unit satisfies `Δ(t⁻¹) = Δ(t)` and `Δ(1) = 1`, as is the case when the
closure is a knot, the value is this `Δ`. Otherwise the value is `(-1)^(m-1) t^((m-1-e)/2)`
times `Burau.alexanderQuotient β`, where `e` is the exponent sum of `β` and the exponent is
rounded down.

See more: costantino-6j-hyperbolic-volume p.15
See more: birman-brendle-braids-survey p.47
Convention: the knot is the closure of the braid `β`, and its Alexander polynomial, determined up to factors `± t^k`, is `Burau.alexanderQuotient β`; where no unique multiple is normalised (closures with several components) the value is `(-1)^(m-1) t^⌊(m-1-e)/2⌋` times the quotient, `e` the exponent sum.
-/
noncomputable def alexander {m : ℕ} (β : Braid.BraidGroup m) : LaurentPolynomial ℤ :=
  if h : ∃! Δ : LaurentPolynomial ℤ, Associated Δ (alexanderQuotient β) ∧
      LaurentPolynomial.invert Δ = Δ ∧ LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1
  then h.choose
  else (-1) ^ (m - 1) *
    T ((((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) / 2) *
      alexanderQuotient β

end Burau

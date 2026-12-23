/-
Gopakumar–Vafa invariants of a family of Gromov–Witten numbers.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.NumberTheory.Divisors

/-!
# Gopakumar–Vafa invariants

For a Calabi–Yau threefold with one curve class, numbers `N g d` indexed by genus and degree are
rewritten through the multiple-cover formula

`∑ g, N g d λ ^ (2g - 2) = ∑ h, ∑ k ∣ d, n h (d / k) / k * (2 sin (kλ / 2)) ^ (2h - 2)`

in the field of Laurent series in the string coupling `λ`. The numbers `n h e` are the
Gopakumar–Vafa invariants.

## Main definitions

* `GromovWitten.genusSeries`: the free energy `∑ g, F g * λ ^ (2g - 2)`.
* `GromovWitten.twoSinHalf`: the series `2 sin (kλ / 2)`.
* `GromovWitten.IsGopakumarVafaFamily`: `n` are the Gopakumar–Vafa invariants of `N`.
-/

noncomputable section

namespace GromovWitten

/-- The **free energy** `∑ g, F g * λ ^ (2g - 2)` with free energy `F g` in genus `g`, as a Laurent
series in the string coupling `λ`. In Gromov–Witten theory `F g` is the series
`∑ Q, N g Q * e^(-Q·t)` over the curve classes `Q`, where `N g Q` is the genus `g` invariant of
connected curves in the class `Q`. The numbers `F g = N g Q` of a single class `Q` give the
coefficient of `e^(-Q·t)` in the free energy. The series of possibly disconnected curves is the
exponential of the free energy.

Convention: any sequence of terms `F g`; connected invariants, so `g ≥ 0`; one class at a time comes without its weight `e^(-t)`.
See more: akmv-topological-vertex p.33
See more: ooguri-vafa-knot-invariants-topological p.8
See more: standard textbooks -/
def genusSeries {R : Type*} [Semiring R] (F : ℕ → R) : LaurentSeries R :=
  HahnSeries.single (-2) 1 *
    HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun m => if Even m then F (m / 2) else 0)

/-- The expansion of `2 sin (kλ / 2)` in powers of `λ`.

See more: standard textbooks -/
def twoSinHalf (k : ℕ) : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ
    (PowerSeries.C 2 * PowerSeries.rescale ((k : ℚ) / 2) (PowerSeries.sin ℚ))

/-- The contribution of genus `h` to degree `d` in the multiple-cover formula:
`∑ k ∣ d, n h (d / k) / k * (2 sin (kλ / 2)) ^ (2h - 2)`. -/
def multipleCoverTerm (n : ℕ → ℕ → ℚ) (d h : ℕ) : LaurentSeries ℚ :=
  ∑ k ∈ d.divisors,
    HahnSeries.C (n h (d / k) / k) * twoSinHalf k ^ (2 * (h : ℤ) - 2)

/-- The numbers `n h e`, for `h ≥ 0` and `e ≥ 1`, are the **Gopakumar–Vafa invariants** of the
numbers `N g d`, for `g ≥ 0` and `d ≥ 1`: in every degree `d ≥ 1` the genus series of `N` equals
`∑ h, ∑ k ∣ d, n h (d / k) / k * (2 sin (kλ / 2)) ^ (2h - 2)`. The sum over `h` is taken
coefficient by coefficient, only finitely many `h` meeting each power of `λ`. The values at
`d = 0` and `e = 0` do not enter.

See more: ooguri-vafa-knot-invariants-topological p.8
See more: Gopakumar–Vafa, M-theory and topological strings II (1998), multiple-cover formula
Convention: one curve class and its multiples, compared coefficient by coefficient in `e^(-t)`. -/
def IsGopakumarVafaFamily (N n : ℕ → ℕ → ℚ) : Prop :=
  ∀ d, 0 < d → ∀ m : ℤ,
    (genusSeries fun g => N g d).coeff m = ∑ᶠ h : ℕ, (multipleCoverTerm n d h).coeff m

end GromovWitten

/-
The free energy of the coloured invariants of a link, the BPS functions and the BPS numbers.
-/
import Canon.Homfly.TwoVariableField
import Canon.SymmetricFunction.Character
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The functions of Labastida, Mariño, Ooguri and Vafa

The symmetric functions in the families `x^α` are series in the power sums, the variable with
index `(α, m)` standing for `p_(m+1)(x^α)`; so `(x^α)^d` sends it to `p_(d(m+1))(x^α)`.

## Main definitions

* `LMOV.IsFreeEnergyFamily W f`: the functions `f` are those of the logarithm of the generating
  series of `W`.
* `LMOV.transitionCoefficient A B`: the coefficient `M_(AB)`.
* `LMOV.IsBPSFamily f P`: the functions `P` are those with `f_A = ∑ P_B ∏ M_(A^α B^α)`.
* `LMOV.IsBPSNumbers P N`: the numbers `N` are the coefficients of the genus expansion of `P`.
-/

noncomputable section

namespace LMOV

open Homfly SymmetricFunction

variable {k : ℕ}

/-- The product `∏_α s_(A α)((x^α)^d)` as a polynomial in the power sums of the families. -/
def schurProduct (d : ℕ) (A : Fin k → YoungDiagram) :
    MvPolynomial (Fin k × ℕ) AQField :=
  ∏ i, specializePowerSum (fun j => MvPolynomial.X (i, d * j - 1)) (schur ℚ (A i))

/-- The generating series `∑_A W_A ∏_α s_(A α)(x^α)` over all tuples of partitions; each
coefficient is a finite sum. -/
def partitionFunction (W : (Fin k → YoungDiagram) → AQField) :
    MvPowerSeries (Fin k × ℕ) AQField :=
  fun n => ∑ᶠ A : Fin k → YoungDiagram, W A * (schurProduct 1 A).coeff n

/-- The series `∑_(d ≥ 1) ∑_A (1/d) f_A(q^d, t^d) ∏_α s_(A α)((x^α)^d)`; for `f` zero at the
empty tuple each coefficient is a finite sum. -/
def plethysticSum (f : (Fin k → YoungDiagram) → AQField) :
    MvPowerSeries (Fin k × ℕ) AQField :=
  fun n => ∑ᶠ (d : ℕ) (A : Fin k → YoungDiagram),
    if d = 0 then 0 else (d : AQField)⁻¹ * AQField.adams d (f A) * (schurProduct d A).coeff n

/-- The functions `f_A(q, t)`, for tuples `A` of partitions not all empty, are the ones that
factorise the generating series `Z = ∑_A W_A(q, t) ∏_α s_(A^α)(x^α)`:
`log Z = ∑_(d ≥ 1) ∑_(A ≠ 0) (1/d) f_A(q^d, t^d) ∏_α s_(A^α)((x^α)^d)`.

See more: liu-peng-proof-labastida-marino p.3
See more: liu-peng-proof-labastida-marino p.11
Convention: written as `Z = exp` of the right side, so a family exists only for `W` equal to `1` at the empty tuple; the value of `f` there is fixed as `0`; the series are taken in the power sums; `a` is `t^(1/2)` and `q` is the source's `q^(1/2)`, both raised to the `d`-th power. -/
def IsFreeEnergyFamily (W f : (Fin k → YoungDiagram) → AQField) : Prop :=
  f (fun _ => ⊥) = 0 ∧
    partitionFunction W = (PowerSeries.exp AQField).subst (plethysticSum f)

/-- The coefficient `M_(AB)(q) = ∑_μ χ_A(C_μ) χ_B(C_μ) / z_μ ∏_j (q^(-μ_j/2) - q^(μ_j/2))`, the
sum over the partitions `μ` of the common size of `A` and `B`.

See more: liu-peng-proof-labastida-marino p.3
Convention: `q` of `ℚ(a, q)` is the source's `q^(1/2)`; the value is `0` when `A` and `B` differ in size, and `1` when both are empty. -/
def transitionCoefficient (A B : YoungDiagram) : AQField :=
  ∑ μ ∈ (powerSumExpansion A).support,
    algebraMap ℚ AQField
        (symmetricCharacter A μ * symmetricCharacter B μ / cycleTypeCentralizer μ) *
      μ.prod fun m e => (((AQField.q ^ (m + 1))⁻¹ : AQFieldˣ) - (AQField.q : AQField) ^ (m + 1)) ^ e

/-- The functions `P_B(q, t)`, for tuples `B` of partitions not all empty, are those with
`f_A = ∑_B P_B ∏_α M_(A^α B^α)(q)` for every such tuple `A`, the sum over the tuples `B` with
`|B^α| = |A^α|` for every `α`.

See more: liu-peng-proof-labastida-marino p.3
See more: liu-peng-proof-labastida-marino p.11
Convention: the value at the empty tuple is fixed as `0`. -/
def IsBPSFamily (f P : (Fin k → YoungDiagram) → AQField) : Prop :=
  P (fun _ => ⊥) = 0 ∧
    ∀ A : Fin k → YoungDiagram, A ≠ (fun _ => ⊥) →
      f A = ∑ᶠ B : Fin k → YoungDiagram, P B * ∏ i, transitionCoefficient (A i) (B i)

/-- The variable `z = q^(1/2) - q^(-1/2)`. -/
def genusVariable : AQField :=
  (AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField)

/-- The numbers `N (g, j) = N_(g, j/2)` are the BPS numbers of a function `P = P_B`, the coefficients
of its expansion `P = ∑_(g ≥ 0) ∑_Q N_(g,Q) z^(2g-2) t^Q` over all genera `g` and all `Q ∈ (1/2)ℤ`.
This is its series in powers of `z` at `q = 1`, where `z` is zero: for every `G` the terms of genus
less than `G` leave `z^(2G-2)` times a fraction whose denominator is not divisible by `q - 1`.

See more: liu-peng-proof-labastida-marino p.3
Convention: the series is taken at `q^(1/2) = 1`; for each genus only finitely many `Q` have a nonzero number; `j = 2Q` is the exponent of `a = t^(1/2)`; only even powers of `z` occur, so its sign plays no part; the numbers are a priori rational. -/
def IsBPSNumbers (P : AQField) (N : ℕ × ℤ → ℚ) : Prop :=
  (∀ g, {j | N (g, j) ≠ 0}.Finite) ∧
    ∀ G : ℕ, ∃ p r : MvPolynomial (Fin 2) ℚ, ¬ MvPolynomial.X 1 - 1 ∣ r ∧
      P * genusVariable ^ 2 =
        ∑ g ∈ Finset.range G, (∑ᶠ j : ℤ, algebraMap ℚ AQField (N (g, j)) *
          ((AQField.a ^ j : AQFieldˣ) : AQField)) * genusVariable ^ (2 * g) +
        genusVariable ^ (2 * G) * (algebraMap _ AQField p / algebraMap _ AQField r)

end LMOV

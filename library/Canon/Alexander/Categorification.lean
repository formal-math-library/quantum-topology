import Canon.Alexander.NormalizedPolynomial
import Canon.Knot.Complement
import Canon.Knot.Sphere
import Mathlib.RingTheory.LaurentSeries

/-!
# Categorifications of `Δ_K(t) / (1 - t) ^ 2`

For a knot `K` of the three-sphere with symmetrised Alexander polynomial `Δ_K`, the quotient
`Δ_K(t) / (1 - t) ^ 2` expands as a formal Laurent series `∑ c_k t ^ k` with integral
coefficients. A categorification of it is a graded abelian group whose columns have the numbers
`c_k` as their Euler characteristics.

## Main definitions

* `Knot.Link.IsAlexanderCategorification K H`: the family `H k ε` of abelian groups, with a
  column `k : ℤ` and a parity `ε : ZMod 2`, is a categorification of `Δ_K(t) / (1 - t) ^ 2`.

The expansion itself is the helper `Alexander.doublePoleExpansion`.
-/

open scoped LaurentPolynomial Manifold

namespace Alexander

/-- The expansion of `Δ(t) / (1 - t) ^ 2` in the ring `ℤ⸨t⸩` of formal Laurent series, for an
integral Laurent polynomial `Δ`: the product of the Laurent series with the coefficients of `Δ`
and the power series `∑ (n + 1) t ^ n`, the inverse of `(1 - t) ^ 2`. -/
noncomputable def doublePoleExpansion (Δ : ℤ[T;T⁻¹]) : LaurentSeries ℤ :=
  HahnSeries.ofFinsupp Δ.coeff *
    HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)

end Alexander

namespace Knot.Link

/-- The family `H` of abelian groups, with a column `k : ℤ` and a parity `ε : ZMod 2`, is a
categorification of `Δ_K(t) / (1 - t) ^ 2` for the knot `K` of the three-sphere. Here `Δ_K` is
the symmetrised Alexander polynomial of `K`, and `Δ_K(t) / (1 - t) ^ 2 = ∑ c_k t ^ k` is the
expansion as a formal Laurent series in `t`, with `1 / (1 - t) ^ 2 = ∑ (n + 1) t ^ n`. The
conditions are: every group `H k ε` is finitely generated, and for every `k` the Euler
characteristic `rank (H k 0) - rank (H k 1)` of the column `k` is `c_k`. The graded group
categorifying the series is the direct sum of the groups `H k ε`, graded by `ℤ × ZMod 2`.

See more: ohtsuki-problems-invariants p.18
See more: ohtsuki-problems-invariants p.18
Convention: `Δ_K` is the normalised Alexander polynomial of the complement of `K` (`Δ(t⁻¹) = Δ(t)`, `Δ(1) = 1`); the graded group is given by its pieces `H k ε`; any such family counts, and no Floer homology is singled out. -/
def IsAlexanderCategorification
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (H : ℤ → ZMod 2 → Type*) [∀ k ε, AddCommGroup (H k ε)] : Prop :=
  (∀ k ε, Module.Finite ℤ (H k ε)) ∧
    ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
      ∀ k : ℤ, (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) =
        (Alexander.doublePoleExpansion Δ).coeff k

end Knot.Link

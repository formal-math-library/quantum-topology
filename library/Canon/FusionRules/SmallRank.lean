import Mathlib.Data.Fin.VecNotation

/-!
# Fusion rules of the modular categories of small rank

The fusion rules of five unitary modular categories of rank at most four, as explicit tables.
A table `N : Fin n → Fin n → Fin n → ℕ` gives, for labels `i` and `j`, the row `N i j` of the
multiplicities with which the labels occur in the product of `i` and `j`; the label `0` is the
trivial one.

* `FusionRules.fibonacci`: the Fibonacci rules `τ² = 1 + τ`.
* `FusionRules.a15Half`: the rules of the integer-spin part of `SU(2)` at level 5.
* `FusionRules.a17Half`: the rules of the integer-spin part of `SU(2)` at level 7.
* `FusionRules.a13`: the rules of `SU(2)` at level 3.
* `FusionRules.fibFib`: the rules of the product of two Fibonacci categories.
-/

namespace FusionRules

/-- The Fibonacci fusion rules on the labels `1, τ`: the product of `τ` with itself is `1 + τ`.
The entry `fibonacci i j l` is the multiplicity of the label `l` in the product of `i` and `j`.

See more: rowell-stong-wang-classification-mtc p.36
Convention: the label `0` is the trivial label `1` and the label `1` is `τ`. -/
def fibonacci : Fin 2 → Fin 2 → Fin 2 → ℕ :=
  ![![![1, 0], ![0, 1]],
    ![![0, 1], ![1, 1]]]

/-- The fusion rules of the modular category `(A₁, 5)_{1/2}` on the labels `1, α, β`:
`α² = 1 + β`, `αβ = α + β` and `β² = 1 + α + β`. The entry `a15Half i j l` is the multiplicity of
the label `l` in the product of `i` and `j`.

See more: rowell-stong-wang-classification-mtc p.38
Convention: the labels `0`, `1`, `2` are `1`, `α`, `β` in this order. -/
def a15Half : Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![1, 0, 1], ![0, 1, 1]],
    ![![0, 0, 1], ![0, 1, 1], ![1, 1, 1]]]

/-- The fusion rules of the modular category `(A₁, 7)_{1/2}` on the labels `1, α, ω, ρ`:
`α² = 1 + ω`, `αω = α + ρ`, `αρ = ω + ρ`, `ω² = 1 + ω + ρ`, `ωρ = α + ω + ρ` and
`ρ² = 1 + α + ω + ρ`. The entry `a17Half i j l` is the multiplicity of the label `l` in the
product of `i` and `j`.

See more: rowell-stong-wang-classification-mtc p.40
Convention: the labels `0`, `1`, `2`, `3` are `1`, `α`, `ω`, `ρ` in this order. -/
def a17Half : Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]],
    ![![0, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 1], ![0, 1, 1, 1]],
    ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]]]

/-- The fusion rules of the modular category `(A₁, 3)`, quantum `SU(2)` at level 3, on the labels
`1, φ, τ, s` of spins `0, 1/2, 1, 3/2`: `φ² = 1 + τ`, `φτ = φ + s`, `φs = τ`, `τ² = 1 + τ`,
`τs = φ` and `s² = 1`. These are the rules of the product of the Fibonacci rules for `τ` with the
rules `s² = 1`, with `φ = τs`. The entry `a13 i j l` is the multiplicity of the label `l` in the
product of `i` and `j`.

See more: rowell-stong-wang-classification-mtc p.43
See more: rowell-stong-wang-classification-mtc p.34
Convention: the label `i` has spin `i/2`, so the labels `0`, `1`, `2`, `3` are `1`, `φ`, `τ`, `s` in this order. -/
def a13 : Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]],
    ![![0, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]],
    ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]]

/-- The fusion rules of the product `Fib × Fib` of two Fibonacci categories, on the labels
`1, X, Y, Z` where `X = τ × 1`, `Y = 1 × τ` and `Z = τ × τ`: `X² = 1 + X`, `XY = Z`, `XZ = Y + Z`,
`Y² = 1 + Y`, `YZ = X + Z` and `Z² = 1 + X + Y + Z`. The entry `fibFib i j l` is the multiplicity
of the label `l` in the product of `i` and `j`.

See more: rowell-stong-wang-classification-mtc p.34
Convention: the labels `0`, `1`, `2`, `3` are `1`, `τ × 1`, `1 × τ`, `τ × τ` in this order. -/
def fibFib : Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]],
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]],
    ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 1, 1, 1]]]

end FusionRules

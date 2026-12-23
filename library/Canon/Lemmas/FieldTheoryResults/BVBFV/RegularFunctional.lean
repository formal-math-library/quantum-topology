/-
Regular functionals of composite fields, as the source writes them.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.Interpolation
import Canon.FieldTheoryResults.BVBFV.BoundedOrder

/-!
# Regular functionals

A regular functional of Cattaneo, Mnev and Reshetikhin is a linear combination of integrals over
configurations of points of the boundary.  The integrand is the product of composite fields, each
taken at one of the points, and of a form on the compactified configurations that depends on the
residual fields.  This file says which formal functional such an integral is, and defines the span
of these functionals and the formal sums of its members.

## Main definitions

* `FieldTheoryResults.BVBFV.expressionValue`: the value on fields of an integral expression.
* `FieldTheoryResults.BVBFV.IsExpression`: the functional of an integral expression.
* `FieldTheoryResults.BVBFV.regularFunctionals`: the regular functionals.
* `FieldTheoryResults.BVBFV.IsFormalSum`: formal sums of functionals.
-/

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- The exponent of the Koszul sign that puts entries of the degrees `u` in the order of their
places: the sum over the pairs that change their order of the products of the degrees. -/
def matchingExponent {k k' : ℕ} (π : Fin k' ≃ Fin k) (u : Fin k' → ℤ) : ℤ :=
  ∑ b, ∑ b', if b < b' ∧ π b' < π b then u b * u b' else 0

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- An **integral expression in composite fields** is the integral, over the configurations of `m`
points of `N`, of a form `L` times the product of the composite fields `[𝔸^I]` or `[𝔹_I]` of `k`
multi-indices `I`, each of them taken at the point `place`.  This is its value on fields
`x₁, …, xₖ'`: the coefficient of the product `t₁ ⋯ tₖ'` of their parameters in the expression at the
field `t₁ x₁ + ⋯ + tₖ' xₖ'`.  Each factor of the expression takes one of the fields, in all possible
ways, with the Koszul sign of the parameters.  The composite field of a multi-index, at a field of
another word, is the share with sign of the permutations of the index that give this word.  The sum
of these values over all lists of `k` summands of one field with even parameters is `k!` times the
integral with the composite fields of this field: `FieldTheoryResults.BVBFV.sum_expressionValue_of_even`.

See more: cmr-perturbative-quantum-gauge p.53
Convention: the points of both parts of the boundary are numbered together, each field vanishing off its part; the parameters stand on the left. -/
def expressionValue (oN : Manifold.Orientation (𝓡 n) N) {k m d : ℕ} (I : Fin k → WordKind ι)
    (place : Fin k → Fin m) (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) {k' : ℕ}
    (c : Fin k' → WordKind ι) : FieldFunction n N aPart c := fun q β =>
  ∑ π : Fin k' ≃ Fin k,
    (((matchingExponent π fun b =>
      compositeDegree n (c b).1 (c b).2.1.length - (q b : ℤ)).negOnePow : ℤˣ) : ℤ) *
    (∏ a, wordWeight n (I a).1 (I a).2.1.get (c (π.symm a))) *
    placedValue oN place L (fun a => c (π.symm a)) (fun a => q (π.symm a)) fun a => β (π.symm a)

/-- The formal functional `F` of residual and composite fields is the **functional of an integral
expression** whose form `E L` depends on the residual fields: on residual variables followed by
composite fields it is the value of the function `E` times that of the integral. -/
def IsExpression (oN : Manifold.Orientation (𝓡 n) N) {k m d : ℕ}
    (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (I : Fin k → WordKind ι) (place : Fin k → Fin m)
    (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ) : Prop :=
  F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ ∧
    ∀ (r : List ((Bool × ι × ρ) × ℝ)) {k' : ℕ} (c : Fin k' → WordKind ι) (q : Fin k' → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      F (variableList r (fun a => (c a).inDegree (q a)) β) =
        E r * expressionValue oN I place L c q β

variable (ι ρ aPart deg) in
/-- The **regular functionals**: the linear combinations of integral expressions in composite fields
whose forms are smooth on the compactified configurations and depend on the residual fields.  Each
point may be asked to carry a field, and the points of the two parts of the boundary may be counted
apart, if forms are allowed that are left by integrating points out:
`FieldTheoryResults.BVBFV.regularFunctionals_eq_span_parts`.

See more: cmr-perturbative-quantum-gauge p.53
See more: cmr-perturbative-quantum-gauge p.54
Convention: points without a field are allowed, as in the formula of the source; p.54 integrates them out. -/
def regularFunctionals (oN : Manifold.Orientation (𝓡 n) N) :
    Submodule ℂ (List (compositeSpace n N ι ρ aPart deg).Point → ℂ) :=
  Submodule.span ℂ {F | ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m d : ℕ)
    (I : Fin k → WordKind ι) (place : Fin k → Fin m)
    (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ), IsSmoothOnCompactification L ∧
    IsExpression oN E I place L F}

/-- The functional `F`, with formal Laurent series in `ħ` as values, is a **formal sum** of members
of the space `S` of functionals.  It has a component for each number of residual variables and
letters, and each component is a Laurent series in `ħ` with coefficients in `S`.

See more: cmr-perturbative-quantum-gauge p.42
Convention: one component for each total number of residual variables and letters of both kinds. -/
def IsFormalSum (S : Submodule ℂ (List (compositeSpace n N ι ρ aPart deg).Point → ℂ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) : Prop :=
  ∀ w : ℤ, ∃ e₀ : ℤ, ∀ e : ℤ, ∃ G ∈ S, (e < e₀ → G = 0) ∧
    ∀ l, listWeight l = w → (F l).coeff e = G l

end FieldTheoryResults.BVBFV

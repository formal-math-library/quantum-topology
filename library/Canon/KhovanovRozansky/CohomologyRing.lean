/-
The graded truncated polynomial algebra attached to an unmarked circle in Khovanov–Rozansky
homology.
-/
import Canon.Lemmas.KhovanovRozansky.TruncatedPolynomialGrading
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The graded algebra `A = ℚ[X]/(Xⁿ)` of Khovanov and Rozansky

Khovanov and Rozansky attach to an oriented circle without marks the algebra
`A = H^*(ℂP^{n-1}, ℚ) = ℚ[X]/(Xⁿ)`, graded with `X` in degree `2`, with its unit map
`ι : ℚ → A`, and identify the Milnor ring of the potential `x^{n+1}`, graded with `x` in degree
`2`, with it; for `n = 2` it is the cohomology ring of the 2-sphere.  The ring is Mathlib's
`AdjoinRoot (X ^ n)`.

## Main definitions

* `KhovanovRozansky.CohomologyRing n`: the algebra `ℚ[X]/(Xⁿ)`, its grading with `X` in degree
  `2`, the unit map, the grading of the Milnor ring of `x^{n+1}` with `x` in degree `2` and the
  graded isomorphism of the Milnor ring with the algebra; `(CohomologyRing n).1` is the algebra
  and `(CohomologyRing n).2.1.1 d` its part of degree `d`.
* `KhovanovRozansky.CohomologyRing.evenPowerSpan f`: the spans of the powers of the class of `X`
  in `ℚ[X]/(f)`, by twice the exponent; both gradings are of this form.
-/

namespace KhovanovRozansky

open Polynomial

/-- The grading of a quotient `ℚ[X]/(f)` by twice the exponent: the part of degree `d` is the span
of the powers `Xⁱ` of the class of `X` with `2 i = d`, so that `X` has degree `2`. -/
noncomputable def CohomologyRing.evenPowerSpan (f : ℚ[X]) (d : ℤ) : Submodule ℚ (AdjoinRoot f) :=
  Submodule.span ℚ {a | ∃ i : ℕ, 2 * (i : ℤ) = d ∧ a = AdjoinRoot.root f ^ i}

/-- The graded algebra `A = ℚ[X]/(Xⁿ)`, the rational cohomology ring of the complex projective
space of complex dimension `n - 1`, with the unit map `ι : ℚ → A` and the identification of the
graded Milnor ring of `x^{n+1}` with `A`, as Khovanov and Rozansky use it.  There are five
components.  The first is the algebra: Mathlib's quotient `AdjoinRoot (X ^ n)` of `ℚ[X]`, as a
commutative `ℚ`-algebra.  The second is its grading, a family of subspaces that makes it a
`ℤ`-graded algebra: the part of degree `d`, `(CohomologyRing n).2.1.1 d`, is the span of the
powers `Xⁱ` of the generator with `2 i = d`, so that `X` has degree `2`, the part of degree `2 i`
is the line of `Xⁱ` for `i < n`, and the other parts are zero.  The third is the unit map
`q ↦ q · 1`.  The fourth is the grading of the Milnor ring `ℚ[x]/((n + 1) xⁿ)`, the quotient by
the derivative of `x^{n+1}`, with `x` in degree `2`: its part of degree `d` is the span of the
powers `xⁱ` with `2 i = d`.  The fifth is the isomorphism of graded algebras from the Milnor ring
to `A` that takes `x` to `X`: an element of the Milnor ring has degree `d` exactly when its image
has.  For `n = 2` the algebra is the rational cohomology ring of the 2-sphere.

See more: khovanov-rozansky-matrix-factorizations-i p.40
See more: khovanov-rozansky-matrix-factorizations-i p.40
Convention: for `n = 0`, outside the source's range `n ≥ 1`, the two rings are zero, and so are all their parts. -/
noncomputable def CohomologyRing (n : ℕ) :
    CommAlgCat.{0} ℚ ×
      (Σ 𝒜 : {𝒜 : ℤ → Submodule ℚ (AdjoinRoot (X ^ n : ℚ[X])) // Nonempty (GradedAlgebra 𝒜)},
        (ℚ →ₐ[ℚ] AdjoinRoot (X ^ n : ℚ[X])) ×
        (Σ ℬ : {ℬ : ℤ → Submodule ℚ (AdjoinRoot (derivative (X ^ (n + 1) : ℚ[X]))) //
            Nonempty (GradedAlgebra ℬ)},
          {e : AdjoinRoot (derivative (X ^ (n + 1) : ℚ[X])) ≃ₐ[ℚ] AdjoinRoot (X ^ n : ℚ[X]) //
            e (AdjoinRoot.root _) = AdjoinRoot.root _ ∧ ∀ d a, a ∈ ℬ.1 d ↔ e a ∈ 𝒜.1 d})) :=
  ⟨CommAlgCat.of ℚ (AdjoinRoot (X ^ n : ℚ[X])),
    ⟨CohomologyRing.evenPowerSpan _, CohomologyRing.nonempty_gradedAlgebra_span_root_pow n _⟩,
    Algebra.ofId ℚ (AdjoinRoot (X ^ n : ℚ[X])),
    ⟨CohomologyRing.evenPowerSpan _,
      CohomologyRing.nonempty_gradedAlgebra_span_milnor_root_pow n _⟩,
    ⟨AdjoinRoot.algEquivOfAssociated ℚ _ _ (CohomologyRing.associated_derivative_X_pow n),
      AdjoinRoot.algEquivOfAssociated_root _ _ _,
      CohomologyRing.mem_span_milnor_root_pow_iff n _⟩⟩

end KhovanovRozansky

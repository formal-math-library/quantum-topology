/-
The augmentation polynomial in two variables.
-/
import Canon.AlgebraicSet.PurePart
import Canon.KnotContact.Augmentation

/-!
# The augmentation curve

* `KnotContact.augmentationVariety n w`: the pairs `(λ, μ)` in `(ℂˣ)²` at which the DGA with
  `U = V = 1` has an augmentation, in the conventions of Ng, where it contains the line `μ = -1`.
* `KnotContact.IsTwoVariableAugmentationPolynomial n w A`: `A` cuts out the components of greatest
  dimension of its closure where these are curves, and is `0` elsewhere.
-/

noncomputable section

namespace KnotContact

open MvPolynomial

/-- The augmentation variety in two variables of the knot that the braid word `w` closes to: the
set of the pairs `(λ, μ)` of non-zero numbers at which the framed knot DGA of Ng has an
augmentation to `ℂ`. It is not closed in `ℂ²` in general; it contains the line `μ = -1` less the
point `λ = 0`.

See more: ng-framed-knot-contact p.28
Convention: coordinate `0` is `λ`, coordinate `1` is `μ`; Ng's DGA of the pair is the one with `U`, `V` at `(λ, -μ, 1, 1)`, whose sign of `μ` is the opposite; the points lie in `(ℂˣ)²`; defined for knots, a word whose closure is no knot getting the empty set as a default. -/
def augmentationVariety (n : ℕ) (w : List (Fin (n - 1) × Bool)) : Set (Fin 2 → ℂ) :=
  {p | IsKnotWord n w ∧ ![p 0, -p 1, 1, 1] ∈ augmentationSet n w}

/-- The integer polynomial `A` in `(λ, μ)` is the augmentation polynomial in two variables of the
knot that the braid word `w` closes to: the closure is a knot and, if the components of greatest
dimension of the Zariski closure of the augmentation variety are curves, then `A` has coprime
coefficients and no repeated factor and its zero set is the union of these curves, so that neither
`λ` nor `μ` divides it; otherwise, that is if the closure is the whole plane or has no curve, `A`
is `0`. It is determined up to sign.

See more: ng-framed-knot-contact p.28
Convention: of the `ℂ`-multiples that Ng allows the one in `ℤ[λ, μ]` with coprime coefficients, unique up to sign, the curves being defined over `ℚ`; variable `0` is `λ`, `1` is `μ`; `A` is `0` where Ng leaves it undefined, in dimension 2 or with no curve; knots only, other words having no polynomial. -/
def IsTwoVariableAugmentationPolynomial (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (A : MvPolynomial (Fin 2) ℤ) : Prop :=
  IsKnotWord n w ∧
    ((((purePart ℂ 2 (augmentationVariety n w)).Nonempty ∨
        purePart ℂ 1 (augmentationVariety n w) = ∅) ∧ A = 0) ∨
      (purePart ℂ 2 (augmentationVariety n w) = ∅ ∧
        (purePart ℂ 1 (augmentationVariety n w)).Nonempty ∧
        (∀ d : ℤ, C d ∣ A → IsUnit d) ∧ Squarefree (map (Int.castRingHom ℂ) A) ∧
        zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) =
          purePart ℂ 1 (augmentationVariety n w)))

end KnotContact

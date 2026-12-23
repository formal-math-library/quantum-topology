/-
The coefficient ring of the Homfly skein theory.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.Defs

/-!
# The coefficient ring `Λ`

The Hecke algebras and the skein of the annulus are taken over `Λ = ℤ[x^±1, v^±1, s^±1]` with
every `s^r - s^-r`, `r ≥ 1`, made invertible.

* `Homfly.IsCoefficientRing x v s`: a ring with three units `x`, `v`, `s` is `Λ` with its three
  variables.
-/

noncomputable section

namespace Homfly

open MvPolynomial

/-- The ring `R` with the units `x`, `v`, `s` is the coefficient ring `Λ` of the framed Homfly
skein: the Laurent polynomials over `ℤ` in `x`, `v`, `s` with every `s^r - s^-r`, `r ≥ 1`, made
invertible. In other words, the map `ℤ[X₀, X₁, X₂] → R` with `X₀ ↦ x`, `X₁ ↦ v`, `X₂ ↦ s` is the
localisation that inverts the three variables and every `X₂^(2r) - 1`, which is `X₂^r` times
`X₂^r - X₂^-r`.

See more: morton-manchon-geometrical-relations-plethysms p.4
See more: aiston-morton-idempotents-hecke p.5
Convention: the first source has the two variables `v`, `s`; the writhe variable `x` of the second is adjoined as a further invertible variable, and `z` is `s - s^-1`. -/
def IsCoefficientRing {R : Type*} [CommRing R] (x v s : Rˣ) : Prop :=
  letI : Algebra (MvPolynomial (Fin 3) ℤ) R :=
    (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]).toAlgebra
  IsLocalization
    (Submonoid.closure (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
      Set.range fun r : ℕ => (X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1)) R

end Homfly

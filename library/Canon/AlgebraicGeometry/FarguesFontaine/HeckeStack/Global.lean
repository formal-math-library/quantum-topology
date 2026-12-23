import Canon.AlgebraicGeometry.FarguesFontaine.BunG.Pseudofunctor
import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions.Leg
import Canon.AlgebraicGeometry.FarguesFontaine.PerfectoidPair
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# The global Hecke stack

A point of the global Hecke stack is a pair of `G`-bundles on the Fargues–Fontaine curve `X_S` that
are identified away from a leg `D ⊂ X_S`, a Cartier divisor of degree one. The identification may
have poles along the leg.

The curve is the quotient of a space `Y_S` by Frobenius, and the leg has an equation `t` on `Y_S`
that Frobenius multiplies by `p`. So Frobenius acts on the functions on `Y_S` with poles along the
leg, the ring `𝒪(Y_S)[1/t]`.

## Main definitions

* `ComplementaryLemmas.PerfectoidPair.awayFromLeg`: the functions with poles along a leg.
* `ComplementaryLemmas.GlobalHeckeStack`: the global Hecke stack over a leg.
-/

noncomputable section

universe w u

open CategoryTheory WittVector.FractionRing

namespace ComplementaryLemmas

namespace PhiAlgebra

variable {E : Type w} [CommRing E] {R : PhiAlgebra.{w, u} E} {t : R.ring}
  (ht : Associated t (R.frob t))

/-- The algebra `R[1/t]`, for an element `t` that Frobenius multiplies by a unit. -/
def away : PhiAlgebra.{w, u} E where
  ring := Localization.Away t
  frob :=
    have : IsLocalization.Away (R.frob t) (Localization.Away t) := .of_associated ht
    IsLocalization.algEquivOfAlgEquiv (M := .powers t) (T := .powers (R.frob t)) _ _ R.frob
      (Submonoid.map_powers _ _)

/-- The map from `R` to `R[1/t]`. -/
def toAway : R ⟶ away ht where
  toAlgHom := (IsScalarTower.toAlgHom E R.ring (Localization.Away t) :)
  frob_apply r :=
    have : IsLocalization.Away (R.frob t) (Localization.Away t) := .of_associated ht
    IsLocalization.algEquivOfAlgEquiv_eq (M := .powers t) (S := Localization.Away t)
      (T := .powers (R.frob t)) (Q := Localization.Away t) (Submonoid.map_powers _ _) r

end PhiAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

namespace PerfectoidPair

variable {S : PerfectoidPair p k}

/-- The equation of the leg that a pseudo-uniformizer `a` of `S` gives, as a function on `Y_S`. -/
def legEquation (a : S.plus) : ((functions p k).obj S).ring :=
  CurveFunctions.legEquation k S.uniformizer a

variable {a : S.plus} (ha : IsPseudoUniformizer (a : S.ring))

include ha in
/-- Frobenius multiplies the equation of a leg by `p`. -/
theorem frob_legEquation :
    ((functions p k).obj S).frob (legEquation a) = p * legEquation a :=
  CurveFunctions.frobeniusEquiv_legEquation k (sameZeros ha S.isPseudoUniformizer_uniformizer)

include ha in
theorem associated_legEquation :
    Associated (legEquation a) (((functions p k).obj S).frob (legEquation a)) :=
  ⟨CurveFunctions.unit p _, by
    rw [frob_legEquation ha, mul_comm]
    exact congrArg (· * legEquation a) (CurveFunctions.val_unit p _)⟩

/-- The functions on `Y_S` with poles along a leg, as an extension of the functions on `Y_S`. -/
def awayFromLeg : (functions p k).obj S ⟶ .away (associated_legEquation ha) := PhiAlgebra.toAway _

end PerfectoidPair

/-- The **global Hecke stack** over a leg, as a groupoid: its objects are the pairs `E`, `E'` of
`G`-bundles on the Fargues–Fontaine curve `X_S` with an isomorphism of `E` and `E'` away from the
leg that is meromorphic along the leg. The space `S` is affinoid perfectoid, and the leg is the set
of zeros of the section `∑ pⁿ [a^(1/pⁿ)]` of `𝒪(1)` on `X_S`, for a pseudo-uniformizer `a` of `S`.
Every map from `S` to the space `Div¹` of legs has this form after a covering of `S`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Section I.2. -/
abbrev GlobalHeckeStack (G : CommAlgCat.{0} (frobeniusFixedField p k) ⥤ GrpCat.{0})
    {S : PerfectoidPair p k} {a : S.plus} (ha : IsPseudoUniformizer (a : S.ring)) : Type 1 :=
  Limits.CategoricalPullback (GBundle.pullback (G := G) (PerfectoidPair.awayFromLeg ha)).core
    (GBundle.pullback (G := G) (PerfectoidPair.awayFromLeg ha)).core

end ComplementaryLemmas

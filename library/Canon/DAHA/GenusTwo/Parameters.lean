/-
The field of the two formal parameters of the genus two spherical DAHA.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The parameters `q` and `t`

## Main definitions

* `GenusTwoDAHA.ParameterField F`: the field `F(q^{1/4}, t^{1/4})`.
* `GenusTwoDAHA.qFourth`, `GenusTwoDAHA.tFourth`: its two generators, as units.
-/

noncomputable section

namespace GenusTwoDAHA

/-- The ground field `F(q^{1/4}, t^{1/4})`: rational functions over the field `F` of constants in
two indeterminates, which are the fourth roots of the formal parameters `q` and `t`.

See more: arthamonov-shakirov-genus-two-generalization p.2
Convention: any field of constants; the ground field of the source is the case of the complex numbers, and the case of the rational numbers contains all structure constants of the algebra. -/
abbrev ParameterField (F : Type*) [Field F] : Type _ := FractionRing (MvPolynomial (Fin 2) F)

variable {F : Type*} [Field F]

/-- The indeterminate of index `i`, as a unit of the field of parameters. -/
def parameter (i : Fin 2) : (ParameterField F)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 2) F) (ParameterField F) (MvPolynomial.X i))
    ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F))).2
      (MvPolynomial.X_ne_zero i))

variable (F)

/-- The parameter `q^{1/4}`.

See more: arthamonov-shakirov-genus-two-generalization p.2 -/
def qFourth : (ParameterField F)ˣ := parameter 0

/-- The parameter `t^{1/4}`.

See more: arthamonov-shakirov-genus-two-generalization p.2 -/
def tFourth : (ParameterField F)ˣ := parameter 1

end GenusTwoDAHA

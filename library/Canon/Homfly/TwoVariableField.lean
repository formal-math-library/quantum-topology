/-
The field of rational functions in the variables `a` and `q` of coloured HOMFLY-PT invariants.
-/
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The field `ℚ(a, q)`

* `Homfly.AQField`: the field, with the units `Homfly.AQField.a` and `Homfly.AQField.q`.
* `Homfly.AQField.adams s`: the endomorphism `a ↦ a ^ s`, `q ↦ q ^ s`.
* `Homfly.AQField.ofQ`: the inclusion of `ℚ(q)`.
-/

noncomputable section

namespace Homfly

open MvPolynomial

/-- The field `ℚ(a, q)` of rational functions in two independent indeterminates `a` and `q`, in
which the coloured HOMFLY-PT invariants take their values.

See more: krss-knots-quivers-correspondence p.7
See more: stosic-wedrich-rational-links-dt p.2
Convention: realised as the field of fractions of `ℚ[X₀, X₁]`, with `a = X₀` and `q = X₁`. -/
abbrev AQField : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

namespace AQField

/-- A variable of `ℚ(a, q)`, as a unit. -/
def var (i : Fin 2) : AQFieldˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X i))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i))

/-- The variable `a` of `ℚ(a, q)`: it is `q ^ N` for the invariants of `sl_N`, and the positive curl
is the factor `a`.

See more: krss-knots-quivers-correspondence p.7
Convention: a unit, the image of `X₀`. -/
def a : AQFieldˣ := var 0

/-- The variable `q` of `ℚ(a, q)`, with `q - q⁻¹` in the skein relation.

See more: krss-knots-quivers-correspondence p.7
Convention: a unit, the image of `X₁`; quantum integers are `(q ^ n - q ^ (-n)) / (q - q⁻¹)`. -/
def q : AQFieldˣ := var 1

/-- The endomorphism of a field of rational functions over `ℚ` that replaces every variable by
its `s`-th power, for `s ≥ 1`. -/
def powVars {σ : Type} {s : ℕ} (hs : 0 < s) :
    FractionRing (MvPolynomial σ ℚ) →+* FractionRing (MvPolynomial σ ℚ) :=
  IsFractionRing.map (A := MvPolynomial σ ℚ) (B := MvPolynomial σ ℚ)
    (j := (expand s : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ).toRingHom) (expand_injective hs)

/-- The endomorphism of `ℚ(a, q)` that replaces `a` and `q` by their `s`-th powers, for `s ≥ 1`.
For `s = 0`, where there is none, it is the identity. -/
def adams (s : ℕ) : AQField →+* AQField :=
  if hs : 0 < s then powVars hs else RingHom.id AQField

/-- The evaluation of polynomials in `q` is injective, `q` being transcendental. -/
theorem aeval_q_injective :
    Function.Injective (Polynomial.aeval (q : AQField) : Polynomial ℚ →ₐ[ℚ] AQField) := by
  have h : (Polynomial.aeval (q : AQField) : Polynomial ℚ →ₐ[ℚ] AQField) =
      (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) AQField).comp
        (Polynomial.aeval (X 1)) :=
    Polynomial.algHom_ext (by simp [q, var])
  rw [h, AlgHom.coe_comp]
  refine (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField).comp fun p p' hp => ?_
  have h' := congrArg
    (aeval (fun _ => Polynomial.X) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ) hp
  rwa [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, aeval_X,
    Polynomial.aeval_X_left_apply, Polynomial.aeval_X_left_apply] at h'

/-- The inclusion of `ℚ(q)` in `ℚ(a, q)`. -/
def ofQ : RatFunc ℚ →+* AQField :=
  RatFunc.liftRingHom (Polynomial.aeval (q : AQField)).toRingHom fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ aeval_q_injective).2 (nonZeroDivisors.ne_zero hp))

end AQField

end Homfly

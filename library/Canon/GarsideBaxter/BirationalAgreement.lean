import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Birational equality in a chart

A moduli problem is given over every field by its objects, their isomorphisms and a chart, the
relation between an object and its coordinates in a torus.  A self-map of the moduli space that
is given as a relation between objects is equal, as a birational map, to a birational self-map of
the torus when the two agree over a dense open subset defined over `ℚ`.

## Main definition

* `GarsideBaxter.IsBirationallyEqual`: a correspondence on a moduli problem is equal, as a
  birational map, to a map of the coordinates.
-/

namespace GarsideBaxter

universe u

/-- The map `f` of coordinates is a **birational self-map of the torus defined over `ℚ`**: it is
dominant, the preimage of the complement of a hypersurface over `ℚ` containing the complement of
another, and outside the zeros of one non-zero polynomial it has values in the torus, is given by
quotients of polynomials with rational coefficients and is undone by such quotients. -/
def IsBirationalSelfMap {I : Type*}
    (f : ∀ (K : Type) [Field K], (I → K) → I → K) : Prop :=
  (∀ p : MvPolynomial I ℚ, p ≠ 0 → ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧
    ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) →
      MvPolynomial.aeval x q ≠ 0 → MvPolynomial.aeval (f K x) p ≠ 0) ∧
  ∃ (q : MvPolynomial I ℚ) (num den num' den' : I → MvPolynomial I ℚ), q ≠ 0 ∧
    ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) →
      MvPolynomial.aeval x q ≠ 0 → ∀ i,
        (MvPolynomial.aeval x (den i) ≠ 0 ∧ f K x i ≠ 0 ∧
          f K x i = MvPolynomial.aeval x (num i) / MvPolynomial.aeval x (den i)) ∧
        MvPolynomial.aeval (f K x) (den' i) ≠ 0 ∧
          MvPolynomial.aeval (f K x) (num' i) / MvPolynomial.aeval (f K x) (den' i) = x i

/-- The correspondence `R` on the moduli problem `Obj`, with the isomorphisms `iso`, is **equal as
a birational map** to the map `f` of coordinates in the chart `coord`: `f` is a birational self-map
of the torus defined over `ℚ`, given by rational functions and with a rational inverse, and there
is a non-zero polynomial `q` with rational coefficients such that over every field of
characteristic zero, at every point `x` of the torus outside the zeros of `q`, some object has the
coordinates `x`, an object with the coordinates `y` is isomorphic to such a one exactly when
`y = x`, and each of them has images under `R`, all isomorphic and with the coordinates `f x`.

See more: standard textbooks
Convention: maps are given on points over fields of characteristic zero, R by its graph; on one open set over ℚ the chart is one-to-one on classes and R single valued on each object; f is birational over ℚ and read only there, its other values being junk. -/
def IsBirationallyEqual {I : Type*} {Obj : ∀ (K : Type) [Field K], Type u}
    (iso : ∀ (K : Type) [Field K], Obj K → Obj K → Prop)
    (coord : ∀ (K : Type) [Field K], Obj K → (I → K) → Prop)
    (R : ∀ (K : Type) [Field K], Obj K → Obj K → Prop)
    (f : ∀ (K : Type) [Field K], (I → K) → I → K) : Prop :=
  IsBirationalSelfMap f ∧
  ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
    (∀ i, x i ≠ 0) → MvPolynomial.aeval x q ≠ 0 →
      (∃ a, coord K a x) ∧ (∀ a b y, coord K a x → coord K b y → (iso K a b ↔ y = x)) ∧
      ∀ a, coord K a x → (∃ b, R K a b) ∧ (∀ b, R K a b → coord K b (f K x)) ∧
        ∀ b b', R K a b → R K a b' → iso K b b'

end GarsideBaxter

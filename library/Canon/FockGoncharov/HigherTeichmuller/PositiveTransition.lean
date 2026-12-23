/-
Changes of coordinates by positive rational functions.
-/
import Canon.AlgebraicGeometry.Group.PositiveFunction
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Positive changes of coordinates

Two systems of coordinates on one space are compared through the pairs `(x, y)` of coordinates
that its points have in both of them.  The change from `x` to `y` is positive when every
coordinate `y j` is given by a positive rational function on the torus of the coordinates `x`
and the pairs form, off a hypersurface of that torus, the graph of a map.

## Main definition

* `FockGoncharov.IsPositiveTransition R`: the pairs in `R` are related by a positive rational map.
-/

open AlgebraicGeometry

noncomputable section

namespace FockGoncharov

/-- The rational function of an integer polynomial in the coordinates of the split torus with
characters `I →₀ ℤ`: the variable `i` goes to the `i`-th coordinate character. -/
def torusPolynomial (I : Type) :
    MvPolynomial I ℤ →+* (torusOfLattice (I →₀ ℤ)).X.left.functionField :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i =>
    torusOfLattice.toFunctionField _ (AddMonoidAlgebra.single (Finsupp.single i 1) 1)

/-- The pairs `(x, y)` in `R`, points of the tori with coordinates indexed by `I` and by `J` over
fields of characteristic zero, are related by a **positive rational map**:

* for every `j` there is a positive rational function `f` of the coordinates `x` that gives `y j`,
  in the sense that `y j * b(x) = a(x)` whenever `f` is the ratio `a / b` of two integer
  polynomials;
* the map is defined at the general point: for one non-zero polynomial `Δ`, every point of the
  torus with `Δ(x) ≠ 0` occurs in exactly one pair.

See more: fock-goncharov-moduli-local-systems p.15
Convention: the map is known through pairs of field-valued points, which represent a rational map up to a dense open set: its value is prescribed where some ratio for it has a non-zero denominator; coordinates suffice for all characters, as positive functions are closed under products and inverses. -/
def IsPositiveTransition {I J : Type}
    (R : ∀ (K : Type) [Field K], (I → K) → (J → K) → Prop) : Prop :=
  (∀ j, ∃ f : (torusOfLattice (I →₀ ℤ)).X.left.functionField, torusOfLattice.IsPositive f ∧
    ∀ a b : MvPolynomial I ℤ, f * torusPolynomial I b = torusPolynomial I a →
      ∀ (K : Type) [Field K] [CharZero K] (x : I → K) (y : J → K),
        R K x y → y j * MvPolynomial.aeval x b = MvPolynomial.aeval x a) ∧
  ∃ Δ : MvPolynomial I ℤ, Δ ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
    (∀ i, x i ≠ 0) → MvPolynomial.aeval x Δ ≠ 0 → ∃! y, R K x y

end FockGoncharov

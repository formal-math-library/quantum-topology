/-
The HOMFLY polynomial as an invariant of oriented links, characterised by its skein relation.
-/
import Canon.Knot.SkeinTriple
import Canon.Knot.Sphere
import Canon.Manifold.Orientation.Sphere
import Mathlib.Algebra.Regular.Basic
import Mathlib.Algebra.Ring.Units

/-!
# The HOMFLY polynomial of oriented links

The HOMFLY polynomial is an invariant of oriented links with at least one component.  The sources
do not construct it: they characterise it by its value on the unknot and by a relation between its
values on three links that are the same outside a ball and differ inside it at one crossing.  This
file states that characterisation for a function on the oriented links of the 3-sphere, with
values in a commutative ring with two marked elements that stand for the two variables: a unit and
an element that is not a zero divisor.

## Main definitions

* `Homfly.IsHomflyPolynomial a z P`: the function `P` on oriented links with at least one
  component is an isotopy invariant with `P(unknot) = 1` and
  `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` for every skein triple, and `z` is not a zero divisor.

The predicate has two parameters, a unit `a` and an element `z` of the ring of values, with `z`
required not to be a zero divisor: the ring then embeds in the one in which `z` is inverted, where
the relations have exactly one solution, the image of the polynomial in `ℤ[a, a⁻¹, z, z⁻¹]`.
For `z = 0` or another zero divisor the relations do not determine `P`.  The Conway
polynomial is the case `a = 1` in `ℤ[z]`; in the normalisation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` the unit `a`
is `v⁻¹`.

The skein triples are those of `Knot.IsSkeinTriple` for the standard orientation of the 3-sphere:
three oriented links which coincide outside a coordinate ball, in which they are the standard
positive crossing, the standard negative crossing and the smoothing that respects the
orientations.
-/

open scoped Manifold

namespace Homfly

/-- The function `P`, defined on the oriented links with at least one component in the 3-sphere
(`P n` on the links with `n + 1` components) and with values in a commutative ring `R`, is a HOMFLY
polynomial in the variables `a`, a unit of `R`, and `z`, an element of `R`:

* `P` takes the same value on equivalent oriented links;
* `P` is `1` on the unknot;
* `a * P L₊ - a⁻¹ * P L₋ = z * P L₀` whenever `L₊`, `L₋`, `L₀` form a skein triple of oriented
  links: they are the same outside a ball of the 3-sphere, in which `L₊` shows a positive
  crossing, `L₋` the negative crossing with the same shadow, and `L₀` the smoothing that respects
  the orientations (`Knot.IsSkeinTriple`);
* `z` is not a zero divisor, as for the variable `z` of `ℤ[a, a⁻¹, z, z⁻¹]`, so that these
  properties determine `P`.

See more: cdm-vassiliev-book p.57
See more: ohtsuki-problems-invariants p.18
See more: przytycki-skein-modules-handbook p.12
Convention: links in the 3-sphere, standard orientation, L₊ positive by the right-hand rule; unknot = round circle; coefficient of `P L₊` is `a` (`l⁻¹`, `v⁻¹` elsewhere); any `R` with a unit `a` and `z` no zero divisor: at most one solution, the sources' polynomial specialised in `R[z⁻¹]`. -/
def IsHomflyPolynomial {R : Type*} [CommRing R] (a : Rˣ) (z : R)
    (P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R) :
    Prop :=
  (∀ (n : ℕ) (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      K.Equivalent K' → P n K = P n K') ∧
    P 0 Knot.unknot.toSphere = 1 ∧
    (∀ (n m : ℕ) (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        (a : R) * P n Kp - ((a⁻¹ : Rˣ) : R) * P n Km = z * P m K0) ∧
    IsLeftRegular z

end Homfly

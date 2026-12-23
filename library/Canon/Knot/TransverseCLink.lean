import Canon.Knot.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Transverse ℂ-links

The zero set of a polynomial in two complex variables that is smooth along the unit sphere and
meets it transversely cuts out an oriented link of the 3-sphere: the boundary of the piece of the
complex curve inside the ball.  These are the transverse ℂ-links.

## Main definitions

* `Knot.IsTransverseToSphere f`: the curve `f = 0` is smooth along `S³` and transverse to it.
* `Knot.IsTransverseCLinkOf f L`: the oriented link `L` is the transverse ℂ-link of `f`.
* `Knot.IsTransverseCLink L`: the oriented link `L` is the transverse ℂ-link of some polynomial.

## Implementation notes

`ℝ⁴` is `ℂ²` through `x ↦ (x₀ + i x₁, x₂ + i x₃)`, so that the standard orientation of `ℝ⁴` is
the complex one and the unit sphere `S³` of `ℝ⁴` is that of `ℂ²`.
-/

open scoped Manifold ComplexConjugate
open Metric MvPolynomial

noncomputable section

namespace Knot

namespace TransverseCLink

/-- The point `(x₀ + i x₁, x₂ + i x₃)` of `ℂ²` of a point `x` of `ℝ⁴`. -/
def toC2 (x : EuclideanSpace ℝ (Fin 4)) : Fin 2 → ℂ :=
  ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩]

/-- The differential of the polynomial `f` at the point `p` of `ℂ²`, on the vector `v`:
`∑ⱼ (∂f/∂zⱼ)(p) vⱼ`. -/
def differential (f : MvPolynomial (Fin 2) ℂ) (p v : Fin 2 → ℂ) : ℂ :=
  ∑ j, eval p (pderiv j f) * v j

/-- The real inner product `Re ∑ⱼ conj pⱼ vⱼ` of `p` and `v` in `ℂ² = ℝ⁴`.  At a point `p` of the
unit sphere the vectors with value `0` are those tangent to the sphere and those with positive
value point out of the ball. -/
def radial (p v : Fin 2 → ℂ) : ℝ :=
  ∑ j, (conj (p j) * v j).re

end TransverseCLink

open TransverseCLink

/-- The zero set `V` of the polynomial `f` in two complex variables meets the unit sphere `S³` of
`ℂ²` transversely: at every point `p` of `V ∩ S³` the differential `df(p)` is not zero, so that
`V` is a smooth complex curve near `p`, and the complex line `T_p V = ker df(p)` is not contained
in the tangent space of `S³` at `p`.  Nothing is asked at the other points of `V`, which may be
singular.

See more: rudolph-algebraic-functions-closed p.15
See more: standard textbooks
Convention: `ℂ²` is `ℝ⁴` through `x ↦ (x₀ + i x₁, x₂ + i x₃)`; a curve that misses the sphere meets it transversely. -/
def IsTransverseToSphere (f : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, eval (toC2 x) f = 0 →
    (∃ v, differential f (toC2 x) v ≠ 0) ∧
      ∃ v, differential f (toC2 x) v = 0 ∧ radial (toC2 x) v ≠ 0

/-- The oriented link `L` of `S³` is the *transverse ℂ-link* `L_f = V ∩ S³` of the polynomial
`f ∈ ℂ[z, w]`, `V` being the zero set of `f`.  The polynomial is nonconstant and `V` meets the
sphere transversely; the image of `L` is `V ∩ S³`; and `L` runs along it in the direction of the
boundary of `V ∩ B⁴`, where `V` carries its complex orientation and the outward normal comes
first.  The last condition says: if `v` is tangent to `V` at a point of the link and points out of
the ball, then the velocity `τ` of the link there is `(a + b i) v` with `b > 0`, so that `(v, τ)`
is a positive real basis of the complex line tangent to `V`.

See more: rudolph-algebraic-functions-closed p.15
See more: standard textbooks
Convention: links are parametrized with numbered components, the parameter giving the orientation; the link may be empty, when `V` misses the sphere; the variables `0`, `1` are `z`, `w`; `ℂ²` is `ℝ⁴` through `x ↦ (x₀ + i x₁, x₂ + i x₃)`. -/
structure IsTransverseCLinkOf (f : MvPolynomial (Fin 2) ℂ) {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop where
  /-- The polynomial is not a constant. -/
  nonconstant : ∀ c : ℂ, f ≠ C c
  /-- Its zero set is smooth along the sphere and transverse to it. -/
  transverse : IsTransverseToSphere f
  /-- The image of the link is the zero set on the sphere. -/
  carrier_eq : L.carrier =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | eval (toC2 x) f = 0}
  /-- The link is oriented as the boundary of the part of the curve inside the ball. -/
  boundary_orientation : ∀ (i : Fin m) (t : ℝ) (v : Fin 2 → ℂ),
    differential f (toC2 (L i t)) v = 0 → 0 < radial (toC2 (L i t)) v →
      ∃ a b : ℝ, 0 < b ∧
        deriv (fun s => toC2 (L i s)) t = ((a : ℂ) + b * Complex.I) • v

/-- The oriented link `L` of `S³` is a *transverse ℂ-link*: it is the transverse ℂ-link of some
nonconstant polynomial in two complex variables.

See more: rudolph-algebraic-functions-closed p.15
See more: standard textbooks
Convention: the link itself, not only its isotopy class, is such an intersection; parametrized links with numbered components; the empty link is included. -/
def IsTransverseCLink {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℂ, IsTransverseCLinkOf f L

end Knot

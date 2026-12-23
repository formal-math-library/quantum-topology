/-
Kuperberg's invariant of framed 3-manifolds for finite-dimensional Hopf algebras, as a relation.
-/
import Canon.Kuperberg.Contraction
import Canon.Kuperberg.Phase
import Canon.Kuperberg.FramedDiagram
import Canon.Kuperberg.Presentation
import Canon.Manifold.FramingHomotopy
import Canon.Hopf.Integral
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Kuperberg's invariant of framed 3-manifolds, for Hopf algebras

Kuperberg's invariant is defined for Hopf objects in `Kuperberg.Integrals.IsDiagramValue` and
`Kuperberg.Integrals.IsFramedValue`. This file spells the two relations out in a basis for a
Hopf algebra in vector spaces, where they are computed; on `Hopf.fgObject` they are the same
relations (`Kuperberg.isDiagramValue_fg_iff_isFramedValue`,
`Kuperberg.isFramedValue_fg_iff_isFramedManifoldValue`).

Let `H` be a finite-dimensional Hopf algebra over a field `k`; it need not be involutory.
Kuperberg attaches a scalar `#(D, H)` to a framed Heegaard diagram `D` of a closed oriented
3-manifold: put a twisted co-integral on every lower circle, a twisted integral on every upper
circle, a power of the antipode times a power of the tilt on every crossing, and contract. The
indices of the integrals and the exponents are the rotation and twist numbers of the framing
along the circles.

A framed Heegaard diagram has oriented lower and upper circles with base points, a combing `b₁`
of the Heegaard surface and a second vector field `b₂`. Kuperberg reads from it:

* for every circle `c` the total rotation `θ(c)` of its tangent relative to `b₁`, a half-integer;
* for every crossing `p` the rotations `θ_l(p)` and `θ_u(p)` of the tangents of the lower and of
  the upper circle from their base points to `p`, and the twists `φ_l(p)` and `φ_u(p)` of `b₂`
  about `b₁` along the same two arcs.

The rule: a lower circle `c` carries the twisted co-integral `e_{θ(c)}`, an upper circle `c` the
twisted integral `μ_{-θ(c)}`, and a crossing `p` the map `S ^ n ∘ T ^ t` with
`n = 2 (θ_l(p) - θ_u(p)) + 1/2` and `t = φ_l(p) - φ_u(p)`; factors of coproducts and of products
follow the circles. The integer `n` of `Kuperberg.IsFramedHeegaardCode` is the smaller one,
`2 (θ_l(p) - θ_u(p)) - 1/2`, as in the formula printed on p. 30. The proof of invariance
(pp. 31-32) computes with the larger one, and only with it do the two-point move and the move of
a base point past a crossing leave the scalar unchanged.

A framed diagram stands for a framing of the whole manifold: the framing on the Heegaard
surface, extended over the two handlebodies in Kuperberg's way
(`Kuperberg.Integrals.IsFramedValue.IsPresented`).
A framing of a manifold is a homotopy class of frame fields (`Manifold.FramingHomotopic`), and
the invariant `#(M, H)` of a framed manifold is the scalar of a framed diagram which presents
its framing.

## Main definitions

* `Kuperberg.crossingMap P n t`: the endomorphism `S ^ n ∘ T ^ t` of a crossing.
* `Kuperberg.framedContraction b P lower upper n t`: the contraction of lists of circles with
  twisted integrals and of crossings with their maps, the factors of a coproduct and of a product
  following the circles.
* `Kuperberg.IsFramedValue k H o F H₁ H₂ α β z`: the scalar `z` is `#(D, H)` for the Heegaard
  diagram `D = (α, β)` on `(H₁, H₂)` framed by `F`.
* `Kuperberg.IsFramedManifoldValue k H o F z`: the relation between a framed 3-manifold and the
  scalars of the framed Heegaard diagrams which present its framing up to homotopy.
-/

open scoped Manifold ContDiff
open HopfAlgebra

namespace Kuperberg

section Contraction

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The endomorphism `S ^ n ∘ T ^ t` which Kuperberg's rule puts on a crossing: `S` is the
antipode, whose integer powers are taken in the group of linear automorphisms, and `T` is the
tilt of the Hopf algebra. -/
noncomputable def crossingMap (P : IntegralPair k H) (n t : ℤ) : H →ₗ[k] H :=
  ((antipodeEquiv k H) ^ n).toLinearMap ∘ₗ tiltPow P t

/-- Kuperberg's contraction for lists of lower and of upper circles and their crossings, with
the tensors of his rule for a finite-dimensional Hopf algebra `H` with basis `b` and a
normalised pair `P` of a right integral `μ` on `H` and a right integral `e` in `H`.

Every lower circle is a pair `(m, l)` of an integer `m` and the list `l` of its crossings, in
the order in which the circle meets them after its base point, and so is every upper circle.
Every crossing `p` has two integers, `n p` and `t p`.

The value is the contraction `Kuperberg.contraction` in which
* a lower circle `(m, l)` carries the twisted co-integral `∑ e₁ α^m(e₂)`, the source's
  `e_{m - 1/2}`; its iterated coproduct has one factor for each crossing, and the factors go to
  the crossings in the order of `l`: the first factor to the first crossing;
* an upper circle `(m, l)` carries the twisted integral `x ↦ μ (x * a ^ m)`, the source's
  `μ_{m - 1/2}`, applied to the product of the vectors of its crossings, in the order of `l`;
* a crossing `p` carries `S ^ (n p) ∘ T ^ (t p)`, with `T` the tilt.

`Kuperberg.IsFramedValue` applies it to a framed Heegaard diagram. -/
noncomputable def framedContraction (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower upper : List (ℤ × List X)) (n t : X → ℤ) : k :=
  contraction b (lower.map fun c => (twistedCointegral P c.1, c.2))
    (upper.map fun c => (twistedIntegral P c.1, c.2)) fun p => crossingMap P (n p) (t p)

end Contraction

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- The scalar `z` is Kuperberg's quantity `#(D, H)` for a finite-dimensional Hopf algebra `H`
over the field `k`, in which the values lie, and for the framed Heegaard diagram `D`: the
Heegaard diagram `(α, β)` on the Heegaard splitting `(H₁, H₂)` of the closed 3-manifold `M` with
orientation `o`, framed by the frame field `F`. The Hopf algebra need not be involutory,
semisimple or unimodular, and has no further structure. This is
`Kuperberg.Integrals.IsDiagramValue`, the rule for a Hopf object, in the case of the Hopf object
of `H`, written in a basis.

See more: kuperberg-noninvolutory-hopf p.1
See more: kuperberg-noninvolutory-hopf p.30
Convention: p.1's setting, a field (Hopf objects: Integrals.IsDiagramValue), so σ = 1. Arrows along both kinds of circle, exponent 2(θl−θu)+1/2 as in pp.31–32: with the printed −1/2 base-point moves change z. μ_R = μ, e_R = e, μ e = 1, μ_L = μ(· a), e_L = Σ e₁ α(e₂).

This means: `M` is compact and has no boundary, and there are a right integral `μ` on `H` and
a right integral `e` in `H` with `μ e = 1`, a finite basis of `H`, names `0, …, c - 1` for the
crossings of the diagram and numbers `lower`, `upper`, `n`, `t` of the diagram for `F` in the
sense of `Kuperberg.IsFramedHeegaardCode`, such that `z` is the contraction
`Kuperberg.framedContraction` in which

* the lower circle `α i`, with the total rotation `θ`, carries the twisted co-integral `e_θ`,
  which is `Kuperberg.twistedCointegral P m` for the integer `m` with `m - 1/2 = θ`; the
  factors of its iterated coproduct go to its crossings in the order of travel;
* the upper circle `β j`, with the total rotation `θ`, carries the twisted integral `μ_{-θ}`,
  which is `Kuperberg.twistedIntegral P m` for the integer `m` with `m - 1/2 = -θ`, applied to
  the product of the vectors of its crossings in the order of travel;
* the crossing `x` carries `S ^ (n x + 1) ∘ T ^ (t x)`, where `n x = 2 (θ_l - θ_u) - 1/2` and
  `t x = φ_l - φ_u`; so the exponent of the antipode is `2 (θ_l - θ_u) + 1/2`.

The circles are numbered `0, …, g - 1`, and the tensors of the circles enter the contraction in
the order of these indices: the numbering is the sign-ordering of the circles and of their
integrals. Switching a sign-ordering multiplies the scalar by the source's `σ`, which is `1`
for a Hopf algebra in vector spaces; so `z` is the same for every numbering of the circles.

No invariance under moves of the diagram or under homotopies of the framing is part of the
definition. -/
def IsFramedValue (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (z : k) : Prop :=
  CompactSpace M ∧ BoundarylessManifold I M ∧
  ∃ (P : IntegralPair k H) (m : ℕ) (b : Module.Basis (Fin m) k H) (c : ℕ)
    (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ) (el mu : Fin g → ℤ),
    IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t ∧
    (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧
    (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
    z = framedContraction b P (List.ofFn fun i => (el i, (lower i).2))
      (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t

/-- The scalar `z` is a *value of Kuperberg's invariant* `#(M, H)` for the closed 3-manifold `M`
with orientation `o` and the framing `F`, and for the finite-dimensional Hopf algebra `H` over
the field `k`: the scalar `#(D, H)` of some framed Heegaard diagram `D` of `M` which presents a
framing homotopic to `F`. This is `Kuperberg.Integrals.IsFramedValue`, the relation for a Hopf
object, in the case of the Hopf object of `H`.

See more: kuperberg-noninvolutory-hopf p.1
See more: kuperberg-noninvolutory-hopf p.30
See more: kuperberg-noninvolutory-hopf p.12
Convention: a relation (uniqueness: Thm 4.1); Hopf objects: Integrals.IsFramedValue. Sources differ: p.1 a framing is a class of triples; pp.6, 12 the mean of two adjacent classes. F stands for the mean whose b_L member it is; so #(S³, H) = 1, as on p.1, at the left-invariant framing.

This means: there are a Heegaard diagram `(α, β)` of some genus `g` on a Heegaard splitting
`(H₁, H₂)` of `M` (`Manifold3.IsHeegaardDiagram`: the two handlebodies cover `M`, so `M` is
connected) and a frame field `F'` which is homotopic to `F` through framings for `o`
(`Manifold.FramingHomotopic`) such that
* `F'` is in the position in which the diagram presents it: off the Heegaard surface its first
  vector field is the extension which Kuperberg gives to the combing of a framed diagram over
  the two handlebodies, with the left-invariant field of the 3-sphere in the ball around the
  singularity of index `2` (`Kuperberg.Integrals.IsFramedValue.IsPresented`);
* `z` is the scalar of the diagram framed by `F'` (`Kuperberg.IsFramedValue`).

A framing is a homotopy class of frame fields, and the relation depends on `F` through its
class only. The definition asserts neither existence nor uniqueness of `z`.

The choice of the member matters only as a choice of names for the means. The two members of a
mean differ inside one ball by the degree `1`, so either one determines the other up to
homotopy; naming the means by their members with `b_R` would move the degree of every framing
of every manifold by the same `1`, and give the same scalar to the same mean. -/
def IsFramedManifoldValue (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) : Prop :=
  ∃ (F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (g : ℕ) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M),
    Manifold3.IsHeegaardDiagram g H₁ H₂ α β ∧
    Manifold.FramingHomotopic o F F' ∧ Integrals.IsFramedValue.IsPresented o F' H₁ H₂ α β ∧
      IsFramedValue k H o F' H₁ H₂ α β z

end Kuperberg

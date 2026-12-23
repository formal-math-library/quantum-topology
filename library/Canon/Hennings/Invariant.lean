/-
The Hennings invariant of framed links and of closed oriented 3-manifolds.
-/
import Canon.Hennings.Bead
import Canon.Hennings.Reading
import Canon.Hopf.Ribbon
import Canon.Hopf.Integral
import Canon.Diagram.Projection
import Canon.Diagram.SelfWrithe
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Kirby.Surgery

/-!
# The Hennings invariant

Let `H` be a finite-dimensional ribbon Hopf algebra over a field `k`, with universal R-matrix
`R = ∑ j, s j ⊗ t j`, ribbon element `v` and balancing group-like element `G = u v⁻¹`, and let
`λ` be a right integral on `H` with `λ(v) λ(v⁻¹) ≠ 0`.

For a framed link `L` in the 3-sphere, take a plane diagram of `L` whose blackboard framing is
the framing of `L` and choose a base point on every component.  The Hennings algorithm, in the
bead calculus of Kauffman and Radford, assigns to these choices a scalar `T_λ`
(`Hennings.bracket`).  With `b₊` and `b₋` the numbers of positive and of negative eigenvalues of
the linking matrix of `L`, put

`Z_λ(L) = λ(v)^(-b₊) · λ(v⁻¹)^(-b₋) · T_λ`.

This is the Hennings invariant of the oriented 3-manifold obtained by surgery on `L`.

## The sign of the crossings

Two conventions for the crossings are in use, and they differ by the mirror image.  Here the
crossings are those of Kauffman and Radford.  Turn the two strands of a crossing upward.  If the
crossing is then negative, its under strand carries `s j` and its over strand `t j`, the legs of
`R`; if it is positive, they carry `S (s j)` and `t j`, the legs of `R⁻¹ = (S ⊗ id) R`.  With
this rule the diagram of the unknot with one curl of writhe `1` has `T_λ = λ(v)` and the one with
a curl of writhe `-1` has `T_λ = λ(v⁻¹)` (`Hennings.bracket_curl_pos`, `Hennings.bracket_curl_neg`),
so the normalising factor gives both of them the value `1` of the empty link.  In the other
convention, that of Reshetikhin and Turaev, of Ohtsuki, Habiro and Lyubashenko, a positive
crossing carries `R`; that calculus for `(R, v)` is the present one for the ribbon structure
`(R₂₁⁻¹, v⁻¹)` of `H`, or for the mirror image of the diagram.

## The choices

Both definitions of this file are relations: they say that a scalar is obtained from *some*
choice of the diagram and of the base points, respectively of the surgery link as well.  That
the scalar does not depend on these choices is the theorem of Hennings.  The relations carry
their setting: a scalar is a value only if `H` is finite-dimensional, `v` is a ribbon element for
the universal R-matrix `∑ j, s j ⊗ t j`, `G` is its balancing element and `λ` is a right integral
with `λ(v) λ(v⁻¹) ≠ 0`.

## Main definitions

* `Hennings.IsLinkValue lam G s t v L z`: the scalar `z` is a normalised value `Z_λ(L)` of the
  framed link `L`.
* `Hennings.IsValue lam G s t v M o z`: the scalar `z` is a value of the Hennings invariant of the
  oriented 3-manifold `(M, o)`.
-/

open scoped Manifold ContDiff TensorProduct
open Metric

namespace Hennings

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]

/-- The scalar `z` is a value `Z_λ(L)` of the normalised Hennings invariant of the framed link `L`
in the 3-sphere, computed by the bead calculus of Kauffman and Radford with a right integral.

The setting is part of the relation: `H` is finite-dimensional, `∑ j, s j ⊗ t j` is a universal
R-matrix of `H` with ribbon element `v`, the unit `G` is the balancing element `u v⁻¹`, and the
linear form `lam` is a right integral `λ` on `H` with `λ(v) λ(v⁻¹) ≠ 0`.

There are a plane diagram `D`, base points `b` and a rotational Gauss code `pos`, `W`, `code`
of `D` with these base points (`Hennings.IsRotationalGaussCode`) such that:

* `D` is the vertical projection of a link `K` in `ℝ³` whose image in the sphere is isotopic to
  `L`, the components keeping their numbers and their directions;
* the blackboard framing of `D` is that of `L`: the number of positive minus that of negative
  self-crossings of a component (`Diagram.PlaneDiagram.selfWrithe`) is its framing in `L`;
* `z` is `λ(v)^(-b₊) · λ(v⁻¹)^(-b₋) · T_λ`, where `T_λ` is the bead sum `Hennings.bracket` of the
  code and `b₊`, `b₋` are the numbers of positive and of negative eigenvalues of the linking
  matrix of `L`, which has the framings on the diagonal and the linking numbers elsewhere.

The bead sum is the sum, over all ways to give every crossing an index `j`, of the product over
the components of `λ(G^(1 - W) w)`, where `W` is the Whitney degree of the component and `w` the
product of its beads, read from the base point.  A crossing that is negative once both its
strands are turned upward puts `s j` on its under strand and `t j` on its over strand, and a
positive one `S (s j)` and `t j`.

See more: Kauffman, Right integrals and invariants of three-manifolds, arXiv:math/9911252, §5 (after
Hennings, 1996); L. H. Kauffman and D. E. Radford, Invariants of 3-manifolds derived from finite
dimensional Hopf algebras (1995)
Convention: Kauffman–Radford's trace tr x = λ(Gx): a component gives tr(G^(-W) w) = λ(G^(1-W) w), W its Whitney degree, so the round unknot gives λ(1); λ a right integral; a positive crossing (strands up) carries R⁻¹ = (S⊗id)R, so curls give λ(v^(±1)); divided by λ(v)^b₊λ(v⁻¹)^b₋; any diagram. -/
def IsLinkValue (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) (v : H) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k) : Prop :=
  Module.Finite k H ∧ Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
    (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
    (∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n) (b : Fin n → ℝ) (m : ℕ) (pos : Fin m → Bool) (W : Fin n → ℤ)
      (code : Fin n → List (Fin m × Bool × ℤ)),
      L.toLink.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧ (∀ i, D.selfWrithe i = L.framing i) ∧
        IsRotationalGaussCode D b pos W code ∧
        z = (lam v ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
          (lam (Ring.inverse v) ^
            ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ *
          bracket lam G s t pos W code) ∧
    Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) ≠ 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'}

/-- The scalar `z` is a value `Z_λ(M)` of the Hennings invariant of the oriented manifold
`(M, o)`, for a finite-dimensional ribbon Hopf algebra `H` with a right integral `λ` such that
`λ(v) λ(v⁻¹) ≠ 0`: there is a framed link `L` in the 3-sphere such that `(M, o)` is the result of
surgery on `L` (`Kirby.IsSurgery`) and `z` is a value
`Z_λ(L) = λ(v)^(-b₊) · λ(v⁻¹)^(-b₋) · T_λ(L)` of `L` (`Hennings.IsLinkValue`).  The Hopf algebra
enters through `lam`, `G`, `s`, `t`, `v` as there.  The 3-sphere, presented by the empty link and
by the unknot with framing `1` or `-1`, has the value `1`.

See more: Kauffman, Right integrals and invariants of three-manifolds, arXiv:math/9911252, §5 (after
Hennings, 1996); L. H. Kauffman and D. E. Radford, Invariants of 3-manifolds derived from finite
dimensional Hopf algebras (1995)
Convention: Kauffman–Radford's right integral, crossings and component trace tr x = λ(Gx) as in `Hennings.IsLinkValue`, so `S² × S¹` (unknot, framing 0) has λ(1); divided by λ(v)^b₊λ(v⁻¹)^b₋ for the inertia (b₊, b₋) of the linking matrix; a relation over all surgery links and diagrams. -/
def IsValue (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) (v : H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : k) : Prop :=
  ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
    Kirby.IsSurgery L M o ∧ IsLinkValue lam G s t v L z

end Hennings

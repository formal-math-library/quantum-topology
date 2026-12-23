/-
The three-dimensional pants and the unit ball of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.CGP.DecoratedCobordism
import Canon.CGP.Sphere
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The three-dimensional pants and the unit ball

Two decorated cobordisms between the decorated spheres `Ŝ_k` are given by regions of space: the
pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_{k+l}`, a ball with two holes which contains a planar graph with
one coupon, and the ball bounded by `Ŝ_0` which contains one straight ribbon.  They give the
product and the unit of the monoidal structure of the graded theory.

A decorated cobordism is recognised as one of them through a map of its manifold onto the
region of space.  The graphs are described by their figures in space, drawn with the
conventions of the library (`CGP.CobordismGraph`): in the plane of the second coordinate `0`,
seen from the side of negative second coordinate, with the first coordinate to the right and
the third upwards; the ribbons are framed by the vector `(0, -1, 0)`, which points to the
viewer, and a ribbon is directed from a negative marked point of the outgoing sphere, or a
positive marked point of an incoming sphere, towards a positive marked point of the outgoing
sphere, or a negative marked point of an incoming sphere.

## Main definitions

* `CGP.DecoratedCobordism.IsPants k l j h M`: `M` is the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, for
  `j = k + l`.
* `CGP.DecoratedCobordism.IsUnitBall M`: `M` is the ball `u_0` from the empty surface to `Ŝ_0`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The image in space of a figure of the 3-manifold `X` under a map `ι` of `X` into space:
points are moved by `ι`, tangent and framing vectors by the differential of `ι`, squares by
composition with `ι`, and colours are kept. -/
def ManifoldFigure.image {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (ι : X → ℝ × ℝ × ℝ) (T : ManifoldFigure r X) :
    Figure (WeightModuleB r) :=
  ((fun z => (ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1, z.2.2.2)) '' T.1,
    (fun w => (ι ∘ w.1, w.2)) '' T.2)

/-- The map `ι` identifies the manifold of the bordism `W` with the region `K` of space: it is
smooth and injective, its image is `K`, and it carries the orientation of `W` to the standard
orientation of space; in particular its differential is invertible at every point. -/
def IsSpaceModel {M N : ClosedOrientedManifold 2} (W : BordismB M N) (ι : W.carrier → ℝ × ℝ × ℝ)
    (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧ range ι = K ∧
    W.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι

/-- The point `(c, 0, 0) + s x` of space, for a point `x` of the unit sphere: the point of the
sphere of radius `s` centred at `(c, 0, 0)` in the direction of `x`. -/
def spherePoint (c s : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) : ℝ × ℝ × ℝ :=
  (c + s * x.1 0, s * x.1 1, s * x.1 2)

/-- The ribbon along the curve `γ`, at the parameters of the set `J`, coloured by `V`, directed
along `γ` and framed by the vector `(0, -1, 0)`: the set of its points, each with the positive
multiples of the velocity of `γ`, the positive multiples of the framing vector up to a multiple
of the velocity, and the colour.  The set `J` is the interval from `0` to `1`, without the ends
of the ribbon which lie on the boundary of the manifold, where a ribbon graph in a bordism has
no point of its figure, and with the ends which lie on a coupon. -/
def planarRibbon (J : Set ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (V : WeightModuleB r) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) :=
  {z | ∃ s ∈ J, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (γ s, a • deriv γ s, b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv γ s, V)}

/-- The colour of the coupon of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, for `j = k + l`: the
canonical isomorphism `σ^k ⊗ σ^l → σ^j`, read without the factors `σ^0`, which are the unit
object and have no ribbon: the identity of `σ^l` for `k = 0`, the identity of `σ^k` for `l = 0`,
the identity of the unit object for `k = l = 0`, and the isomorphism from `σ^k ⊗ σ^l` to the
unit object for `j = 0`. -/
def pantsCoupon (k l j : ℤ) (h : j = k + l) : Arrow (WeightModuleB r) :=
  if k = 0 then
    if l = 0 then Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))) else Arrow.mk (𝟙 (sigmaModule r l))
  else if l = 0 then Arrow.mk (𝟙 (sigmaModule r k))
  else if hj : j = 0 then
    Arrow.mk ((WeightModuleB.sigmaTensorIso k l j h).hom ≫ (WeightModuleB.sigmaUnitIso j hj).inv)
  else Arrow.mk (WeightModuleB.sigmaTensorIso k l j h).hom

/-- The region of space occupied by the pants: the closed ball of radius `4` centred at the
origin, minus the open balls of radius `1` centred at `(-2, 0, 0)` and `(2, 0, 0)`. -/
def pantsRegion : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧ 1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
    1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2}

/-- The figure of the graph of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, in the plane of second
coordinate `0`:

* three ribbons coloured by `V_0` on the first axis, directed towards negative first
  coordinate: from the left sphere to the outer sphere, from the right sphere to the left
  sphere, and from the outer sphere to the right sphere;
* a square coupon between the heights `2` and `3`, coloured by `CGP.pantsCoupon`;
* a ribbon coloured by `σ^k` from the top of the left sphere to the bottom base of the coupon,
  when `k ≠ 0`, a ribbon coloured by `σ^l` from the top of the right sphere to the bottom base
  of the coupon, when `l ≠ 0`, and a ribbon coloured by `σ^j` from the top base of the coupon to
  the top of the outer sphere, when `j ≠ 0`; they are vertical near their ends.

The ends of the ribbons on the three spheres are not points of the figure; the ends on the
coupon are. -/
def pantsFigure (k l j : ℤ) (h : j = k + l) : Figure (WeightModuleB r) :=
  (planarRibbon (Ioo 0 1) (fun s => (-3 - s, 0, 0)) (typicalModule r 0) ∪
      planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) (typicalModule r 0) ∪
      planarRibbon (Ioo 0 1) (fun s => (4 - s, 0, 0)) (typicalModule r 0) ∪
      {z | k ≠ 0 ∧ z ∈ planarRibbon (Ioc 0 1)
        (fun s => (-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s)) (sigmaModule r k)} ∪
      {z | l ≠ 0 ∧ z ∈ planarRibbon (Ioc 0 1)
        (fun s => (2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s)) (sigmaModule r l)} ∪
      {z | j ≠ 0 ∧ z ∈ planarRibbon (Ico 0 1) (fun s => (0, 0, 3 + s)) (sigmaModule r j)},
    {(unitSquare.domRestrict fun q => (-1 + 2 * q.1, 0, 2 + q.2), pantsCoupon k l j h)})

namespace DecoratedCobordism

/-- The decorated cobordism `M` from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, for `j = k + l`, is the
**three-dimensional pants** `P_{k,l}^{k+l}`: there is a map `ι` which identifies its manifold
with the closed ball of radius `4` centred at the origin of space minus the open balls of
radius `1` centred at `(-2, 0, 0)` and `(2, 0, 0)`, such that

* the boundary is parametrised in the obvious way: `Ŝ_k` by the sphere around `(-2, 0, 0)`,
  `Ŝ_l` by the sphere around `(2, 0, 0)` and `Ŝ_j` by the sphere of radius `4`, through the
  translations and the homothety, and the collars are radial;
* the graph lies in the plane of second coordinate `0` and is the graph of `CGP.pantsFigure`:
  ribbons coloured by `V_0` on the first axis, which join the points coloured by `V_0` of the
  three spheres, and ribbons coloured by `σ^k`, `σ^l` and `σ^j` which join the tops of the three
  spheres to a coupon coloured by the identity `σ^k ⊗ σ^l → σ^j`;
* the class vanishes on every path between base points of the boundary spheres, which are at
  their lowest points, that stays in the part of negative third coordinate;
* the weight is `0`.

See more: bcgp-non-semisimple-tqft p.26
See more: bcgp-non-semisimple-tqft p.27
Convention: a relation between representatives, with radial collars; the source's picture is read as straight ribbons on the first axis and ribbons to a square coupon, drawn with the directions and framing of `CGP.CobordismGraph`; a ribbon coloured by `σ^0` is absent, as `Ŝ_0` has no such point. -/
def IsPants (k l j : ℤ) (h : j = k + l)
    (M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)) : Prop :=
  ∃ ι : M.toBordismB.carrier → ℝ × ℝ × ℝ,
    IsSpaceModel M.toBordismB ι pantsRegion ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.inCollar (u, Sum.inl x)) = spherePoint (-2) (1 + u.1 0) x ∧
        ι (M.toBordismB.inCollar (u, Sum.inr x)) = spherePoint 2 (1 + u.1 0) x ∧
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (4 - u.1 0) x) ∧
    M.graph.figure.image ι = pantsFigure k l j h ∧
    (∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
      (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
          M.cohomologyClass = 0) ∧
    M.weight = 0

/-- The decorated cobordism `M` from the empty surface to `Ŝ_0` is the **unit ball** `u_0`: there
is a map `ι` which identifies its manifold with the closed unit ball of space, such that the
boundary is parametrised by the unit sphere itself, with radial collars; the graph is the
straight ribbon coloured by `V_0` which joins the two marked points of `Ŝ_0`, an unknotted arc;
and the weight is `0`.  The class is then the unique one for which the colour of the ribbon is
compatible.

See more: bcgp-non-semisimple-tqft p.26
See more: bcgp-non-semisimple-tqft p.22
Convention: a relation between representatives, with radial collars; the unknotted arc is the diameter on the first axis, drawn with the direction and framing of `CGP.CobordismGraph`, from the negative point to the positive point; the weight, which the source does not mention, is `0`. -/
def IsUnitBall (M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)) : Prop :=
  ∃ ι : M.toBordismB.carrier → ℝ × ℝ × ℝ,
    IsSpaceModel M.toBordismB ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M.toBordismB.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) x) ∧
    M.graph.figure.image ι =
      (planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) (typicalModule r 0), ∅) ∧
    M.weight = 0

end DecoratedCobordism

end CGP

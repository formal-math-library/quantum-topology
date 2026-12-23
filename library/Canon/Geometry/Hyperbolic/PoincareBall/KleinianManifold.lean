/-
The Kleinian manifold of a group of hyperbolic isometries.
-/
import Canon.Geometry.Hyperbolic.PoincareBall.LimitSet
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The Kleinian manifold of a group of hyperbolic isometries

Hyperbolic space is the open unit ball of a real inner product space `E` (the Poincaré ball
model, hyperbolic `n`-space for `E = EuclideanSpace ℝ (Fin n)`), its sphere at infinity is the unit
sphere of `E`, and the two together are the closed unit ball. A group `Γ` of isometries of
hyperbolic space acts on the sphere at infinity as well: an isometry `γ` carries a point `p` of the
sphere to the limit of `γ u` as the point `u` of the open ball tends to `p`. The part `D_Γ` of the
sphere at infinity outside the limit set of `Γ` is the domain of discontinuity, and the space of
orbits of `Γ` in `Hⁿ ∪ D_Γ` is the Kleinian manifold of `Γ`.

## Main definitions

* `PoincareBall.KleinianManifold.domainOfDiscontinuity Γ`: the part of the sphere at infinity
  outside the limit set.
* `PoincareBall.KleinianManifold.CarriesTo f p q`: the isometry `f`, extended to the sphere at
  infinity, sends `p` to `q`.
* `PoincareBall.KleinianManifold Γ`: the space of orbits `(Hⁿ ∪ D_Γ) / Γ`, a topological space.
* `PoincareBall.KleinianManifold.mk Γ`: the projection from `Hⁿ ∪ D_Γ` onto it.
-/

noncomputable section

open Filter Topology

namespace PoincareBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace KleinianManifold

/-- The *domain of discontinuity* `D_Γ` of a group `Γ` of isometries of hyperbolic space: the part
of the sphere at infinity, the unit sphere of `E`, that lies outside the limit set of `Γ`. The
limit set is taken from the orbit of the centre of the ball. -/
def domainOfDiscontinuity (Γ : Subgroup (isometryGroup E)) : Set E :=
  Metric.sphere 0 1 \ limitSet Γ ⟨0, Metric.mem_ball_self one_pos⟩

/-- The bijection `f` of the open unit ball *carries* the point `p` of `E` *to* the point `q`:
`f u` tends to `q` as the point `u` of the open ball tends to `p`, and `f⁻¹ v` tends to `p` as the
point `v` of the open ball tends to `q`. For `p` in the open ball and `f` an isometry this says
`q = f p`; for `p` on the unit sphere it says that the extension of `f` to the sphere at infinity
sends `p` to `q`, and that of `f⁻¹` sends `q` back to `p`. Only points of the closed unit ball
are meant: outside it the two conditions are empty. -/
def CarriesTo (f : Equiv.Perm (Metric.ball (0 : E) 1)) (p q : E) : Prop :=
  Tendsto (fun u : Metric.ball (0 : E) 1 => (f u : E)) (comap Subtype.val (𝓝 p)) (𝓝 q) ∧
    Tendsto (fun v : Metric.ball (0 : E) 1 => (f.symm v : E)) (comap Subtype.val (𝓝 q)) (𝓝 p)

end KleinianManifold

/-- The *Kleinian manifold* `O_Γ = (Hⁿ ∪ D_Γ) / Γ` of a group `Γ` of isometries of hyperbolic
space: the union of hyperbolic space, the open unit ball of `E`, with the domain of discontinuity
`D_Γ` of `Γ` on the sphere at infinity, taken inside the closed unit ball, in which two points are
identified when an element of `Γ` carries one to the other, with the quotient topology.
`KleinianManifold.mk Γ` is the projection from `Hⁿ ∪ D_Γ`.

See more: thurston-gt3m-notes p.194
See more: thurston-gt3m-notes p.195
See more: thurston-gt3m-notes p.207; thurston-gt3m-notes p.195 ; thurston-gt3m-notes p.194
Convention: the notion is the space of orbits with its quotient topology, for every group of isometries of the Poincaré ball of any real inner product space (the source has hyperbolic `n`-space, `n ≥ 2`); that the group is discrete is a property, not a datum. -/
def KleinianManifold (Γ : Subgroup (isometryGroup E)) : TopCat :=
  @TopCat.of
    (Quot fun p q : ↥(Metric.ball (0 : E) 1 ∪ KleinianManifold.domainOfDiscontinuity Γ) =>
      ∃ γ : Γ, KleinianManifold.CarriesTo
        ((γ : isometryGroup E) : Equiv.Perm (Metric.ball (0 : E) 1)) p q)
    instTopologicalSpaceQuot

/-- The projection from `Hⁿ ∪ D_Γ` onto the Kleinian manifold, which sends a point to its orbit
under `Γ`. -/
def KleinianManifold.mk (Γ : Subgroup (isometryGroup E))
    (p : ↥(Metric.ball (0 : E) 1 ∪ KleinianManifold.domainOfDiscontinuity Γ)) :
    KleinianManifold Γ :=
  Quot.mk _ p

end PoincareBall

end

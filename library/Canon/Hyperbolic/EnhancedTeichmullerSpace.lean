/-
The enhanced Teichmüller space of a punctured surface.
-/
import Canon.Teichmuller.Uniformization
import Canon.Topology.Isotopy
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen

/-!
# The enhanced Teichmüller space

A complete hyperbolic metric on a surface `S` is seen through a uniformising projection
`p : ℍ → S`: the metric is the one for which `p` is a local isometry.  The convex core of the
metric is the least closed, convex, non-empty subset of `S`; an enhancement chooses an
orientation of each geodesic of its boundary, and the enhanced Teichmüller space is the space of
the enhanced metrics up to isotopy.  Its topology is that of the projections, uniform on compact
sets, refined by the signed lengths of the boundary geodesics, of which the two orientations of a
geodesic give opposite values and a cusp gives `0`.

## Main definitions

* `Hyperbolic.IsConvexFor p C`: the subset `C` is convex for the metric of `p`.
* `Hyperbolic.metricCore p`: the convex core of the metric of `p`.
* `Hyperbolic.coreBoundaryGeodesics p`: the unit speed parametrisations of its boundary geodesics.
* `Hyperbolic.EnhancedMetric S`: the enhanced complete hyperbolic metrics of `S`.
* `Hyperbolic.closedLengths o ℓ`: the lengths of the closed geodesics parametrised in `o` that are
  freely homotopic to the loop `ℓ`.
* `Hyperbolic.EnhancedMetric.signedLength m ℓ`: the length of the boundary geodesic in the class of
  `ℓ`, with the sign of its orientation.
* `Hyperbolic.EnhancedTeichmullerSpace S`: the enhanced Teichmüller space.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

universe u

namespace Hyperbolic

variable {S : Type u}

/-- The subset `C` of `S` is convex for the metric of the projection `p`: every geodesic segment
of `S` with both ends in `C` lies in `C`, which is to say that every segment of the hyperbolic
plane between two points over `C` lies over `C`. -/
def IsConvexFor (p : ℍ → S) (C : Set S) : Prop :=
  ∀ z w u : ℍ, p z ∈ C → p w ∈ C → dist z u + dist u w = dist z w → p u ∈ C

variable [TopologicalSpace S]

/-- The convex core of the metric of `p`: the least closed, convex, non-empty subset, written as
the intersection of all of them. -/
def metricCore (p : ℍ → S) : Set S :=
  ⋂₀ {C | IsClosed C ∧ C.Nonempty ∧ IsConvexFor p C}

/-- The geodesics of the boundary of the convex core, with unit speed parameters: the images
under `p` of the isometric lines of the hyperbolic plane that stay in the boundary. -/
def coreBoundaryGeodesics (p : ℍ → S) : Set (ℝ → S) :=
  {γ | ∃ c : ℝ → ℍ, Isometry c ∧ γ = p ∘ c ∧ Set.range γ ⊆ frontier (metricCore p)}

/-- An enhanced complete hyperbolic metric on `S`: a projection `proj` from the hyperbolic plane
that presents `S` as its quotient by a discrete group acting freely, with a set `orientation` of
unit speed parametrisations of the boundary geodesics of the convex core that is stable under
shifts of the parameter and contains, of each parametrisation and its reversal, exactly one.

See more: liu-quantum-teichmuller-noncommutative p.4
Convention: a metric is given by a projection from the upper half-plane presenting `S` as a quotient, so that only orientable surfaces without boundary have one; an orientation of a geodesic is the set of its unit speed parametrisations in that direction. -/
structure EnhancedMetric (S : Type u) [TopologicalSpace S] where
  /-- The projection that carries the metric of the hyperbolic plane to `S`. -/
  proj : ℍ → S
  /-- The projection presents `S` as a quotient of the hyperbolic plane. -/
  isUniformization : ∃ Δ : Subgroup SL(2, ℝ), Teichmuller.IsUniformization Δ proj
  /-- The positively oriented parametrisations of the boundary geodesics. -/
  orientation : Set (ℝ → S)
  /-- Only boundary geodesics are oriented. -/
  subset_boundary : orientation ⊆ coreBoundaryGeodesics proj
  /-- A shift of the parameter keeps the orientation. -/
  shift_mem : ∀ γ ∈ orientation, ∀ s : ℝ, (fun t => γ (t + s)) ∈ orientation
  /-- Exactly one of the two directions of every boundary geodesic is chosen. -/
  mem_iff_reverse_not_mem : ∀ γ ∈ coreBoundaryGeodesics proj,
    γ ∈ orientation ↔ (fun t => γ (-t)) ∉ orientation

/-- Two enhanced metrics are isotopic: a homeomorphism `h` of `S` isotopic to the identity is an
isometry between the two metrics, in that it lifts to an isometry of the hyperbolic plane, and
carries the one orientation to the other. -/
def EnhancedMetric.IsIsotopic (m m' : EnhancedMetric S) : Prop :=
  ∃ (h : S ≃ₜ S) (g : ℍ ≃ᵢ ℍ), h.IsotopicB (Homeomorph.refl S) ∧
    h ∘ m.proj = m'.proj ∘ g ∧ (fun γ : ℝ → S => h ∘ γ) '' m.orientation = m'.orientation

/-- The lengths of the closed geodesics parametrised in `o` in the free homotopy class of the loop
`ℓ`: the numbers `L > 0` for which some `γ` in `o`, run through once on `[0, L]`, is a loop
homotopic to `ℓ`. -/
def closedLengths (o : Set (ℝ → S)) (ℓ : C(Circle, S)) : Set ℝ :=
  {L | 0 < L ∧ ∃ γ ∈ o, ∃ c : C(Circle, S),
    (∀ t : ℝ, c (Circle.exp (2 * Real.pi * t / L)) = γ t) ∧ c.Homotopic ℓ}

/-- The signed length of the loop `ℓ` in an enhanced metric: the length of the boundary geodesic
that is freely homotopic to it, counted positively when `ℓ` runs in the chosen direction and
negatively when it runs in the other one; it is `0` when there is no such geodesic. -/
noncomputable def EnhancedMetric.signedLength (m : EnhancedMetric S) (ℓ : C(Circle, S)) : ℝ :=
  sSup (closedLengths m.orientation ℓ) -
    sSup (closedLengths ((fun (γ : ℝ → S) t => γ (-t)) '' m.orientation) ℓ)

/-- The projection of an enhanced metric, as a continuous map. -/
def EnhancedMetric.projMap (m : EnhancedMetric S) : C(ℍ, S) :=
  ⟨m.proj, let ⟨_, h⟩ := m.isUniformization; h.2.2.1.continuous⟩

/-- Enhanced metrics are near when their projections are near on compact sets and the signed
lengths of their boundary geodesics are near. -/
noncomputable instance EnhancedMetric.instTopologicalSpace :
    TopologicalSpace (EnhancedMetric S) :=
  .induced (fun m => (m.projMap, m.signedLength)) inferInstance

variable (S) in
/-- The *enhanced Teichmüller space* of the surface `S`: the complete hyperbolic metrics of `S`,
of finite or infinite area, each with an orientation of every boundary geodesic of its convex
core, up to isotopy, an isotopy moving the metric and the orientations together.  It carries the
topology inherited from that of `T(S)`: enhanced metrics are near when their projections are near
on compact sets and so are the signed lengths of the boundary geodesics, which tell the two
orientations of a geodesic apart, and the classes have the quotient topology.

See more: liu-quantum-teichmuller-noncommutative p.4
See more: bonahon-liu-quantum-teichmuller-representations p.20
Convention: a metric is a projection from the half-plane presenting S as a quotient, up to its isometries; T(S) has the compact-open topology of these; orientations enter by signed lengths of boundary geodesics; isotopies are topological; S is any space (source: oriented, punctured, χ < 0). -/
noncomputable def EnhancedTeichmullerSpace : TopCat.{u} :=
  TopCat.of (Quot (EnhancedMetric.IsIsotopic (S := S)))

end Hyperbolic

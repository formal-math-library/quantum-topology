/-
Bare maps of compact Riemann surfaces with boundary, and convergence off finitely many points.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered

/-!
# Bare maps

The curves of a skein-valued count are maps of compact Riemann surfaces with boundary that are
constant on no component.  A nodal curve is represented by its normalisation, so that a family of
smooth curves which degenerates to a nodal one tends to a map of a smooth surface off the finite
set of the points over the nodes.

## Main definitions

* `SkeinCount.BareMap`: bare maps.
* `SkeinCount.BareMap.IsIsomorphic`: bare maps that differ by a biholomorphism of the domains.
* `SkeinCount.BareMap.approach`: convergence off a finite set.
* `SkeinCount.BareMap.reduced`: the bare maps without closed components.
-/

open Filter Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

open EuclideanHalfSpace in
/-- The map `f` of Riemann surfaces with boundary is **holomorphic up to `δ`**: it is continuous,
and at interior points it is smooth and `|∂̄f| ≤ δ |∂f|`, so that it changes the complex structure by
at most `δ`.  This is read in the charts, as for `BorderedRiemannSurface.IsHolomorphic`. -/
def IsHolomorphicUpTo {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] (δ : ℝ) (f : S → T) : Prop :=
  Continuous f ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) S, ∀ e' ∈ atlas (EuclideanHalfSpace 2) T,
    ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source) →
      let g : ℂ → ℂ := toComplex ∘ (e' ∘ f ∘ e.symm) ∘ ofComplex
      ContDiffAt ℝ ∞ g z ∧ ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤
        δ * ‖fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I‖

variable {X : Type} [TopologicalSpace X]

/-- A **bare map** to `(X, L)`: a continuous map to `X` of a compact Riemann surface with boundary,
possibly disconnected or empty, that sends the boundary into `L` and is constant on no component.

See more: ekholm-shende-skeins-branes p.13
See more: ekholm-shende-skeins-branes p.24
Convention: the domain is smooth; a map of a nodal curve is represented by the map of the normalisation, which solves the same equations; holomorphy is asked apart, in `BareMap.IsHolomorphic`. -/
structure BareMap (L : Set X) where
  /-- The domain. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [borderedRiemannSurface : BorderedRiemannSurface carrier]
  [compactSpace : CompactSpace carrier]
  /-- The map. -/
  toFun : carrier → X
  continuous_toFun : Continuous toFun
  mapsTo_boundary : MapsTo toFun ((𝓡∂ 2).boundary carrier) L
  isBare : ∀ p, ∃ q ∈ connectedComponent p, toFun q ≠ toFun p

namespace BareMap

variable {L : Set X} (u v : BareMap L)

instance : TopologicalSpace u.carrier := u.topologicalSpace

instance : ChartedSpace (EuclideanHalfSpace 2) u.carrier := u.chartedSpace

instance : BorderedRiemannSurface u.carrier := u.borderedRiemannSurface

instance : CompactSpace u.carrier := u.compactSpace

/-- The bare maps differ by a biholomorphism of their domains. -/
def IsIsomorphic : Prop :=
  ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, BorderedRiemannSurface.IsBiholomorphism e ∧
    v.toFun ∘ e = u.toFun

variable {u v} in
/-- The map `v`, with the part `ψ` of its domain, is close to `u` off `W`.

Near the complement of `W` the map `ψ` is an open embedding that changes the complex structure by at
most `δ`, and `v ∘ ψ` is close to `u` there, in the sense of the neighbourhood `U` of the graph of
`u`.  The rest of its domain `v` sends close to the image of `W`. -/
def IsCloseOff (W : Set u.carrier) (U : Set (u.carrier × X)) (δ : ℝ) (ψ : u.carrier → v.carrier) :
    Prop :=
  (∃ O : Opens u.carrier, Wᶜ ⊆ O ∧ IsOpenEmbedding (fun p : O => ψ p) ∧
      IsHolomorphicUpTo δ fun p : O => ψ p) ∧
    (∀ p ∉ W, (p, v.toFun (ψ p)) ∈ U) ∧ ∀ q ∉ ψ '' Wᶜ, ∃ p ∈ W, (p, v.toFun q) ∈ U

/-- The bare maps `v` that **tend to** `u` off the finite set `P`, each with the embedding of most
of the domain of `u` in its own.  Off each neighbourhood of `P` the maps and the complex structures
of their domains converge uniformly.  Nodes over `P` may be smoothed, and components that become
constant at a point of `P` may be attached.

See more: ekholm-shende-skeins-branes p.24
Convention: what shrinks to a point of `P` may be any part of a domain, not only a neck; the maps converge without their derivatives, as bare maps are only continuous; for maps that are holomorphic for one tame almost complex structure the embeddings can be chosen so that the derivatives converge too. -/
def approach (P : Finset u.carrier) : Filter (Σ v : BareMap L, u.carrier → v.carrier) :=
  ⨅ W ∈ {W : Set u.carrier | IsOpen W ∧ ↑P ⊆ W},
    ⨅ U ∈ {U : Set (u.carrier × X) | IsOpen U ∧ ∀ p, (p, u.toFun p) ∈ U},
      ⨅ δ ∈ Ioi (0 : ℝ), 𝓟 {q | IsCloseOff W U δ q.2}

variable (L) in
/-- The bare maps **without closed components**: each component of the domain has boundary points.

See more: ekholm-shende-skeins-branes p.43 -/
def reduced : Set (BareMap L) :=
  {u | ∀ p, ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).boundary u.carrier}

end BareMap

end SkeinCount

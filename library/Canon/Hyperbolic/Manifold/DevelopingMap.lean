/-
The developing map of a hyperbolic 3-manifold by analytic continuation, its holonomy, and
completeness in the sense of Thurston.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Hyperbolic.Manifold.HyperbolicSpace
import Canon.Topology.Covering.Deck
import Canon.Topology.UniversalCover
import Mathlib.Analysis.Analytic.Basic

/-!
# Developing maps by analytic continuation

Let `X` be a 3-manifold with a hyperbolic structure: charts into hyperbolic 3-space `H³` that
differ by isometries. Isometries of `H³` are real analytic, so the charts make `X` a real analytic
manifold, and a chart at the base point can be continued analytically along the paths that start
there. On the universal cover of `X` the continuations fit together to the developing map, and each
covering transformation changes the developing map by an isometry of `H³`, its holonomy. The
structure is complete, in the sense of Thurston, when the developing map is a covering map.

## Main definitions

* `ComparisonTheorems.Developing.ChartAt H x`: the charts of `H` at the point `x`.
* `ComparisonTheorems.Developing.IsAnalyticContinuation H φ₀ α f`: the maps `f s` continue the chart `φ₀`
  analytically along the path `α`.
* `ComparisonTheorems.Developing.IsDevelopingMap H p e₀ φ₀ D`: the map `D` on the universal cover is the
  developing map that continues the chart `φ₀`.
* `ComparisonTheorems.Developing.IsHolonomy H p D h`: the homomorphism `h` is the holonomy of the
  developing map `D`.
* `ComparisonTheorems.Developing.IsComplete H`: the developing map is a covering map.
* `ComparisonTheorems.Developing.projection S`: the projection of `H³` onto an orbit space of `H³`.
-/

open Hyperbolic Topology unitInterval

noncomputable section

namespace ComparisonTheorems.Developing

universe u v

variable {X : Type u} [TopologicalSpace X] {E : Type v} [TopologicalSpace E]

/-- A chart of the hyperbolic structure `H` at the point `x`: one of the charts of `H`, a
homeomorphism from an open subset of `X` onto an open subset of `H³`, whose domain contains `x`.

See more: thurston-gt3m-notes p.44
Convention: the model space is `H³`, the structure group its full isometry group. -/
structure ChartAt (H : HyperbolicStructure X) (x : X) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph X H3
  /-- It is a chart of the structure. -/
  mem_atlas : chart ∈ H.atlas
  /-- Its domain contains the point. -/
  mem_source : x ∈ chart.source

/-- The map `f` from the hyperbolic manifold `X` to `H³` is real analytic at the point `x`: in the
coordinates `(z, t)` of `H³` and of a chart `φ` at `x` it is given near `x` by a map
`F : ℂ × ℝ → ℂ × ℝ` that is real analytic at `φ x`. -/
def IsAnalyticAt (H : HyperbolicStructure X) (f : X → H3) (x : X) : Prop :=
  ∃ (φ : ChartAt H x) (F : ℂ × ℝ → ℂ × ℝ), AnalyticAt ℝ F ((φ.chart x).z, (φ.chart x).t) ∧
    ∀ᶠ y in 𝓝 x, ((f y).z, (f y).t) = F ((φ.chart y).z, (φ.chart y).t)

/-- The maps `f s`, for `0 ≤ s ≤ 1`, are an analytic continuation of the chart `φ₀` along the path
`α` of the hyperbolic manifold `X`: each `f s` is real analytic at `α s`, near the start of the
path `f 0` is the chart `φ₀`, and for all `s'` near `s` the map `f s'` agrees with `f s` near
`α s'`. Only the values of `f s` near `α s` matter.

See more: thurston-gt3m-notes p.44
Convention: the model space is `H³`, the structure group its full isometry group. -/
structure IsAnalyticContinuation (H : HyperbolicStructure X) {x y : X} (φ₀ : ChartAt H x)
    (α : Path x y) (f : I → X → H3) : Prop where
  /-- Each map is real analytic at the point of the path to which it belongs. -/
  isAnalyticAt : ∀ s, IsAnalyticAt H (f s) (α s)
  /-- The continuation starts with the chart. -/
  eventually_eq_chart : ∀ᶠ z in 𝓝 x, f 0 z = φ₀.chart z
  /-- Maps that belong to nearby points of the path agree. -/
  eventually_eq : ∀ s, ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (α s'), f s' z = f s z

/-- The map `D : E → H³` is the developing map of the hyperbolic structure `H` on `X` that continues
the chart `φ₀`: the map `p : E → X` is a universal covering, `φ₀` is a chart at the image of the
base point `e₀`, and for every path `a` from `e₀` to a point `e` of `E` the chart `φ₀` has an
analytic continuation along the path `p ∘ a` of `X` whose last map sends `p e` to `D e`.

See more: thurston-gt3m-notes p.45
Convention: the model space is `H³`, the structure group its full isometry group. -/
structure IsDevelopingMap (H : HyperbolicStructure X) (p : C(E, X)) (e₀ : E)
    (φ₀ : ChartAt H (p e₀)) (D : E → H3) : Prop where
  /-- The map `p` is a universal covering. -/
  isUniversalCovering : IsUniversalCovering p e₀ (p e₀)
  /-- The value of the developing map at the end of a path is that of the continuation. -/
  exists_continuation : ∀ (e : E) (a : Path e₀ e), ∃ f : I → X → H3,
    IsAnalyticContinuation H φ₀ (a.map p.continuous) f ∧ D e = f 1 (p e)

/-- The homomorphism `h` from the group of covering transformations of the universal covering
`p : E → X` to the isometry group of `H³` is the holonomy of the hyperbolic structure `H` on `X`
for the developing map `D`: `D ∘ T = h T ∘ D` for every covering transformation `T`.

See more: thurston-gt3m-notes p.45
Convention: the model space is `H³`, the structure group its full isometry group. -/
structure IsHolonomy (H : HyperbolicStructure X) (p : C(E, X)) (D : E → H3)
    (h : deckTransformations p →* (H3 ≃ᵢ H3)) : Prop where
  /-- The map `D` is a developing map of the structure. -/
  isDevelopingMap : ∃ (e₀ : E) (φ₀ : ChartAt H (p e₀)), IsDevelopingMap H p e₀ φ₀ D
  /-- A covering transformation changes the developing map by its holonomy. -/
  comp_eq : ∀ T : deckTransformations p, D ∘ (T : E ≃ₜ E) = h T ∘ D

/-- The hyperbolic structure `H` on `X` is complete in the sense of Thurston: its developing map,
from a universal covering space of `X` to `H³`, is a covering map, for every universal covering,
base point and chart. If `X` is connected, it is enough that this is so for one choice of them.

See more: thurston-gt3m-notes p.45
Convention: the model space is `H³`, the structure group its full isometry group. -/
def IsComplete (H : HyperbolicStructure X) : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] (p : C(E, X)) (e₀ : E) (φ₀ : ChartAt H (p e₀)) (D : E → H3),
    IsDevelopingMap H p e₀ φ₀ D → IsCoveringMap D

/-- The projection `H³ → H³/Γ → X` of a complete hyperbolic structure on `X` given by a group `Γ` of
isometries of `H³` and a homeomorphism from `X` onto the orbit space `H³/Γ`: a point of `H³` goes to
the point of `X` that corresponds to its orbit.

See more: purcell-hyperbolic-knot-theory p.99 -/
def projection (S : CompleteStructure X) : H3 → X :=
  fun q => S.homeomorph.symm (Quotient.mk _ q)

end ComparisonTheorems.Developing

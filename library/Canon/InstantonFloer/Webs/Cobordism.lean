/-
The maps on instanton homology induced by foams in `[0, 1] × ℝ³`.
-/
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Atlas

/-!
# The cobordism map of a foam

A foam from `K₀` to `K₁` is completed to a singular set in `ℝ × S³` by two half-cylinders on the
webs and by a Hopf link at infinity for each time, which lies in a marked ball.  Normal coordinates
along the singular set make this smooth pair a bifold.  A metric on it that is a product on the two
half-cylinders, with perturbations in their collars, gives moduli spaces of perturbed
anti-self-dual marked connections that tend to critical points at the two ends.  The entry of the
map of chains from `x` to `y` is the number modulo two of those of index zero.

## Main definitions

* `InstantonWeb.foamSharpSet`: the singular set of the completed cobordism.
* `InstantonWeb.CylinderCobordism`, `InstantonWeb.CylinderCobordism.IsInstanton`: auxiliary data
  on a cobordism with cylindrical ends and its moduli spaces.
* `InstantonWeb.CylinderCobordism.chainMap`, `InstantonWeb.CylinderCobordism.inducedMap`,
  `InstantonWeb.CylinderCobordism.InducesMap`: the map of chains and the map of homology.
* `InstantonWeb.Foam.tetrahedralPoints`, `InstantonWeb.Foam.regularTetrahedralPoints`: the points
  of a foam at which four seams meet, and those at which it is in standard position.
* `InstantonWeb.CobordismData`: auxiliary data on the cobordism of a foam.
-/

open scoped Manifold ContDiff
open Set Metric
open FoamBifolds (tetrahedralCone)

noncomputable section

namespace InstantonWeb

/-- The line times the 3-sphere. -/
abbrev CylinderSpace : Type := ℝ × ThreeSphere

variable {K₀ K₁ : Web}

/-- The foam with half-cylinders attached at both ends, in `ℝ × S³`, and at each time `t` the
standard Hopf link of size `ρ t` at infinity. -/
def foamSharpSet (F : Foam K₀ K₁) (ρ : ℝ → ℝ) : Set CylinderSpace :=
  {p | p.2 ∈ toSphere '' {x | (p.1, x) ∈ F.carrier ∨ p.1 < 0 ∧ x ∈ K₀.carrier ∨
      1 < p.1 ∧ x ∈ K₁.carrier} ∨
    p.2 ∈ fromInfinity '' hopfLink (ρ p.1)}

/-- The marked region: at each time the ball of radius `ρ t` at infinity. -/
def markedTube (ρ : ℝ → ℝ) : Set CylinderSpace :=
  {p | p.2 ∈ markedBall (ρ p.1)}

/-- The surface dual to `w₂`: at each time the arc between the circles of the Hopf link. -/
def hopfBand (ρ : ℝ → ℝ) : Set CylinderSpace :=
  {p | p.2 ∈ hopfArc (ρ p.1)}

/-- The point of `ℝ⁴` at the time `t` over the point `x` of `ℝ³`. -/
def timeCons (t : ℝ) (x : Coord 3) : Coord 4 :=
  WithLp.toLp 2 (Fin.cons t fun k => x k)

/-- The point of `ℝ³` under a point of `ℝ⁴`. -/
def spacePart (z : Coord 4) : Coord 3 :=
  WithLp.toLp 2 fun k => z k.succ

/-- The Gram matrix of the product of `dt²` with a Gram matrix. -/
def productGram (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun k => Fin.cons 0 (G k))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
  {S U w S' U' w' : Set M} {A₃ : BifoldAtlas 3 I M S}

/-- Over the times in `T` the charts of the bifold `A` given by `index` are the products of `T`
with the charts of a 3-dimensional bifold, and the metric is the product metric.  Over these times
`A` is isometric to the product of the line with the 3-dimensional bifold:
`InstantonWeb.ProductEnd.isIsometryAt_product`.  Conversely, wherever `A` is isometric to this
product it has such an end once the product charts are added to its atlas
(`InstantonWeb.ProductEnd.exists_iff`).

See more: kronheimer-mrowka-tait-colorings-instanton p.22
Convention: a half-cylinder is attached to each end, so the product collar is all of it. -/
structure ProductEnd (g : BifoldMetric A) (g₃ : BifoldMetric A₃) (T : Set ℝ) where
  /-- The product charts. -/
  index : A₃.Index → A.Index
  /-- Their axes. -/
  axes_index : ∀ i, A.axes (index i) = (A₃.axes i).map (Fin.succEmb 3)
  /-- Their domains. -/
  domain_index : ∀ i, A.domain (index i) = {z | z 0 ∈ T ∧ spacePart z ∈ A₃.domain i}
  /-- They are products. -/
  chart_index : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i,
    A.chart (index i) (timeCons t x) = (t, A₃.chart i x)
  /-- The metric is the product metric. -/
  gram_index : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i,
    g.gram (index i) (timeCons t x) = productGram (g₃.gram i x)

/-- A perturbation on a cylindrical end, as a function of the distance `s` from its beginning: a
cut-off function, `0` near `s = 0` and `1` from `s = 1` on, for the perturbation of the end, and a
bump function supported in `[0, 1]` for an auxiliary one. A cut-off function on the half-line that
vanishes near `0` and is one on `[1, ∞)`, a bump function with support in `[0, 1]` and an auxiliary
perturbation belong to exactly one such perturbation, and no other functions do:
`InstantonWeb.existsUnique_endPerturbation_iff`.

See more: kronheimer-mrowka-tait-colorings-instanton p.22 ; kronheimer-mrowka-unknot-detector p.38
Convention: the perturbation is a holonomy perturbation of each slice, multiplied by a function of time, as usual; `auxiliary` is the secondary perturbation, one at each end; that of the end is not repeated; they combine as `cutoff • V + bump • V'` in the equation of instantons. -/
structure EndPerturbation (A₃ : BifoldAtlas 3 I M S) (U w : Set M) where
  /-- The factor of the perturbation of the end. -/
  cutoff : ℝ → ℝ
  /-- The factor of the auxiliary perturbation. -/
  bump : ℝ → ℝ
  /-- The auxiliary perturbation. -/
  auxiliary : Perturbation A₃ U w
  /-- The factors are smooth. -/
  contDiff : ContDiff ℝ ∞ cutoff ∧ ContDiff ℝ ∞ bump
  /-- The cut-off function vanishes near the beginning of the end. -/
  cutoff_near : ∃ δ > 0, ∀ s ≤ δ, cutoff s = 0
  /-- The bump function vanishes up to the beginning of the end. -/
  bump_near : ∀ s ≤ 0, bump s = 0
  /-- From the distance `1` on the first is one and the second vanishes. -/
  far : ∀ s, 1 ≤ s → cutoff s = 1 ∧ bump s = 0

namespace EndPerturbation

variable (η : EndPerturbation A₃ U w) (g₃ : BifoldMetric A₃) (π : Perturbation A₃ U w)
  {P : BifoldBundle A₃} (L : SpinLift P (U \ (S ∪ w)))

/-- The perturbation term at the distance `s`, at the connection `B` of the slice. -/
def term (s : ℝ) (B : FrameOneForm A₃) : FrameOneForm A₃ :=
  η.cutoff s • π.gradient g₃ L B + η.bump s • η.auxiliary.gradient g₃ L B

/-- The derivative of the perturbation term in the direction `b`. -/
def termDeriv (s : ℝ) (B b : FrameOneForm A₃) : FrameOneForm A₃ :=
  η.cutoff s • π.gradientDeriv g₃ L B b + η.bump s • η.auxiliary.gradientDeriv g₃ L B b

end EndPerturbation

/-- The Hodge star of a 2-form in oriented 4-dimensional charts. -/
def starFour (g : BifoldMetric A) (β : FrameTwoForm A) : FrameTwoForm A :=
  fun i x μ ν => (2 * Real.sqrt (g.gram i x).det)⁻¹ • ∑ κ, ∑ l, ∑ r, ∑ σ,
    (g.gram i x μ κ * g.gram i x ν l *
      (Matrix.of fun a c => if ![κ, l, r, σ] a = c then (1 : ℝ) else 0).det) • β i x r σ

/-- The self-dual part `(β + *β) / 2` of a 2-form in oriented charts.  On an oriented Riemannian
manifold these are the components of the self-dual part of the form:
`InstantonWeb.selfDualPart_eq_manifold`.  It is self-dual in turn
(`InstantonWeb.starFour_selfDualPart`), since the star is an involution on 2-forms
(`InstantonWeb.starFour_starFour`).

See more: standard textbooks
Convention: off the domain of a chart, and wherever the determinant of the metric is not positive, the formula is kept with `0` for the inverse of `0`; these values are never used. -/
def selfDualPart (g : BifoldMetric A) (β : FrameTwoForm A) : FrameTwoForm A :=
  fun i x μ ν => (2 : ℝ)⁻¹ • (β i x μ ν + starFour g β i x μ ν)

namespace ProductEnd

variable {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ} (e : ProductEnd g g₃ T)
  {U₄ w₄ : Set (ℝ × M)}

/-- The spatial part of a 1-form at the time `t`. -/
def slice (B : FrameOneForm A) (t : ℝ) : FrameOneForm A₃ :=
  fun i x μ => B (e.index i) (timeCons t x) μ.succ

/-- The time part and the spatial part of a 1-form on the end, as a path. -/
def oneFormPath (B : FrameOneForm A) (t : ℝ) : FramePair A₃ :=
  (fun i x => B (e.index i) (timeCons t x) 0, e.slice B t)

/-- A function and the components with one time index of a 2-form on the end, as a path. -/
def formPath (v : FrameZeroForm A × FrameTwoForm A) (t : ℝ) : FramePair A₃ :=
  (fun i x => v.1 (e.index i) (timeCons t x),
    fun i x μ => v.2 (e.index i) (timeCons t x) 0 μ.succ)

/-- On the end the marked connection `c` lives on the pull-back of the marked bundle of `α`, and on
the far part `T'` its time part and the difference of its spatial part from `α` are exponentially
small. -/
def IsAsymptotic (c : MarkedConnection A U₄ w₄) (α : MarkedConnection A₃ U w) (T' : Set ℝ) :
    Prop :=
  (∀ i j x y, A₃.IsRegularPoint i x → A₃.IsRegularPoint j y →
      A₃.chart i x = A₃.chart j y → ∀ t ∈ T,
        c.bundle.transition (e.index i) (e.index j) (timeCons t x) (timeCons t y) =
          α.bundle.transition i j x y) ∧
    (∀ p ∈ α.spin.pieces, (e.index p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2}) ∈ c.spin.pieces) ∧
    (∀ p ∈ α.spin.pieces, ∀ q ∈ α.spin.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A₃.chart p.1 x = A₃.chart q.1 y → ∀ t ∈ T,
        c.spin.lift (e.index p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2})
            (e.index q.1, {z | z 0 ∈ T ∧ spacePart z ∈ q.2}) (timeCons t x) (timeCons t y) =
          α.spin.lift p q x y) ∧
    IsExpSmall T' fun t => e.oneFormPath c.form t - ((0 : FrameZeroForm A₃), α.form)

/-- The equation on the end: `F(∂ₜ, ·) + *F + V = 0`, with `V` the perturbation at the distance
`dist t` from the compact part. -/
def SolvesEquation (π : Perturbation A₃ U w) (η : EndPerturbation A₃ U w) (dist : ℝ → ℝ)
    (c : MarkedConnection A U₄ w₄) (α : MarkedConnection A₃ U w) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, ∀ μ,
    curvature c.form (e.index i) (timeCons t x) 0 μ.succ +
        starTwo g₃ (curvature (e.slice c.form t)) i x μ +
          η.term g₃ π α.spin (dist t) (e.slice c.form t) i x μ = 0

/-- The linearised equation on the end, with the self-dual 2-form `v` on the right. -/
def SolvesLinearized (π : Perturbation A₃ U w) (η : EndPerturbation A₃ U w) (dist : ℝ → ℝ)
    (c : MarkedConnection A U₄ w₄) (α : MarkedConnection A₃ U w) (u : FrameOneForm A)
    (v : FrameTwoForm A) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, ∀ μ,
    covCurl c.form u (e.index i) (timeCons t x) 0 μ.succ +
        starTwo g₃ (covCurl (e.slice c.form t) (e.slice u t)) i x μ +
          η.termDeriv g₃ π α.spin (dist t) (e.slice c.form t) (e.slice u t) i x μ =
      (2 : ℝ) • v (e.index i) (timeCons t x) 0 μ.succ

end ProductEnd

/-- Auxiliary choices on a marked bifold cobordism with cylindrical ends between two marked
3-dimensional bifolds, whose marking data restrict to theirs at the boundary: an oriented atlas with
convex charts, a metric that is a product on the ends and in a collar of each boundary component,
and perturbations on the ends, which are those of the bifolds beyond the distance `1` from the
boundary.  Every foam between two webs has such choices on its completed cobordism
(`FurtherProofs.FoamMaps.exists_foamCobordism`).  Over convex charts every bifold bundle has a
frame on each, so that the connections below are those on all bundles.  Two cobordisms with the data
at one end in common are joined there to one cobordism:
`FurtherProofs.FoamMaps.exists_composite_of_common_end`.

See more: kronheimer-mrowka-tait-colorings-instanton p.22
Convention: marking data are a region and a set dual to `w₂`; the underlying space is the line times that of the ends, as for foams in space; time runs from source to target; any bifolds, perturbations and marking sets are admitted, the source's case being closed ones, good perturbations and strong marking. -/
structure CylinderCobordism {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'}
    (g₀ : BifoldMetric A₃) (π₀ : Perturbation A₃ U w) (g₁ : BifoldMetric A₃')
    (π₁ : Perturbation A₃' U' w') (S₄ U₄ w₄ : Set (ℝ × M)) where
  /-- The bifold structure. -/
  atlas : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄
  /-- It is oriented. -/
  isOriented : atlas.IsOriented
  /-- The charts are convex, so that every bundle has a frame on each. -/
  convex_domain : ∀ i, Convex ℝ (atlas.domain i)
  /-- The metric. -/
  metric : BifoldMetric atlas
  /-- The end at `-∞`. -/
  left : ProductEnd metric g₀ (Iio 0)
  /-- The end at `+∞`. -/
  right : ProductEnd metric g₁ (Ioi 1)
  /-- The marking data are those of the source on the end at `-∞`. -/
  marking_left : ∀ t : ℝ, t < 0 → {p | (t, p) ∈ U₄} = U ∧ {p | (t, p) ∈ w₄} = w
  /-- The marking data are those of the target on the end at `+∞`. -/
  marking_right : ∀ t : ℝ, 1 < t → {p | (t, p) ∈ U₄} = U' ∧ {p | (t, p) ∈ w₄} = w'
  /-- The length of the product collar of the compact part at its left boundary. -/
  leftCollar : ℝ
  /-- The length of the product collar of the compact part at its right boundary. -/
  rightCollar : ℝ
  /-- The collars have positive lengths. -/
  collar_pos : 0 < leftCollar ∧ 0 < rightCollar
  /-- The perturbation on the left end, which begins after the collar. -/
  leftPerturbation : EndPerturbation A₃ U w
  /-- The perturbation on the right end, which begins after the collar. -/
  rightPerturbation : EndPerturbation A₃' U' w'

namespace CylinderCobordism

variable {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w}
  {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'} {U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄)

/-- A marked connection on the cobordism with its two limits. -/
abbrev Triple : Type _ :=
  MarkedConnection X.atlas U₄ w₄ × MarkedConnection A₃ U w × MarkedConnection A₃' U' w'

/-- The triple is an instanton: the connection tends to critical points at the two ends, it is
anti-self-dual between them and solves the perturbed equation on the ends. It tends to them
exponentially; for good perturbations every solution with these limits does, by
`InstantonWeb.CylinderCobordism.isInstanton_iff_tendsto`. They are the solutions of the equation
`F⁺ + V = 0` in the spaces `A₀ + L²_k`, `k ≥ 3`, of connections with these limits, up to gauge
transformations of class `L²_{k+1}` and of determinant one:
`InstantonWeb.CylinderCobordism.exists_carries_isInstanton` and
`InstantonWeb.CylinderCobordism.IsInstanton.exists_isSobolevSolution`.

See more: kronheimer-mrowka-tait-colorings-instanton p.22
Convention: exponential convergence is part of the notion, as for trajectories. -/
def IsInstanton (T : X.Triple) : Prop :=
  T.2.1.form ∈ criticalForms g₀ π₀ T.2.1.spin ∧ T.2.2.form ∈ criticalForms g₁ π₁ T.2.2.spin ∧
    X.left.IsAsymptotic T.1 T.2.1 (Iic (-1)) ∧ X.right.IsAsymptotic T.1 T.2.2 (Ici 2) ∧
    (∀ i, ∀ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∈ Icc 0 1 → ∀ μ ν,
      selfDualPart X.metric (curvature T.1.form) i z μ ν = 0) ∧
    X.left.SolvesEquation π₀ X.leftPerturbation (fun t => -t - X.leftCollar) T.1 T.2.1 ∧
    X.right.SolvesEquation π₁ X.rightPerturbation (fun t => t - 1 - X.rightCollar) T.1 T.2.2

/-- The variations of the connection: smooth 1-forms that decay exponentially at both ends. -/
def variations (T : X.Triple) : Set (FrameOneForm X.atlas) :=
  {u | T.1.bundle.IsOneForm u ∧ IsExpSmall (Iic (-1)) (X.left.oneFormPath u) ∧
    IsExpSmall (Ici 2) (X.right.oneFormPath u)}

/-- The target of the linearised operator: functions and self-dual 2-forms that decay
exponentially at both ends. -/
def obstructions (T : X.Triple) : Set (FrameZeroForm X.atlas × FrameTwoForm X.atlas) :=
  {v | T.1.bundle.IsZeroForm v.1 ∧ T.1.bundle.IsTwoForm v.2 ∧
    (∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν, selfDualPart X.metric v.2 i z μ ν = v.2 i z μ ν) ∧
    IsExpSmall (Iic (-1)) (X.left.formPath v) ∧ IsExpSmall (Ici 2) (X.right.formPath v)}

/-- The image of the variation `u` under the linearised equation with gauge fixing is `v`. -/
def SolvesLinearized (T : X.Triple) (u : FrameOneForm X.atlas)
    (v : FrameZeroForm X.atlas × FrameTwoForm X.atlas) : Prop :=
  (∀ i, ∀ z ∈ X.atlas.domain i, covAdjoint X.metric T.1.form u i z = v.1 i z) ∧
    (∀ i, ∀ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∈ Icc 0 1 → ∀ μ ν,
      selfDualPart X.metric (covCurl T.1.form u) i z μ ν = v.2 i z μ ν) ∧
    X.left.SolvesLinearized π₀ X.leftPerturbation (fun t => -t - X.leftCollar) T.1 T.2.1 u v.2 ∧
    X.right.SolvesLinearized π₁ X.rightPerturbation (fun t => t - 1 - X.rightCollar) T.1 T.2.2 u v.2

/-- The instanton is regular: the linearised operator is onto. At non-degenerate ends this holds
exactly if its extension to the Sobolev completions, from class `L²_(k + 1)` to class `L²_k` for
each `k`, is onto: without a weight by `InstantonWeb.CylinderCobordism.isRegular_iff_onto_sobolev`,
and with each small exponential weight by
`InstantonWeb.CylinderCobordism.isRegular_iff_onto_weighted`.

See more: kronheimer-mrowka-tait-colorings-instanton p.22 ; kronheimer-mrowka-unknot-detector p.39
Convention: onto on smooth exponentially decaying sections in place of Sobolev completions, the same at non-degenerate ends; it is defined for every triple. -/
def IsRegular (T : X.Triple) : Prop :=
  ∀ v ∈ X.obstructions T, ∃ u ∈ X.variations T, X.SolvesLinearized T u v

/-- The connection tends exponentially to critical points at the two ends, on the bundles and
markings of these. -/
def HasLimits (T : X.Triple) : Prop :=
  T.2.1.form ∈ criticalForms g₀ π₀ T.2.1.spin ∧ T.2.2.form ∈ criticalForms g₁ π₁ T.2.2.spin ∧
    X.left.IsAsymptotic T.1 T.2.1 (Iic (-1)) ∧ X.right.IsAsymptotic T.1 T.2.2 (Ici 2)

/-- The connection tends to critical points at the two ends, and the linearised operator has index
`d` there: the dimension of its kernel less that of its cokernel, both finite. At non-degenerate
ends it is the Fredholm index of the extension to the Sobolev completions, from class `L²_(k + 1)`
to class `L²_k` for each `k`: without a weight by
`InstantonWeb.CylinderCobordism.hasIndex_iff_sobolev`, and with each small exponential weight by
`InstantonWeb.CylinderCobordism.hasIndex_iff_weighted`. In the source it is the dimension of the
moduli space at a regular instanton. The index is unique, by
`GaugeAnalysis.WebCobordismIndex.hasIndex_unique`, and at a regular connection it is the dimension of
the kernel, by `InstantonWeb.CylinderCobordism.HasIndex.eq_finrank`.

See more: kronheimer-mrowka-tait-colorings-instanton p.22 ; kronheimer-mrowka-unknot-detector p.39
Convention: the Fredholm index on smooth exponentially decaying sections, as for trajectories. -/
def HasIndex (T : X.Triple) (d : ℤ) : Prop :=
  X.HasLimits T ∧ ∃ (k m : ℕ) (u : Fin k → FrameOneForm X.atlas)
    (z : Fin m → FrameZeroForm X.atlas × FrameTwoForm X.atlas),
    (k : ℤ) - m = d ∧ LinearIndependent ℝ u ∧
      (∀ j, u j ∈ X.variations T ∧ X.SolvesLinearized T (u j) 0) ∧
      (∀ r ∈ X.variations T, X.SolvesLinearized T r 0 → r ∈ Submodule.span ℝ (range u)) ∧
      (∀ j, z j ∈ X.obstructions T) ∧
      ∀ y ∈ X.obstructions T, ∃! c : Fin m → ℝ, ∃ r ∈ X.variations T,
        X.SolvesLinearized T r (y - ∑ j, c j • z j)

/-- The cobordism is good up to the index `k`: every instanton of index at most `k` is regular. This
is what a `k`-good perturbation is for the cylinder. The cobordism of a foam in standard position
becomes good up to index one by a choice of the perturbations on its ends:
`FurtherProofs.FoamMaps.exists_isGoodUpTo`. Over a closed bifold without perturbation, and with
non-degenerate critical connections, the product cylinder is good exactly if the bifold is:
`GaugeAnalysis.WebTemporalGauge.isGoodUpTo_iff_cobordism`.

See more: kronheimer-mrowka-tait-colorings-instanton p.18 ; kronheimer-mrowka-tait-colorings-instanton p.22
Convention: the `d`-good perturbations of a cylinder, carried over to a cobordism; as there, only moduli spaces up to a given dimension need be regular, and the dimension of a component is its index; non-degeneracy of the critical points is asked of the data at the ends. -/
def IsGoodUpTo (k : ℤ) : Prop :=
  ∀ T : X.Triple, X.IsInstanton T → RegularUpTo k (X.HasIndex T) (X.IsRegular T)

end CylinderCobordism

/-! ### The map between two complexes -/

namespace CylinderCobordism

variable {a : FloerData I S U w} {b : FloerData I S' U' w'} {U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)

/-- The instantons of index zero from the class `x` to the class `y`. -/
def ZeroInstanton (x : a.CriticalClass) (y : b.CriticalClass) : Type _ :=
  {T : X.Triple // ∃ h : X.IsInstanton T, X.HasIndex T 0 ∧
    Quot.mk _ ⟨T.2.1, h.1⟩ = x ∧ Quot.mk _ ⟨T.2.2, h.2.1⟩ = y}

/-- The zero-dimensional moduli space from `x` to `y`: instantons of index zero up to isomorphism
of marked connections. -/
def ModuliSpace (x : a.CriticalClass) (y : b.CriticalClass) : Type _ :=
  Quot fun T T' : X.ZeroInstanton x y => ∃ τ, T.1.1.IsIso T'.1.1 τ

/-- The map of chains of the cobordism: its entry from `x` to `y` is the number modulo two of the
points of the zero-dimensional moduli space. For good data on a cobordism of foams it is a chain map
(`InstantonWeb.CylinderCobordism.chainMap_comp_differential`), and two such data on one cobordism,
whose atlases have the same lifts, give homotopic maps
(`InstantonWeb.CylinderCobordism.exists_homotopy_chainMap`).

See more: kronheimer-mrowka-tait-colorings-instanton p.22
Convention: as in the differential an infinite count is zero, and so is the image of a generator with infinitely many non-zero entries; good data on a compact bifold cobordism meet neither default. -/
def chainMap : a.Chain →ₗ[ZMod 2] b.Chain :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ᶠ y, Finsupp.single y ((Nat.card (X.ModuliSpace x y) : ℕ) : ZMod 2)

open Classical in
/-- The map on homology of the cobordism: the class of a cycle goes to the class of its image under
the map of chains, by `InstantonWeb.CylinderCobordism.inducedMap_mk_of_comm` whenever this map
commutes with the differentials. For good data on a cobordism of foams it does
(`InstantonWeb.CylinderCobordism.chainMap_comp_differential`), the map on homology does not depend
on the data and is the same for isotopic foams (`FurtherProofs.FoamMaps.inducedMap_eq`), and these
maps form a functor (`FurtherProofs.FoamMaps.exists_functor`).

See more: kronheimer-mrowka-tait-colorings-instanton p.22
Convention: it is `0` unless the map of chains takes cycles to cycles and boundaries to boundaries; good data on a compact bifold cobordism do not meet this default. -/
def inducedMap : a.homology →ₗ[ZMod 2] b.homology :=
  if h : a.cycles ≤ b.cycles.comap X.chainMap ∧
      LinearMap.range a.differential ≤ (LinearMap.range b.differential).comap X.chainMap then
    Submodule.mapQ a.boundaries b.boundaries (X.chainMap.restrict h.1) fun _ hz => h.2 hz
  else 0

/-- The linear map `f` is the map on homology of the cobordism, formed with good data: the moduli
spaces of dimension at most one are regular. For good data there is exactly one such map
(`InstantonWeb.CylinderCobordism.existsUnique_inducesMap`), and on a cobordism of foams the map of
chains commutes with the differentials
(`InstantonWeb.CylinderCobordism.chainMap_comp_differential`), so the map is the one that takes the
class of each cycle to the class of its image
(`InstantonWeb.CylinderCobordism.inducesMap_iff_of_comm`). For a foam between webs all metrics and
auxiliary perturbations on the cobordism give the same map:
`InstantonWeb.Foam.exists_functorial_maps`.

See more: kronheimer-mrowka-tait-colorings-instanton p.22 -/
def InducesMap (f : a.homology →ₗ[ZMod 2] b.homology) : Prop :=
  X.IsGoodUpTo 1 ∧ X.inducedMap = f

end CylinderCobordism

/-! ### The cobordism of a foam -/

/-- The function `ρ` is a path of ball radii for the foam from `r₀` to `r₁`: it is smooth and
positive, it is `r₀` before the foam and `r₁` after it, and the balls of these radii at infinity
avoid the foam. -/
def IsBallPath (F : Foam K₀ K₁) (r₀ r₁ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < ρ t) ∧ (∀ t ≤ 0, ρ t = r₀) ∧ (∀ t, 1 ≤ t → ρ t = r₁) ∧
    ∀ t x, (t, x) ∈ F.carrier → toSphere x ∉ fromInfinity '' closedBall 0 (ρ t)

/-- The tetrahedral points of the foam: the points between its ends near which it is, in smooth
coordinates, the cone on four points of a sphere and six arcs, at most half a great circle each,
that join them pairwise and do not cross. They are the points with a neighbourhood in the foam that
is homeomorphic to a neighbourhood of the apex in the cone on the 1-skeleton of a tetrahedron:
`InstantonWeb.Foam.singularVertices_eq`.

See more: kronheimer-mrowka-tait-colorings-instanton p.3 ; kronheimer-mrowka-tait-colorings-instanton p.2 -/
def Foam.tetrahedralPoints (F : Foam K₀ K₁) : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {q ∈ F.carrier | q.1 ∈ Ioo 0 1 ∧ ∃ (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space),
    IsTetrahedralData v mid ∧ HasLocalModel F.carrier q (tetrahedralModel v mid)}

/-- The tetrahedral points at which the foam is in **standard position**: near such a point the foam
is, in smooth coordinates, the cone on the edges of a regular tetrahedron.  The functor on foams
needs no such condition: `InstantonWeb.Foam.exists_functorial_maps` proves for every foam, whatever
the shape of its tetrahedral points, that auxiliary data exist and that its map counts instantons.

Convention: the coordinates are smooth and the apex of the cone lies inside the tetrahedron; then all tetrahedra give one model, and a cone with its apex outside gives another, which is left out.

Standard position means that for some Riemannian metric the three branches at each seam near the
point meet at equal angles:
`InstantonWeb.Foam.mem_regularTetrahedralPoints_iff_hasEqualAngles`.  All tetrahedral points of a
foam are such points exactly if the foam has three local models, a plane, three half-planes along a
line and this cone (`InstantonWeb.Foam.subset_regularTetrahedralPoints_iff`), and then they are its
singular vertices as a cell complex
(`InstantonWeb.Foam.regularTetrahedralPoints_eq_singularVertices`).

A tetrahedral point of another shape, say with its four seams on one side of a plane, is left out,
and no smooth isotopy of the foam makes it regular.  Kronheimer and Mrowka admit such points and
first put the foam into standard position there; this step is not part of the definition.  An
isotopy through homeomorphisms, at rest away from the tetrahedral points, does it for any foam
(`InstantonWeb.StandardPosition.exists_isotopy_regular`), and none is needed exactly if one metric
has equal angles along the seams near all of them
(`InstantonWeb.Foam.tetrahedralPoints_subset_iff_hasEqualAngles`).

See more: mww-invariants-4-manifolds p.9
See more: kronheimer-mrowka-tait-colorings-instanton p.5 -/
def Foam.regularTetrahedralPoints (F : Foam K₀ K₁) : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {q ∈ F.carrier | q.1 ∈ Ioo 0 1 ∧ HasLocalModel F.carrier q tetrahedralCone}

/-- At the tetrahedral point `q` of the foam the Riemannian bifold is the standard one, the quotient
of flat four-space by the even sign changes of its axes.  The isometry is smooth if the point is
regular. -/
def BifoldMetric.IsTetrahedralAt {S : Set CylinderSpace}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace S} (g : BifoldMetric A) (F : Foam K₀ K₁)
    (q : SpaceTime) : Prop :=
  ∃ ψ : SpaceTime → CylinderSpace, ψ 0 = (q.1, toSphere q.2) ∧
    GaugeAnalysis.TetrahedralCone.metric.IsIsometryAt g ψ 0 ∧
      (q ∈ F.regularTetrahedralPoints →
        IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ 0)

/-- Good auxiliary data on the cobordism of a foam between the data `a` and `b`: a family of balls
at infinity that avoid the foam and join the two given balls, and auxiliary choices on the completed
cobordism, singular along the foam and the Hopf link and marked on the balls, with regular moduli
spaces of dimension at most one. Such data induce exactly one map of the homology groups, by
`InstantonWeb.CobordismData.existsUnique_inducesMap`. They exist for every foam, and all of them
induce the same map: `InstantonWeb.Foam.exists_functorial_maps`. Good product data of a web give
such data on its cylinder, with the same maps (`StatementNotions.ConicalBifold.exists_cobordismData`).

Convention: only moduli spaces up to index one need be regular; normal coordinates are squares, `w ↦ w²` across a facet; about a tetrahedral point the metric is that of flat `ℝ⁴/V₈`; chart domains are convex, like small balls; the arc is the line at infinity, framed constantly; the Hopf link may vary in size. 

The bifold is made from the smooth pair by normal coordinates along the foam and the link, which
square the distance from them, a radial isotopy away from coordinates that keep it. About each
tetrahedral point it is the quotient of flat four-space by a group of order eight, in smooth
coordinates if the foam is the cone on a regular tetrahedron there; a cone of another shape, which
the source first moves into this position, is kept. The charts have convex domains, so each bundle
is trivial on each. The Hopf link may vary in size along the line at infinity, to join any two
balls.

See more: kronheimer-mrowka-tait-colorings-instanton p.27 ; kronheimer-mrowka-tait-colorings-instanton p.22 ; kronheimer-mrowka-tait-colorings-instanton p.5 -/
structure CobordismData (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁) where
  /-- The radii of the balls at all times. -/
  ball : {ρ : ℝ → ℝ // IsBallPath F a.radius b.radius ρ}
  /-- The choices on the completed cobordism, good up to index one, with convex charts and in normal
  coordinates. -/
  goodCobordism :
    {X : CylinderCobordism a.data.metric a.data.perturbation b.data.metric b.data.perturbation
        (foamSharpSet F ball.1) (markedTube ball.1) (hopfBand ball.1) //
      X.IsGoodUpTo 1 ∧ (∀ i, Convex ℝ (X.atlas.domain i)) ∧
        (∀ p ∈ foamSharpSet F ball.1, X.atlas.IsConicalAt p) ∧
          ∀ q ∈ F.tetrahedralPoints, X.metric.IsTetrahedralAt F q}

/-- The choices on the completed cobordism. -/
abbrev CobordismData.cobordism {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁}
    (D : CobordismData F a b) :
    CylinderCobordism a.data.metric a.data.perturbation b.data.metric b.data.perturbation
      (foamSharpSet F D.ball.1) (markedTube D.ball.1) (hopfBand D.ball.1) :=
  D.goodCobordism.1

/-- The linear map `f` is `J♯` of the foam, formed with the auxiliary data: the map on homology of
the completed cobordism. The data determine it:
`InstantonWeb.CobordismData.existsUnique_inducesMap`. All auxiliary data of a foam give the same
map, and these maps are functorial: `InstantonWeb.Foam.exists_functorial_maps`.

See more: kronheimer-mrowka-tait-colorings-instanton p.27 -/
def CobordismData.InducesMap {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁}
    (D : CobordismData F a b) (f : a.homology →ₗ[ZMod 2] b.homology) : Prop :=
  D.cobordism.InducesMap f

end InstantonWeb

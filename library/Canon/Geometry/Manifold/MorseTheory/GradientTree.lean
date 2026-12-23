import Canon.Geometry.Manifold.Analytic.DefiningFunction
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Path

open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section

/-- Orientations `ω⁻` of `A`, `ω⁺` of `B ⊆ V` are compatible with `o` (`ω⁻ ∧ ω⁺ = o`): a positive
basis of `A` followed by one of `B` is a positive basis of `V` (`A = T_xW_x⁻`, `B = T_xW_x⁺` in
`V = T_xX`; the balls `W_x^±` are oriented by their orientation at `x`).
See more: nadler-zaslow-constructible-fukaya, §4.6.1, unnumbered.
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
def Orientation.AreCompatible {V : Type*} [AddCommGroup V] [Module ℝ V] {A B : Submodule ℝ V}
    {i j : ℕ} (oA : Orientation ℝ A (Fin i)) (oB : Orientation ℝ B (Fin j))
    (o : Orientation ℝ V (Fin (i + j))) : Prop :=
  ∃ (a : Module.Basis (Fin i) ℝ A) (b : Module.Basis (Fin j) ℝ B)
    (c : Module.Basis (Fin (i + j)) ℝ V), a.orientation = oA ∧ b.orientation = oB ∧
    c.orientation = o ∧ ⇑c = Fin.append (fun k => (a k : V)) (fun k => (b k : V))

/-- A based metric ribbon tree `(T, i, v₀, λ)` with `d + 1` end vertices: a finite tree without
vertices of valence two, embedded in the closed unit disk `D ⊆ ℂ` (injective vertex positions,
each edge an arc, arcs meeting only at common vertices) with `i(T) ∩ ∂D` the end vertices; a root
end vertex `v₀`; positive lengths on the interior edges (those containing no end vertex).
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-def-metric-ribbon-tree. -/
structure MetricRibbonTree (d : ℕ) where
  /-- The vertices. -/
  V : Type
  [finite : Finite V]
  /-- The tree `T`. -/
  graph : SimpleGraph V
  isTree : graph.IsTree
  valence_ne_two : ∀ v, (graph.neighborSet v).ncard ≠ 2
  card_ends : {v | (graph.neighborSet v).ncard = 1}.ncard = d + 1
  /-- The embedding `i` on vertices. -/
  pos : V → ℂ
  pos_injective : Function.Injective pos
  /-- The embedding on edges: the arc of each edge. -/
  arc : graph.edgeSet → Set ℂ
  isArc : ∀ u v (h : graph.Adj u v),
    ∃ γ : Path (pos u) (pos v), Function.Injective γ ∧ range γ = arc ⟨s(u, v), h⟩
  arc_subset : ∀ e, arc e ⊆ Metric.closedBall 0 1
  arc_inter : ∀ e e', e ≠ e' → arc e ∩ arc e' ⊆ pos '' {v | v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)}
  mem_of_pos_mem_arc : ∀ e v, pos v ∈ arc e → v ∈ (e : Sym2 V)
  arc_inter_sphere : ∀ e, arc e ∩ Metric.sphere 0 1 =
    pos '' {v | v ∈ (e : Sym2 V) ∧ (graph.neighborSet v).ncard = 1}
  /-- The root vertex `v₀`. -/
  root : V
  root_end : (graph.neighborSet root).ncard = 1
  /-- The lengths `λ` of the interior edges. -/
  len : {e : graph.edgeSet // ∀ v ∈ (e : Sym2 V), (graph.neighborSet v).ncard ≠ 1} → ℝ
  len_pos : ∀ e, 0 < len e

attribute [instance] MetricRibbonTree.finite

namespace MetricRibbonTree

variable {d : ℕ} (T : MetricRibbonTree d)

/-- Equivalence of based metric ribbon trees: an isotopy `Hₜ` of the closed disk from the
identity whose end `H₁`, with a tree isomorphism `φ`, carries vertices, arcs, root and lengths.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-def-metric-ribbon-tree. -/
def IsEquivalent (T' : MetricRibbonTree d) : Prop :=
  ∃ (φ : T.graph ≃g T'.graph) (H : C(unitInterval × ℂ, ℂ)), (∀ z, H (0, z) = z) ∧
    (∀ t, BijOn (fun z => H (t, z)) (Metric.closedBall 0 1) (Metric.closedBall 0 1)) ∧
    φ T.root = T'.root ∧ (∀ v, H (1, T.pos v) = T'.pos (φ v)) ∧
    (∀ (e : T.graph.edgeSet) (e' : T'.graph.edgeSet), (e' : Sym2 T'.V) = (e : Sym2 T.V).map φ →
      (fun z => H (1, z)) '' T.arc e = T'.arc e') ∧
    ∀ e e', (e'.1 : Sym2 T'.V) = (e.1 : Sym2 T.V).map φ → T'.len e' = T.len e

/-- An end vertex: a vertex of valence one.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-def-metric-ribbon-tree. -/
def IsEnd (v : T.V) : Prop := (T.graph.neighborSet v).ncard = 1

/-- The edge `{u, v}` is oriented `u → v`, toward the root: removing it cuts `u` off `v₀`.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
def IsTowardRoot (u v : T.V) : Prop :=
  T.graph.Adj u v ∧ ¬ (T.graph.deleteEdges {s(u, v)}).Reachable u T.root

/-- The counterclockwise angle `∈ [0, 2π)` from the root to the vertex `v`.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
def ccwAngle (v : T.V) : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (T.pos v / T.pos T.root))

/-- The position `k ∈ {0, …, d}` of an end vertex in counterclockwise order from `v₀` (`k = 0`).
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
def endIndex (v : T.V) : ℕ := {w | T.IsEnd w ∧ T.ccwAngle w < T.ccwAngle v}.ncard

/-- The end vertices above the edge `{u, v}`: those it separates from the root.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
def endsAbove (u v : T.V) : Set T.V :=
  {w | T.IsEnd w ∧ ¬ (T.graph.deleteEdges {s(u, v)}).Reachable w T.root}

/-- The label `ℓ(e) ∈ ℤ/(d+1)` of the left side of `e = {u, v}`: the component of `D ∖ T` labelled
`k` lies between the end vertices `k`, `k + 1`; the ends above `e` are `a, …, b` and `ℓ(e) = a - 1`.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
def leftLabel (u v : T.V) : ZMod (d + 1) :=
  ({w | T.IsEnd w ∧ ∀ w' ∈ T.endsAbove u v, T.endIndex w < T.endIndex w'}.ncard : ZMod (d + 1)) - 1

/-- The label `r(e) = b` of the right side of `e = {u, v}` (ends above `e` numbered `a, …, b`).
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
def rightLabel (u v : T.V) : ZMod (d + 1) :=
  ({w | T.IsEnd w ∧ ∃ w' ∈ T.endsAbove u v, T.endIndex w ≤ T.endIndex w'}.ncard : ZMod (d + 1)) - 1

open Classical in
/-- The right end of the parameter interval of the edge `u → v`: `λ(e)` if interior, else `0`.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-def-gradient-tree. -/
def edgeEnd (u v : T.V) (h : T.graph.Adj u v) : ℝ :=
  if hI : ∀ w ∈ s(u, v), (T.graph.neighborSet w).ncard ≠ 1 then T.len ⟨⟨s(u, v), h⟩, hI⟩ else 0

/-- The parameter interval of the edge `u → v`: `[0, λ(e)]` if interior, `(-∞, 0]` from an end
vertex, `[0, ∞)` into the root, `ℝ` if both (`d = 1`).
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-def-gradient-tree. -/
def edgeInterval (u v : T.V) (h : T.graph.Adj u v) : Set ℝ :=
  {t | (T.IsEnd u ∨ 0 ≤ t) ∧ (v = T.root ∨ t ≤ T.edgeEnd u v h)}

end MetricRibbonTree

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x)
  {d : ℕ} (h f : ZMod (d + 1) → M → ℝ)

/-- `γ` is a flow line of the gradient `∇F` on `s`: `g(γ'(t), w) = dF_{γ(t)}(w)` for `t ∈ s`, with
`F` differentiable at each `γ(t)` (so `dF` is never `mfderiv`'s junk value).
See more: nadler-zaslow-constructible-fukaya, §4.6.1, unnumbered.
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
def IsGradientTrajectoryOn (F : M → ℝ) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t ∧ MDifferentiableAt I 𝓘(ℝ, ℝ) F (γ t) ∧
    ∀ w, g.inner (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ)) w = mfderiv I 𝓘(ℝ, ℝ) F (γ t) w

/-- The stable manifold `W_x⁻ = {w ∈ W | lim_{t→+∞} ψₜ(w) = x}` (flow line in `W` on `[0, ∞)`).
See more: nadler-zaslow-constructible-fukaya, §4.6.1, unnumbered.
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
def stableManifold (W : Set M) (f : M → ℝ) (x : M) : Set M :=
  {w ∈ W | ∃ γ : ℝ → M, γ 0 = w ∧ MapsTo γ (Ici 0) W ∧ IsGradientTrajectoryOn I g f γ (Ici 0) ∧
    Tendsto γ atTop (𝓝 x)}

/-- The unstable manifold `W_x⁺ = {w ∈ W | lim_{t→-∞} ψₜ(w) = x}` (flow line in `W` on `(-∞, 0]`).
See more: nadler-zaslow-constructible-fukaya, §4.6.1, unnumbered.
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
def unstableManifold (W : Set M) (f : M → ℝ) (x : M) : Set M :=
  {w ∈ W | ∃ γ : ℝ → M, γ 0 = w ∧ MapsTo γ (Iic 0) W ∧ IsGradientTrajectoryOn I g f γ (Iic 0) ∧
    Tendsto γ atBot (𝓝 x)}

/-- `τ` (on vertices; `γ e` on edges) is a gradient tree on `T` for `(Uᵢ = {hᵢ > 0}, fᵢ)`: (1) an
end vertex with edge `e` goes to `Cr(U_ℓ ∩ U_r, f_r - f_ℓ)` (`f_r - f_ℓ` differentiable there);
(2–3) each edge `u → v` is a flow line of `-∇(f_ℓ - f_r)` in `U_ℓ ∩ U_r` from `τ u` (at `-∞` if
`u` is an end) to `τ v` (`+∞` if `v = v₀`).
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-def-gradient-tree. -/
def IsGradientTree (T : MetricRibbonTree d) (τ : T.V → M) (γ : T.graph.edgeSet → ℝ → M) : Prop :=
  (∀ u v, T.graph.Adj u v → T.IsEnd u →
    MDifferentiableAt I 𝓘(ℝ, ℝ) (f (T.rightLabel u v) - f (T.leftLabel u v)) (τ u) ∧
    mfderiv I 𝓘(ℝ, ℝ) (f (T.rightLabel u v) - f (T.leftLabel u v)) (τ u) = 0 ∧
      0 < h (T.leftLabel u v) (τ u) ∧ 0 < h (T.rightLabel u v) (τ u)) ∧
  ∀ u v (huv : T.graph.Adj u v), T.IsTowardRoot u v →
    IsGradientTrajectoryOn I g (f (T.rightLabel u v) - f (T.leftLabel u v)) (γ ⟨s(u, v), huv⟩)
      (T.edgeInterval u v huv) ∧
    MapsTo (γ ⟨s(u, v), huv⟩) (T.edgeInterval u v huv)
      {x | 0 < h (T.leftLabel u v) x ∧ 0 < h (T.rightLabel u v) x} ∧
    (T.IsEnd u → Tendsto (γ ⟨s(u, v), huv⟩) atBot (𝓝 (τ u))) ∧
    (¬ T.IsEnd u → γ ⟨s(u, v), huv⟩ 0 = τ u) ∧
    (v = T.root → Tendsto (γ ⟨s(u, v), huv⟩) atTop (𝓝 (τ v))) ∧
    (v ≠ T.root → γ ⟨s(u, v), huv⟩ (T.edgeEnd u v huv) = τ v)

/-- A gradient tree `((T, i, v₀, λ), τ)`: a based metric ribbon tree and `τ : T → X` as above.
See more: nadler-zaslow-constructible-fukaya, §4.6.2, unnumbered.
Catalogue: rt-def-gradient-tree. -/
structure GradientTree where
  /-- The based metric ribbon tree. -/
  tree : MetricRibbonTree d
  /-- `τ` on vertices. -/
  vertexMap : tree.V → M
  /-- `τ` on edges, in their parameters. -/
  edgeMap : tree.graph.edgeSet → ℝ → M
  isGradientTree : IsGradientTree I g h f tree vertexMap edgeMap

end Manifold

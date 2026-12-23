/-
The cylinder over a coloured G-surface.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism

/-!
# Cylinders over coloured `G`-surfaces

The cylinder over a coloured `G`-surface contains an arc over every marked point.  The tracks of
this arc have the colours of their projections to the surface.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Cylinder`: a coloured cobordism is a cylinder.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Projection

variable {X : Type v'} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {P : GGraph X x}
  (F : (M.M × I) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ P.space.W)

/-- The class `β` of loops is the projection of the detour `β'` in a cylinder `F`. -/
def ProjectsDetour {p : M.Point} {q q' : P.Point} (β' : P.Detour q q') (β : M.Loop p) : Prop :=
  ∃ (δ' : Path q.1 q'.1) (δ : Path p.1 p.1), .mk δ' = β' ∧ .mk δ = β ∧
    ∀ t, (F.symm (δ' t)).1 = δ t

/-- The track `γ` of a marked point is the projection of the track `τ` of an arc in a cylinder `F`:
it runs along the projection until `τ` is close above the arc, and `τ` and the lift of `γ` to the
same level stay above the arc from then on. -/
def ProjectsTrack {p : M.Point} {q : P.Point} {r : Fin P.graph.arcs} {a : M.marks}
    (τ : P.Track q (.inl r)) (γ : M.Track p a) : Prop :=
  ∃ (δ' : Path q.1 (P.graph.copy (.inl r))) (δ : M.Arrival p a), ∃ t₀ < 1,
    .mk δ' = τ ∧ δ.track = γ ∧ (∀ t ≤ t₀, (F.symm (δ' t)).1 = δ.1 t) ∧
    ∀ t ≥ t₀, (δ' t : P.space.W) ∈ P.graph.above (.inl r) ∧
      (t < 1 → F (δ.1 t, (F.symm (δ' t₀)).2) ∈ P.graph.above (.inl r))

end Projection

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The coloured `G`-cobordism `W` is the **cylinder** over the coloured `G`-surface `M`, with the
standard identification of its boundary.

* The manifold is `M × [0, 1]`, and both copies of `M` are identified with its ends by `m ↦ (m, 0)`
  and `m ↦ (m, 1)`.
* There are no coupons.  The arcs are `a × [0, 1]` for the marked points `a`, with a framing that
  lifts the direction of `a`.  They run towards `a × {0}` if the sign of `a` is `+` and towards
  `a × {1}` otherwise.
* The homotopy class is that of the projection to `M`, followed by a map in the class of `M`.
* The colours of tracks, with the isomorphisms for detours, are those of their projections, and the
  identifications of the boundary keep them.

See more: turaev-virelizier-3-dimensional-homotopy p.20
See more: turaev-virelizier-3-dimensional-homotopy p.24
Convention: arcs run down their boxes, from `t = 1` to `t = 0`; a given cobordism is recognised as the cylinder; the identifications of its ends preserve the orientations, so the product structure does. -/
structure ColouredCobordism.Cylinder {M : ColouredSurface S φ} (W : ColouredCobordism M M) where
  /-- The product structure. -/
  toDiffeomorph : (M.M × I) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ W.space.W
  source_eq : ∀ m, W.source.toFun m = toDiffeomorph (m, 0)
  target_eq : ∀ m, W.target.toFun m = toDiffeomorph (m, 1)
  coupons_eq : W.graph.coupons = 0
  /-- The arc `a × [0, 1]`. -/
  arc : M.marks ≃ Fin W.graph.arcs
  arc_eq : ∀ a (t : I), W.graph.rise (.inl (arc a)) (1 / 2, t) 0 =
    toDiffeomorph (a, if M.sign a then t else σ t)
  framing_eq : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
    (fun z => (toDiffeomorph.symm (W.graph.rise (.inl (arc a)) (1 / 2, t) z)).1) 0 1 =
      c • (M.direction a).someVector
  mapClass_eq : ∃ (g : M.mapClass.Rep) (h : W.mapClass.Rep), ∀ (m : ↥M.marksᶜ) t
    (w : ↥W.graph.supportᶜ), (w : W.space.W) = toDiffeomorph (m.1, t) → h.1.1 w = g.1.1 m
  colour_eq {p : M.Point} {q : W.Point} {a : M.marks} (τ : W.Track q (.inl (arc a)))
    (γ : M.Track p a) : ProjectsTrack toDiffeomorph τ γ → W.colouring.colour τ = M.colour γ
  iso_eq {p : M.Point} {q q' : W.Point} {a : M.marks} (β' : W.Detour q q') (β : M.Loop p)
    (hβ : ProjectsDetour toDiffeomorph β' β) (τ : W.Track q' (.inl (arc a))) (γ : M.Track p a)
    (h : ProjectsTrack toDiffeomorph τ γ) (τ' : W.Track q (.inl (arc a))) (γ' : M.Track p a)
    (h' : ProjectsTrack toDiffeomorph τ' γ') (hτ : β'.trans τ = τ') (hγ : γ.comp β = γ') (b : G)
    (hb' : GGraph.elem φ β' = b) (hb : MarkedSurface.elem φ β = b) :
    W.colouring.iso β' τ τ' hτ b hb' ≍ M.iso β γ γ' hγ b hb
  source_colourIso {p : M.Point} {q : W.Point} {a : M.marks} (γ : M.Track p a)
    (τ : W.Track q (.inl (W.source.tip a).1)) (h : MarkedSurface.MapsTrack W.source.toFun γ τ) :
    ∃ e, W.source.colourIso γ τ h = eqToIso e
  target_colourIso {p : M.Point} {q : W.Point} {a : M.marks} (γ : M.Track p a)
    (τ : W.Track q (.inl (W.target.tip a).1)) (h : MarkedSurface.MapsTrack W.target.toFun γ τ) :
    ∃ e, W.target.colourIso γ τ h = eqToIso e

end FurtherTheory.GraphHQFT

import Canon.Geometry.Manifold.AlmostComplex
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Mathlib.CategoryTheory.Monoidal.Category

open Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

variable (X) in
/-- `n` coordinatised holes on a Riemann surface `X`: points `Q i` and analytic coordinates
`w i = 1 / z i` (so `Q i` is `z i = ∞`) with `w i (Q i) = 0`, the closed discs `|w i| ≤ 1` inside
the charts and pairwise disjoint.
See more: Dijkgraaf, thesis, §3.3, pp. 35–36, prose.
Catalogue: qt-con-local-coordinatization-of-the-boundary-of-a-riemann-surface.
Convention: charts take values in `ℂ`, so the stored coordinate is `w i = 1 / z i` for the source's `z i`: `Q i` is `w i = 0` (the source's `z i = ∞`) and the source's region `|z i| ≥ 1` is the closed disc `|w i| ≤ 1`. -/
structure BoundaryCoordinates (n : ℕ) where
  /-- The points `Q i`. -/
  point : Fin n → X
  /-- The coordinates `w i = 1 / z i` at `Q i`. -/
  coord : Fin n → OpenPartialHomeomorph X ℂ
  coord_mem : ∀ i, coord i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  point_mem : ∀ i, point i ∈ (coord i).source
  coord_point : ∀ i, coord i (point i) = 0
  closedBall_subset : ∀ i, Metric.closedBall 0 1 ⊆ (coord i).target
  pairwise_disjoint : Pairwise fun i j => Disjoint ((coord i).symm '' Metric.closedBall 0 1)
    ((coord j).symm '' Metric.closedBall 0 1)

namespace BoundaryCoordinates

variable {n m : ℕ}

/-- The surface `Σ_p`: `X` minus the discs `|z i| > 1` (that is, `|w i| < 1`).
See more: Dijkgraaf, thesis, §3.3, pp. 35–36, prose.
Catalogue: qt-con-local-coordinatization-of-the-boundary-of-a-riemann-surface.
Convention: in the stored coordinate `w i = 1 / z i` the source's open disc `|z i| > 1` around `Q i` is the open disc `|w i| < 1`. -/
def surface (c : BoundaryCoordinates X n) : Set X :=
  {x | ∀ i, x ∉ (c.coord i).symm '' Metric.ball 0 1}

/-- The parametrisation of the `i`-th boundary circle: `ζ ↦` the point with `z i = ζ`.
See more: Dijkgraaf, thesis, §3.3, pp. 35–36, prose.
Catalogue: qt-con-local-coordinatization-of-the-boundary-of-a-riemann-surface.
Convention: in the stored coordinate `w i = 1 / z i` the point with `z i = ζ` is the point with `w i = ζ⁻¹`, so this is the source's map `ζ ↦ z i⁻¹(ζ)`, in the same direction around the circle. -/
def boundaryParam (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle) : X :=
  (c.coord i).symm (ζ : ℂ)⁻¹

end BoundaryCoordinates

/-- A Riemann surface of genus `g` (a world-sheet with `g` handles), on a carrier in `Type`.
See more: Dijkgraaf, thesis, p. 4, prose.
Catalogue: qt-def-moduli-space-of-riemann-surfaces. -/
structure GenusRiemannSurface (g : ℕ) where
  /-- The underlying space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [riemannSurface : RiemannSurface carrier]
  hasGenus : Surface.HasGenus carrier g

attribute [instance] GenusRiemannSurface.topologicalSpace GenusRiemannSurface.chartedSpace
  GenusRiemannSurface.riemannSurface

/-- The moduli space of genus `g` Riemann surfaces: genus `g` Riemann surfaces up to biholomorphism.
See more: Dijkgraaf, thesis, p. 4, prose.
Catalogue: qt-def-moduli-space-of-riemann-surfaces. -/
def RiemannSurface.ModuliSpace (g : ℕ) : Type 1 :=
  Quot fun X Y : GenusRiemannSurface g => Nonempty (RiemannSurface.Biholomorph X.carrier Y.carrier)

/-- The class map: a genus `g` Riemann surface as a point of the moduli space.
See more: Dijkgraaf, thesis, p. 4, prose.
Catalogue: qt-def-moduli-space-of-riemann-surfaces. -/
def RiemannSurface.ModuliSpace.mk {g : ℕ} (X : GenusRiemannSurface g) :
    RiemannSurface.ModuliSpace g :=
  Quot.mk _ X

/-- `A` is equivalent to the pull-back `f^* B` of `B` by a homeomorphism `f` (`f` is a
biholomorphism `(X, A) → (X, B)`).
See more: Dijkgraaf, thesis, §3.3, eq. (3.42).
Catalogue: qt-def-moduli-space-of-riemann-surfaces-2. -/
def HolomorphicAtlas.IsPullback (A B : HolomorphicAtlas X) : Prop :=
  ∃ f : X ≃ₜ X, IsHolomorphicAtlas (A.charts ∪ (f.toOpenPartialHomeomorph.trans ·) '' B.charts)

/-- `M_g = T_g / Γ_g`: complex structures on the closed genus-`g` surface (polygon model) modulo
`Diff_0`, then modulo the mapping class group; in one step, modulo all homeomorphisms.
See more: Dijkgraaf, thesis, §3.3, eq. (3.42).
Catalogue: qt-def-moduli-space-of-riemann-surfaces-2. -/
def ComplexStructure.Moduli (g : ℕ) : Type :=
  Quot (HolomorphicAtlas.IsPullback (X := Canon.Skein.ClosedSurface g))

/-- The class map: a holomorphic atlas on the closed genus-`g` surface as a point of `M_g`.
See more: Dijkgraaf, thesis, §3.3, eq. (3.42).
Catalogue: qt-def-moduli-space-of-riemann-surfaces-2. -/
def ComplexStructure.Moduli.mk {g : ℕ} (A : HolomorphicAtlas (Canon.Skein.ClosedSurface g)) :
    ComplexStructure.Moduli g :=
  Quot.mk _ A

/-- A stable nodal curve of genus `g` with `n` marked points, a representative of a point of the
Deligne–Mumford space `M̄_{g,n}`: a connected compact surface with nodes, every component of which
is hyperbolic.
It is given by its normalisation, a compact Riemann surface with `nodes` pairs of distinct points
glued and `n` distinct marked points off the node branches, connected after gluing, with
`∑ g_v + #nodes + 1 = g + #v` and `2 g_v − 2 + n_v > 0` on each component, `n_v` counting its
marks and node branches.

See more: Dijkgraaf, thesis, §3.3, p. 35, prose.
Catalogue: qt-def-compactification-divisor-boundary-of-moduli-space.
See more: teleman-five-lectures-tft p.5
Convention: one curve representing a point of `StableNodalCurve.Moduli g n`, whose boundary `compactificationDivisor g n` is the classes with a node; that space forgets the listed order of nodes and branches. Marks are ordered; `g` is arithmetic genus, smooth curves have no node; no curve if `2g − 2 + n ≤ 0`. -/
structure StableNodalCurve (g n : ℕ) where
  /-- The normalisation. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [riemannSurface : RiemannSurface carrier]
  [compactSpace : CompactSpace carrier]
  /-- The number of nodes. -/
  nodes : ℕ
  /-- The two branches of each node. -/
  node : Fin nodes → carrier × carrier
  /-- The marked points. -/
  mark : Fin n → carrier
  injective_branch : Function.Injective fun p : Fin nodes × Bool =>
    if p.2 then (node p.1).2 else (node p.1).1
  injective_mark : Function.Injective mark
  mark_ne_branch : ∀ i (p : Fin nodes × Bool), mark i ≠ if p.2 then (node p.1).2 else (node p.1).1
  connected : ConnectedSpace (Quot fun x y => ∃ k, node k = (x, y))
  genus_eq : (∑ᶠ K : ConnectedComponents carrier,
    Surface.genus {x // ConnectedComponents.mk x = K}) + nodes + 1 =
      g + Nat.card (ConnectedComponents carrier)
  stable : ∀ x, Surface.genus (connectedComponent x) ≤ 1 → 3 - 2 * Surface.genus
    (connectedComponent x) ≤ Nat.card {i // mark i ∈ connectedComponent x} +
      Nat.card {p : Fin nodes × Bool // (if p.2 then (node p.1).2 else (node p.1).1) ∈
        connectedComponent x}

attribute [instance] StableNodalCurve.topologicalSpace StableNodalCurve.chartedSpace
  StableNodalCurve.riemannSurface

/-- `M̄_{g,n}`: stable curves up to biholomorphisms of normalisations carrying nodes to nodes and
each marked point to the marked point of the same index.
See more: Dijkgraaf, thesis, §3.3, p. 35, prose.
Catalogue: qt-def-compactification-divisor-boundary-of-moduli-space. -/
def StableNodalCurve.Moduli (g n : ℕ) : Type 1 :=
  Quot fun C D : StableNodalCurve g n => ∃ (e : RiemannSurface.Biholomorph C.carrier D.carrier)
    (σ : Fin C.nodes ≃ Fin D.nodes), (∀ k,
      D.node (σ k) = (e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∨
      D.node (σ k) = (e.toEquiv (C.node k).2, e.toEquiv (C.node k).1)) ∧
    ∀ i, D.mark i = e.toEquiv (C.mark i)

/-- The class map: a stable curve as a point of `M̄_{g,n}`.
See more: Dijkgraaf, thesis, §3.3, p. 35, prose.
Catalogue: qt-def-compactification-divisor-boundary-of-moduli-space. -/
def StableNodalCurve.Moduli.mk {g n : ℕ} (C : StableNodalCurve g n) :
    StableNodalCurve.Moduli g n :=
  Quot.mk _ C

/-- The compactification divisor `∂M_{g,n} ⊆ M̄_{g,n}`: the classes of curves with at least one
node (`∂M_g` at `n = 0`).
See more: Dijkgraaf, thesis, §3.3, p. 35, prose.
Catalogue: qt-def-compactification-divisor-boundary-of-moduli-space. -/
def StableNodalCurve.compactificationDivisor (g n : ℕ) : Set (StableNodalCurve.Moduli g n) :=
  {x | ∃ C : StableNodalCurve g n, Quot.mk _ C = x ∧ 0 < C.nodes}

/-- The standard annulus `{z : 1 < |z| < 1 + R}`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 30, unnumbered.
Catalogue: qt-def-modulus-of-an-annulus. -/
def standardAnnulus (R : ℝ) : Opens ℂ :=
  ⟨norm ⁻¹' Ioo 1 (1 + R), isOpen_Ioo.preimage continuous_norm⟩

variable (X) [RiemannSurface X] in
/-- `X` is an annulus of modulus `R`: `R > 0` and `X ≅ {z : 1 < |z| < 1 + R}`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 30, unnumbered.
Catalogue: qt-def-modulus-of-an-annulus. -/
def RiemannSurface.IsAnnulusOfModulus (R : ℝ) : Prop :=
  0 < R ∧ Nonempty (RiemannSurface.Biholomorph X (standardAnnulus R))

variable (X) [RiemannSurface X] in
/-- The modulus of an annulus `X` (`0` if `X` is not an annulus).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 30, unnumbered.
Catalogue: qt-def-modulus-of-an-annulus. -/
def RiemannSurface.annulusModulus : ℝ :=
  sInf {R | RiemannSurface.IsAnnulusOfModulus X R}

/-- An object of `M_Λ`: a number of closed boundaries and a number of open ones, open boundary `o`
beginning on the D-brane `src o` and ending on `tgt o`.

See more: costello-tcft-calabi-yau p.18 -/
structure OpenClosedBoundary (Λ : Type*) where
  /-- `C`. -/
  numClosed : ℕ
  /-- `O`. -/
  numOpen : ℕ
  /-- `s`. -/
  src : Fin numOpen → Λ
  /-- `t`. -/
  tgt : Fin numOpen → Λ

/-- The special boundary points (incoming, outgoing open marked points, node branches), as
(hole, point `z = ζ` of its circle).
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.1.1.
Catalogue: qt-def-moduli-space-n-of-bordered-riemann-surfaces-with-nodes-along. -/
def BorderedNodalSurface.specialPoints {h a b k : ℕ} (pIn : Fin a → Fin h × Circle)
    (pOut : Fin b → Fin h × Circle) (node : Fin k → (Fin h × Circle) × (Fin h × Circle)) :
    Fin a ⊕ Fin b ⊕ Fin k × Bool → Fin h × Circle :=
  Sum.elim pIn (Sum.elim pOut fun p => if p.2 then (node p.1).2 else (node p.1).1)

open BorderedNodalSurface (specialPoints) in
/-- A point of `N(α, β)`, where `α` has no closed part (`α.numClosed = 0` is a field, so the type
is empty for any other `α`): bordered surface `Σ̃ = carrier` minus `holes` discs with boundary
nodes, the `C(β)` closed outgoing circles node-free with one marked point each, open marked points
and node branches distinct elsewhere, free boundaries labelled in `Λ` compatibly with `s`, `t` and
across nodes, a free boundary in every connected component, and no disc component with a node and
`≤ 2` special points. In the boundary orientation, the label is `s` before and `t` after an
incoming open marked point, and `t` before and `s` after an outgoing one: incoming open intervals
are embedded compatibly with the orientation of `∂Σ`, outgoing ones against it (Costello §2, p. 17).
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.1.1; §2, p. 17.
Catalogue: qt-def-moduli-space-n-of-bordered-riemann-surfaces-with-nodes-along. -/
structure BorderedNodalSurface {Λ : Type*} (α β : OpenClosedBoundary Λ) where
  /-- `α` has no closed part. -/
  numClosed_in_eq_zero : α.numClosed = 0
  /-- The closed Riemann surface capping `Σ̃`. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [riemannSurface : RiemannSurface carrier]
  [compactSpace : CompactSpace carrier]
  /-- The number of boundary circles. -/
  holes : ℕ
  /-- The holes. -/
  coords : BoundaryCoordinates carrier holes
  /-- The number of nodes. -/
  nodes : ℕ
  /-- The two branches of each boundary node. -/
  node : Fin nodes → (Fin holes × Circle) × (Fin holes × Circle)
  /-- The outgoing closed boundary circles. -/
  closedOut : Fin β.numClosed ↪ Fin holes
  /-- Their marked points. -/
  closedMark : Fin β.numClosed → Circle
  /-- The incoming open marked points. -/
  openIn : Fin α.numOpen → Fin holes × Circle
  /-- The outgoing open marked points. -/
  openOut : Fin β.numOpen → Fin holes × Circle
  /-- The D-brane labels. -/
  label : Fin holes × Circle → Λ
  injective_special : Function.Injective (specialPoints openIn openOut node)
  special_not_closed : ∀ s, (specialPoints openIn openOut node s).1 ∉ range closedOut
  label_locallyConstant : ∀ i ζ, i ∉ range closedOut →
    (i, ζ) ∉ range (specialPoints openIn openOut node) → ∀ᶠ η in 𝓝 ζ, label (i, η) = label (i, ζ)
  label_openIn : ∀ o, ∀ᶠ t in 𝓝[>] (0 : ℝ), label ((openIn o).1, (openIn o).2 * Circle.exp (-t)) =
    α.src o ∧ label ((openIn o).1, (openIn o).2 * Circle.exp t) = α.tgt o
  label_openOut : ∀ o, ∀ᶠ t in 𝓝[>] (0 : ℝ), label ((openOut o).1,
    (openOut o).2 * Circle.exp (-t)) = β.tgt o ∧ label ((openOut o).1,
      (openOut o).2 * Circle.exp t) = β.src o
  label_node : ∀ k, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    label ((node k).1.1, (node k).1.2 * Circle.exp (-t)) =
      label ((node k).2.1, (node k).2.2 * Circle.exp t) ∧
    label ((node k).2.1, (node k).2.2 * Circle.exp (-t)) =
      label ((node k).1.1, (node k).1.2 * Circle.exp t)
  free_boundary : ∀ x, ∃ i ζ, i ∉ range closedOut ∧ (i, ζ) ∉ range (specialPoints openIn openOut
    node) ∧ Relation.EqvGen (fun a b => b ∈ connectedComponent a ∨ ∃ k,
      a = coords.boundaryParam (node k).1.1 (node k).1.2 ∧
        b = coords.boundaryParam (node k).2.1 (node k).2.2) x (coords.boundaryParam i ζ)
  stable : ∀ i, Surface.HasGenus (connectedComponent (coords.point i)) 0 →
    (∀ j, coords.point j ∈ connectedComponent (coords.point i) → j = i) →
    (∃ s, s ∈ range (Sum.inr ∘ Sum.inr) ∧ (specialPoints openIn openOut node s).1 = i) →
    3 ≤ Nat.card {s // (specialPoints openIn openOut node s).1 = i}

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

attribute [instance] topologicalSpace chartedSpace riemannSurface

/-- Hole `i` bounds an exceptional annulus: a genus-0 component with two holes, none closed
outgoing, and no special point.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.1.1.
Catalogue: qt-def-moduli-space-n-of-bordered-riemann-surfaces-with-nodes-along. -/
def IsExceptionalAnnulus (S : BorderedNodalSurface α β) (i : Fin S.holes) : Prop :=
  Surface.HasGenus (connectedComponent (S.coords.point i)) 0 ∧
    Nat.card {j // S.coords.point j ∈ connectedComponent (S.coords.point i)} = 2 ∧
    ∀ j, S.coords.point j ∈ connectedComponent (S.coords.point i) → j ∉ range S.closedOut ∧
      ∀ s, (specialPoints S.openIn S.openOut S.node s).1 ≠ j

/-- Isomorphism in `N(α, β)`: a homeomorphism of the surfaces `Σ̃`, holomorphic inside off the
exceptional annuli (each declared one point), matching boundary circles, nodes, marks, and the
labels on the free boundary (the only boundary points where a label is constrained).
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.1.1.
Catalogue: qt-def-moduli-space-n-of-bordered-riemann-surfaces-with-nodes-along. -/
def Iso (S T : BorderedNodalSurface α β) : Prop :=
  ∃ (Φ : S.carrier → T.carrier) (Ψ : T.carrier → S.carrier) (σ : Fin S.holes ≃ Fin T.holes)
    (ψ : Fin S.holes → Circle ≃ₜ Circle) (τ : Fin S.nodes ≃ Fin T.nodes),
    let f : Fin S.holes × Circle → Fin T.holes × Circle := fun p => (σ p.1, ψ p.1 p.2)
    BijOn Φ S.coords.surface T.coords.surface ∧ InvOn Ψ Φ S.coords.surface T.coords.surface ∧
    ContinuousOn Φ S.coords.surface ∧ ContinuousOn Ψ T.coords.surface ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior S.coords.surface \
      ⋃ i ∈ {i | S.IsExceptionalAnnulus i}, connectedComponent (S.coords.point i)) ∧
    (∀ i ζ, Φ (S.coords.boundaryParam i ζ) = T.coords.boundaryParam (σ i) (ψ i ζ)) ∧
    (∀ k, T.node (τ k) = (f (S.node k).1, f (S.node k).2) ∨
      T.node (τ k) = (f (S.node k).2, f (S.node k).1)) ∧
    (∀ c, T.closedOut c = σ (S.closedOut c) ∧ T.closedMark c = ψ (S.closedOut c) (S.closedMark c)) ∧
    (∀ o, T.openIn o = f (S.openIn o)) ∧ (∀ o, T.openOut o = f (S.openOut o)) ∧
    ∀ p, p.1 ∉ range S.closedOut → p ∉ range (specialPoints S.openIn S.openOut S.node) →
      T.label (f p) = S.label p

/-- `Σ` is cellular: every component is a disc, an annulus of modulus 1 with an outgoing closed
boundary, or an exceptional annulus.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.1.2.
Catalogue: qt-def-the-cellular-model-g-inside-the-moduli-space-n. -/
def IsCellular (S : BorderedNodalSurface α β) : Prop :=
  ∀ i, Surface.HasGenus (connectedComponent (S.coords.point i)) 0 ∧
    (Nat.card {j // S.coords.point j ∈ connectedComponent (S.coords.point i)} = 1 ∨
      (∃ j ∈ range S.closedOut, S.coords.point j ∈ connectedComponent (S.coords.point i)) ∧
        RiemannSurface.IsAnnulusOfModulus (⟨interior (connectedComponent (S.coords.point i) ∩
          S.coords.surface), isOpen_interior⟩ : Opens S.carrier) 1 ∨
      S.IsExceptionalAnnulus i)

end BorderedNodalSurface

/-- `N(α, β)`: points of `BorderedNodalSurface α β` up to isomorphism (a set; no topology).
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.1.1.
Catalogue: qt-def-moduli-space-n-of-bordered-riemann-surfaces-with-nodes-along. -/
def BorderedNodalSurface.Moduli {Λ : Type*} (α β : OpenClosedBoundary Λ) : Type _ :=
  Quot (BorderedNodalSurface.Iso (α := α) (β := β))

/-- The point of `N(α, β)` given by a bordered nodal surface: its isomorphism class. The points
of `N(α, β)` are exactly these classes.

See more: costello-tcft-calabi-yau p.29
See more: costello-tcft-calabi-yau p.30
Convention: `N(α, β)` is the set of its points, the isomorphism classes; its topology is not part of this notion. An exceptional annulus gives one point whatever its modulus. In the boundary orientation an incoming open boundary begins on `s` and an outgoing one on `t`, the two senses being opposite. -/
def BorderedNodalSurface.Moduli.mk {Λ : Type*} {α β : OpenClosedBoundary Λ}
    (S : BorderedNodalSurface α β) : BorderedNodalSurface.Moduli α β :=
  Quot.mk _ S

/-- `G(α, β) ⊆ N(α, β)`: the classes of cellular surfaces.
See more: Costello, TCFTs and Calabi–Yau categories, Definition 6.1.2.
Catalogue: qt-def-the-cellular-model-g-inside-the-moduli-space-n. -/
def BorderedNodalSurface.cellularModel {Λ : Type*} (α β : OpenClosedBoundary Λ) :
    Set (BorderedNodalSurface.Moduli α β) :=
  {x | ∃ S : BorderedNodalSurface α β, Quot.mk _ S = x ∧ S.IsCellular}

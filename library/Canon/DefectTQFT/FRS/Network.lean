/-
Drawings of the ribbon graph of a world sheet in its connecting manifold.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.DefectTQFT.FRS.Fragments
import Canon.RibbonGraph.Graph
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Data.List.Sort

/-!
# Networks of a world sheet

The ribbon graph that Fuchs, Runkel and Schweigert place in the connecting manifold of an oriented
world sheet `X` lies in the middle slice `t = 0`, apart from two vertical ribbons at every bulk
insertion.  Its shadow on `X` is a cell decomposition with trivalent vertices, whose faces are open
discs, and whose boundary edges are pushed inwards, into a collar, to carry the ribbons of the
boundary modules.
A network is a ribbon graph in the connecting manifold of a double of `X`, or a draft of it in
`X × ℝ`, with labelled coupons; the conditions which make a draft the graph of the construction are
`DefectTQFT.FRS.Network.IsFRS`.

## Main definitions

* `DefectTQFT.FRS.CouponKind X`: the kinds of coupons.
* `DefectTQFT.FRS.Network X (some D)`: ribbon graphs in the connecting manifold of the double `D`,
  and `DefectTQFT.FRS.Network X`: drafts, coloured ribbons and coupons drawn in `X × ℝ`.
* `DefectTQFT.FRS.Network.IsFRS N D`: the network is made by the prescription, in the connecting
  manifold of the double `D`.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The functions `d` and `π` are the depth and the projection of a collar of the boundary of
the surface `X`: `d` is a regular equation of the boundary, and where `d ≤ 1` the projection is
smooth, fixes the boundary, has with `d` no common critical direction and gives with it a
bijection, hence a diffeomorphism, onto the product of the boundary and `[0, 1]`. -/
def IsCollar {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (d : X → ℝ) (π : X → X) : Prop :=
  IsBoundaryDefining d ∧
    (∀ x, d x ≤ 1 → ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π x) ∧
    (∀ x ∈ (𝓡∂ 2).boundary X, π x = x) ∧
    (∀ x, d x ≤ 1 → ∀ v : TangentSpace (𝓡∂ 2) x,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x v = 0 → mfderiv (𝓡∂ 2) (𝓡∂ 2) π x v = 0 → v = 0) ∧
    BijOn (fun x => (π x, d x)) {x | d x ≤ 1} ((𝓡∂ 2).boundary X ×ˢ Icc 0 1)

section Drawing

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The velocity of the curve `f` in `X × ℝ`, in the preferred chart at its point. -/
def curveVelocity (f : ℝ → X × ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (Icc 0 1) s (1 : ℝ)

/-- The derivative of the square `g` of `X`, in the preferred chart at its point. -/
def squareDeriv (g : ℝ × ℝ → X) (q v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g RibbonGraphB.unitSquare q v

/-- The curve `f` with framing `ν` is attached by its end `e` to the base `top` of the square `g`
in the slice `t = 0` at the place `x`: it ends there, tangent to the square, leaving it across
that base, with the framing on the front side, vertically upwards. -/
def IsAttachedAt (f : ℝ → X × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (g : ℝ × ℝ → X)
    (e top : Bool) (x : ℝ) : Prop :=
  f (RibbonGraphB.level e) = (g (x, RibbonGraphB.level top), 0) ∧
    (∃ a : ℝ, ∃ β > 0, -RibbonGraphB.outward e • curveVelocity f (RibbonGraphB.level e) =
      (a • squareDeriv g (x, RibbonGraphB.level top) (1, 0) +
        (β * RibbonGraphB.outward top) • squareDeriv g (x, RibbonGraphB.level top) (0, 1), 0)) ∧
    ν (RibbonGraphB.level e) = (0, 1)

/-- The derivative at `q` along `v` of the square of `X × ℝ` over `g` at the height `t`, in the
preferred chart at its point. -/
def spaceSquareDeriv (g : ℝ × ℝ → X) (t : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (squareDeriv g q v, fderivWithin ℝ t RibbonGraphB.unitSquare q v)

/-- The tangent vectors `u`, `v`, `w` of `X × ℝ` at the point `p` form, in this order, a positive
basis. -/
def IsPositiveTriple [IsManifold (𝓡∂ 2) 1 X] (o : Manifold.Orientation (𝓡∂ 2) X) (p : X × ℝ)
    (u v w : EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) ℝ
      (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p),
    (∀ i, b i = ![u, v, w] (Fin.cast (by simp) i)) ∧ b.orientation = (o.prod realLine).toFun p

/-- The curve `f` with framing `ν` is attached by its end `e` to the base `top` of the square of
`X × ℝ` over `g` at the height `t`, at the place `x`: it ends there, tangent to the square, leaving
it across that base, with the framing on the front side. -/
def IsAttachedOver [IsManifold (𝓡∂ 2) 1 X] (o : Manifold.Orientation (𝓡∂ 2) X) (f : ℝ → X × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (g : ℝ × ℝ → X) (t : ℝ × ℝ → ℝ) (e top : Bool)
    (x : ℝ) : Prop :=
  let q : ℝ × ℝ := (x, RibbonGraphB.level top)
  f (RibbonGraphB.level e) = (g q, t q) ∧
    (∃ a : ℝ, ∃ β > 0, -RibbonGraphB.outward e • curveVelocity f (RibbonGraphB.level e) =
      a • spaceSquareDeriv g t q (1, 0) +
        (β * RibbonGraphB.outward top) • spaceSquareDeriv g t q (0, 1)) ∧
    IsPositiveTriple o (g q, t q) (spaceSquareDeriv g t q (1, 0)) (spaceSquareDeriv g t q (0, 1))
      (ν (RibbonGraphB.level e))

/-- The framed curve `f` in `X × ℝ` stands over the chart `Φ`, for `above` on the side `t > 0`
and otherwise on the side `t < 0`: inside `t² < h` it runs from the height `±√h` over the point
`p` to the slot `(1, 1)`, respectively `(3, 1)`, of the chart, its projection going straight, with
a framing `ν` which does not wind. -/
def IsColumn (h : X → ℝ) (p : X) (Φ : ℝ × ℝ → X) (above : Bool) (f : ℝ → X × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  let σ : ℝ := if above then 1 else -1
  let slot : ℝ := if above then 1 else 3
  ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (f s).1 = Φ (slot * g s, g s)) ∧
    (f 0).2 = σ * Real.sqrt (h p) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, 0 < σ * (f s).2 ∧ (f s).2 ^ 2 < h (f s).1) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ,
      (ν s).1 =
        (σ * b) • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (slot * g s, g s) (1, 0) :
          EuclideanSpace ℝ (Fin 2)) +
        a • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (slot * g s, g s) (0, 1) :
          EuclideanSpace ℝ (Fin 2)) ∧
      0 ≤ b ∧ (b = 0 → a = 0 ∧ 0 < (ν s).2) ∧ (g s ≠ 0 → a = 0)

/-- The framing `ν` of the curve `f` makes a half twist to the right of the direction of the
curve: it starts vertically downwards, until the end it is vertical or leans to the side where
it forms with the velocity a positive pair of the surface, and somewhere it does lean, so that it
differs from the framing which stays vertical. -/
def IsHalfTwist [IsManifold (𝓡∂ 2) 1 X] (o : Manifold.Orientation (𝓡∂ 2) X) (f : ℝ → X × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  ((ν 0).1 = 0 ∧ (ν 0).2 < 0) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, (ν s).1 = 0 ∨
      IsPositivePair o (f s).1 (ν s).1 (curveVelocity f s).1) ∧
    ∃ s ∈ Ioo (0 : ℝ) 1, (ν s).1 ≠ 0

end Drawing

/-- The square `g` crosses the level `1` of the depth `d` along its vertical line at `x`, the
smaller depths on its right. -/
def CrossesAt {X : Type} (d : X → ℝ) (g : ℝ × ℝ → X) (x : ℝ) : Prop :=
  ∀ q ∈ RibbonGraphB.unitSquare, (d (g q) = 1 ↔ q.1 = x) ∧ (d (g q) < 1 ↔ x < q.1)

/-- The line of the collar over the point `p` of the boundary. -/
def collarLine {X : Type} (d : X → ℝ) (π : X → X) (p : X) : Set X :=
  {x | d x ≤ 1 ∧ π x = p}

/-- The part of the set `S` in the collar of depth `d`. -/
def collarPart {X : Type} (d : X → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ d x ≤ 1}

/-- Beyond the depth `1` every component of the complement of `S` is an open disc. -/
def HasDiscFaces {X : Type} [TopologicalSpace X] (d : X → ℝ) (S : Set X) : Prop :=
  ∀ x ∉ S, 1 < d x → Nonempty (connectedComponentIn Sᶜ x ≃ₜ ℝ × ℝ)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]

/-- The kinds of coupons of the ribbon graph of an oriented world sheet: inner vertices, middles of
inner edges, the pair and the field of a bulk insertion, vertices on a boundary segment, named by
one of its points (which one does not matter:
`DefectTQFT.FRS.CouponKind.morphism_boundaryVertex_eq`), and boundary fields.  Edges have one kind:
the source's second fragment for an edge, with the reversion of a Jandl algebra, occurs on
unoriented world sheets only.

See more: ffrs-tft-construction-rcft p.54 ; ffrs-tft-construction-rcft p.55
Convention: oriented world sheets only, so without the second fragment of step (iv), labelled `Ã`; else the fragments of steps (iii)–(ix); that of a bulk insertion is two coupons, `φ` and the pair beside it. -/
inductive CouponKind (X : WorldSheet k A) : Type
  | vertex
  | edge
  | pair (b : X.Bulk)
  | bulkField (b : X.Bulk)
  | boundaryVertex (x : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt))
  | boundaryField (b : X.Bdry)

namespace CouponKind

variable {X : WorldSheet k A}

/-- The colours at the bottom base of a coupon, from left to right: two `A` at an edge, `M` at a
boundary vertex, `U, A, V` at a bulk field, `M, U` at a boundary field, none otherwise. -/
def bottom : CouponKind X → List C
  | .vertex => []
  | .edge => [A, A]
  | .pair _ => []
  | .bulkField p => [X.bulkLeft p, A, X.bulkRight p]
  | .boundaryVertex x => [(X.segmentLabel x).X]
  | .boundaryField b => [(X.bdrySource b).X, X.bdryColour b]

/-- The colours at the top base of a coupon, from left to right: three `A` at a vertex, none at
an edge, two `A` for a pair, one at a bulk field, `A, M` at a boundary vertex, `N` at a boundary
field. -/
def top : CouponKind X → List C
  | .vertex => [A, A, A]
  | .edge => []
  | .pair _ => [A, A]
  | .bulkField _ => [A]
  | .boundaryVertex x => [A, (X.segmentLabel x).X]
  | .boundaryField b => [(X.bdryTarget b).X]

/-- The morphism of a coupon; that of a bulk field reads its bottom base as `U ⊗ (A ⊗ V)`. -/
def morphism : CouponKind X → Arrow C
  | .vertex => Arrow.mk (vertexMorphism A)
  | .edge => Arrow.mk (edgeMorphism A)
  | .pair _ => Arrow.mk (pairMorphism A)
  | .bulkField p => Arrow.mk ((α_ (X.bulkLeft p) A (X.bulkRight p)).inv ≫ X.bulkField p)
  | .boundaryVertex x => Arrow.mk (boundaryVertexMorphism A (X.segmentLabel x).X)
  | .boundaryField b => Arrow.mk (X.bdryField b)

end CouponKind

/-- What is recorded of a coupon besides its projection to `X`: in the connecting manifold of a
double its height, and in a draft, where the height is `0`, the kind for which it is meant. -/
abbrev CouponRecord {X : WorldSheet k A} : Option (Double X) → Type
  | none => CouponKind X
  | some _ => ℝ × ℝ → ℝ

/-- The height of a coupon. -/
abbrev CouponRecord.height {X : WorldSheet k A} :
    {D : Option (Double X)} → CouponRecord D → ℝ × ℝ → ℝ
  | none, _, _ => 0
  | some _, t, q => t q

/-- The statement `P` about a draft, or `Q D` in the connecting manifold of the double `D`. -/
abbrev DraftOr {X : WorldSheet k A} : Option (Double X) → Prop → (Double X → Prop) → Prop
  | none, P, _ => P
  | some D, _, Q => Q D

/-- A network for the world sheet `X`.

Convention: with `D`: `M = M_X ⊆ X × ℝ`. Without `D` (no `M`: a default outside the source's domain, for fragments): free ends anywhere, ribbons may meet `∂X × ℝ`, coupons flat, white side up, each naming a fragment. Ribbons: framed cores, no annuli (in `IsFRS` upwards, so no duals). 

If a double `D` of `X` is given, it is a coloured ribbon graph in the connecting manifold `M_X`: the
region `t² ≤ h` of the oriented 3-manifold `X × ℝ`, for the equation `h` of the boundary that
belongs to `D`.

* A ribbon is given by its core, a regular smooth curve directed along its parameter, and by a
  continuous framing, which points to its white side and is nowhere tangent to the core.  Its ends
  lie on bases of coupons or on the boundary of `M_X`, its other points inside.
* A coupon is an embedded smooth square inside `M_X`, given by its projection to `X` and its height.
* Distinct parameters give distinct points.  A ribbon meets a coupon only at its attached ends,
  where both show the same side; the legs of a coupon sit on its bases in their order.

Without `D` a network is a draft, a drawing in `X × ℝ` of the graph of the construction or of parts
of it: free ends may lie anywhere, and the coupons lie in the slice `t = 0`, white side upwards,
each with a label, the name of the fragment for which it is meant.  `Network.IsFRS` compares the
labels with the coupons; under its conditions the draft is the whole graph of the construction in
`M_X` (`DefectTQFT.FRS.Network.isFRS_iff_exists_placement`).  Every world sheet has such a network,
over each of its doubles: `DefectTQFT.FRS.exists_isFRS_network`.

See more: frs-tft-construction-rcft p.21 ; ffrs-tft-construction-rcft p.54 -/
structure Network (X : WorldSheet k A) (D : Option (Double X) := none) where
  draw ::
  /-- The ribbon graph. -/
  graph : RibbonGraphB
  /-- Its colours. -/
  colouring : graph.Colouring C
  /-- The heights of the coupons, or their labels in a draft. -/
  kind : Fin graph.coupons → CouponRecord D
  /-- The cores of the ribbons. -/
  strand : Fin graph.ribbons → ℝ → X.carrier × ℝ
  /-- The framing vectors, in the preferred charts. -/
  framing : Fin graph.ribbons → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ
  /-- The squares of the coupons, projected to `X`. -/
  plaque : Fin graph.coupons → ℝ × ℝ → X.carrier
  /-- Ribbons are directed along their parameter. -/
  dir_eq : ∀ r, graph.dir r = true
  /-- There is no annulus. -/
  annular_eq : ∀ r, graph.annular r = false
  /-- Ribbons are smooth. -/
  strand_contMDiffOn : ∀ r,
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (strand r) (Icc 0 1)
  /-- Framings are continuous. -/
  framing_continuousOn : ∀ r, ContinuousOn (fun s => (⟨strand r s, framing r s⟩ :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1)
  /-- Framings are nowhere tangent to the ribbons, which are regular.  In a connecting manifold the
  ribbons lie in it, their free ends alone on its boundary. -/
  framing_independent : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    DraftOr D (LinearIndependent ℝ ![curveVelocity (strand r) s, framing r s]) fun D' =>
      LinearIndependent ℝ ![curveVelocity (strand r) s, framing r s] ∧
        (strand r s).2 ^ 2 ≤ D'.height (strand r s).1 ∧
        ((strand r s).2 ^ 2 = D'.height (strand r s).1 ↔
          ∃ e, s = RibbonGraphB.level e ∧ graph.IsFree (r, e))
  /-- Squares are smooth. -/
  plaque_contMDiffOn : ∀ c,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (plaque c) RibbonGraphB.unitSquare
  /-- Squares lie inside the world sheet. -/
  plaque_interior : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare,
    plaque c q ∈ (𝓡∂ 2).interior X.carrier
  /-- Squares preserve the orientation in a draft.  In a connecting manifold they are smooth,
  regular and inside. -/
  plaque_positive : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, DraftOr D (IsPositivePair X.orientation
    (plaque c q) (squareDeriv (plaque c) q (1, 0)) (squareDeriv (plaque c) q (0, 1))) fun D' =>
      ContDiffWithinAt ℝ ∞ (kind c).height RibbonGraphB.unitSquare q ∧
        LinearIndependent ℝ ![spaceSquareDeriv (plaque c) (kind c).height q (1, 0),
          spaceSquareDeriv (plaque c) (kind c).height q (0, 1)] ∧
        (kind c).height q ^ 2 < D'.height (plaque c q)
  /-- Distinct points of squares are distinct. -/
  plaque_injective : ∀ c c', ∀ q ∈ RibbonGraphB.unitSquare, ∀ q' ∈ RibbonGraphB.unitSquare,
    DraftOr D (plaque c q = plaque c' q') (fun _ => plaque c q = plaque c' q' ∧
      (kind c).height q = (kind c').height q') → c = c' ∧ q = q'
  /-- Distinct points of ribbons are distinct. -/
  strand_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    strand r s = strand r' s' → r = r' ∧ s = s'
  /-- Ribbons meet squares only where they are attached. -/
  strand_plaque : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ RibbonGraphB.unitSquare,
    strand r s = (plaque c q, (kind c).height q) → ∃ e top, (r, e) ∈ graph.legs c top ∧
      s = RibbonGraphB.level e ∧ q.2 = RibbonGraphB.level top
  /-- Legs are attached in their order. -/
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun b x => DraftOr D
      (IsAttachedAt (strand b.1) (framing b.1) (plaque c) b.2 top x) fun _ =>
        IsAttachedOver X.orientation (strand b.1) (framing b.1) (plaque c) (kind c).height b.2
          top x) (graph.legs c top) xs

namespace Network

/-- The draft with the given data. -/
abbrev mk {X : WorldSheet k A} := fun graph colouring kind strand framing plaque h₁ h₂ h₃ h₄ h₅ h₆
  h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => (draw graph colouring kind strand framing plaque h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    h₉ h₁₀ h₁₁ h₁₂ : Network X)

variable {X : WorldSheet k A} (N : Network X)

/-- The coupon `c` has the ribbons `bot` ending at its bottom base and the ribbons `top` starting
at its top base, both from left to right. -/
def LegsAre (c : Fin N.graph.coupons) (bot top : List (Fin N.graph.ribbons)) : Prop :=
  N.graph.legs c false = bot.map (fun r => (r, true)) ∧
    N.graph.legs c true = top.map (fun r => (r, false))

/-- The coupon `c` has the legs, colours and morphism of its kind, all ribbons pointing upwards
through it. -/
def HasShape (c : Fin N.graph.coupons) : Prop :=
  ∃ bot top, N.LegsAre c bot top ∧ bot.map N.colouring.ribbon = (N.kind c).bottom ∧
    top.map N.colouring.ribbon = (N.kind c).top ∧
    Arrow.mk (N.colouring.coupon c) = (N.kind c).morphism

/-- The ribbon `r` ends at the coupon of an edge. -/
def EndsAtEdge (r : Fin N.graph.ribbons) : Prop :=
  ∃ c, N.kind c = .edge ∧ (r, true) ∈ N.graph.legs c false

/-- The ribbon `r` ends in the middle of the bottom base of the field of the bulk insertion `p`. -/
def EndsAtBulk (p : X.Bulk) (r : Fin N.graph.ribbons) : Prop :=
  ∃ c, N.kind c = .bulkField p ∧ (N.graph.legs c false)[1]? = some (r, true)

/-- The ribbon `r` ends as the module ribbon which enters a boundary vertex or a boundary field,
the leftmost at its bottom base. -/
def EndsAsModule (r : Fin N.graph.ribbons) : Prop :=
  ∃ c, ((∃ x, N.kind c = .boundaryVertex x) ∨ ∃ b, N.kind c = .boundaryField b) ∧
    (N.graph.legs c false)[0]? = some (r, true)

/-- The place where the `i`-th outgoing ribbon `r` of the coupon `c` has to end: `A`-ribbons at
edges, the first of a pair at its bulk field, module ribbons at the next boundary coupon. -/
def HasTarget (c : Fin N.graph.coupons) (i : ℕ) (r : Fin N.graph.ribbons) : Prop :=
  match N.kind c, i with
  | .pair p, 0 => N.EndsAtBulk p r
  | .boundaryVertex _, 1 => N.EndsAsModule r
  | .boundaryField _, _ => N.EndsAsModule r
  | _, _ => N.EndsAtEdge r

/-- The ribbon `r` is the ribbon of `U` (`above`) or of `V` of the bulk insertion `p`. -/
def IsVertical (p : X.Bulk) (above : Bool) (r : Fin N.graph.ribbons) : Prop :=
  ∃ c, N.kind c = .bulkField p ∧
    (N.graph.legs c false)[if above then 0 else 2]? = some (r, true)

/-- The ribbon `r` lies in the slice: it is no vertical ribbon of a bulk insertion. -/
def IsPlanar (r : Fin N.graph.ribbons) : Prop :=
  ∀ p above, ¬ N.IsVertical p above r

/-- The ribbon `r` carries the object of the boundary insertion `b`. -/
def IsBoundaryLeg (b : X.Bdry) (r : Fin N.graph.ribbons) : Prop :=
  ∃ c, N.kind c = .boundaryField b ∧ (N.graph.legs c false)[1]? = some (r, true)

/-- The shadow of the network on the world sheet: its squares and its planar ribbons. -/
def shadow : Set X.carrier :=
  (⋃ c, N.plaque c '' RibbonGraphB.unitSquare) ∪
    ⋃ r, ⋃ (_ : N.IsPlanar r), (fun s => (N.strand r s).1) '' Icc 0 1

/-- A ribbon of a boundary module, or the coupon of a boundary vertex or field, passes through
the point `x`. -/
def IsOnBoundaryLine (x : X.carrier) : Prop :=
  (∃ r, N.EndsAsModule r ∧ x ∈ (fun s => (N.strand r s).1) '' Icc 0 1) ∨
    ∃ c, ((∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b) ∧
      x ∈ N.plaque c '' RibbonGraphB.unitSquare

/-- In the collar with depth `d` and projection `π` the network is the boundary shifted inwards:

* the module ribbons lie at depth `1` and, with the boundary coupons, cover it;
* each boundary coupon crosses depth `1` along a vertical line of its square, the boundary on
  the right, a vertex above the point which names it;
* over a boundary insertion there are only the ribbon and the coupon of its field;
* nothing else of the shadow is in the collar. -/
def IsShiftedBoundary (d : X.carrier → ℝ) (π : X.carrier → X.carrier) : Prop :=
  (∀ x, d x = 1 → N.IsOnBoundaryLine x) ∧
    (∀ r, N.EndsAsModule r → ∀ s ∈ Icc (0 : ℝ) 1, d (N.strand r s).1 = 1) ∧
    (∀ c, ((∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b) →
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt d (N.plaque c) x₀ ∧
        ∀ y, N.kind c = .boundaryVertex y →
          ∃ t ∈ Icc (0 : ℝ) 1, π (N.plaque c (x₀, t)) = y.1) ∧
    (∀ b, ∀ x ∈ collarLine d π (X.bdryPt b),
      (∃ r, N.IsBoundaryLeg b r ∧ x ∈ (fun s => (N.strand r s).1) '' Icc 0 1) ∨
        ∃ c, N.kind c = .boundaryField b ∧ x ∈ N.plaque c '' RibbonGraphB.unitSquare) ∧
    ∀ x ∈ collarPart d N.shadow, N.IsOnBoundaryLine x ∨
      ∃ b r, N.IsBoundaryLeg b r ∧ x ∈ (fun s => (N.strand r s).1) '' Icc 0 1

/-- The fragments are put together by the rules: the coupons have the shapes of their kinds, each
insertion has one field coupon and a bulk one also one pair, outgoing ribbons end where they
should, and the free bases are the starts of the ribbons of the fields. -/
def IsAssembled : Prop :=
  (∀ c, N.HasShape c) ∧
    (∀ b, ∃! c, N.kind c = .bulkField b) ∧
    (∀ b, ∃! c, N.kind c = .pair b) ∧
    (∀ b, ∃! c, N.kind c = .boundaryField b) ∧
    (∀ c i r, (N.graph.legs c true)[i]? = some (r, false) → N.HasTarget c i r) ∧
    ∀ r e, N.graph.IsFree (r, e) ↔
      e = false ∧ ((∃ p above, N.IsVertical p above r) ∨ ∃ b, N.IsBoundaryLeg b r)

/-- The graph is placed in the region `t² ≤ h`:

* planar ribbons lie in the slice, inside `X` after their start, with vertical framing, save
  on the ribbon of a boundary field with a negative germ, whose band starts with its framing
  downwards and makes a half twist to the right of its direction; each ribbon of a boundary
  field starts at its insertion;
* the vertical ribbons at a bulk insertion stand in a chart whose second axis starts along the
  germ, with the coupon of the field in it, and the charts of different insertions are apart. -/
def IsPlacedIn (h : X.carrier → ℝ) : Prop :=
  (∀ r, N.IsPlanar r → (∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, (N.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier) ∧
    (∀ r, N.IsPlanar r →
      (∀ b, N.IsBoundaryLeg b r → IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) →
        ∀ s ∈ Ioo (0 : ℝ) 1, N.framing r s = (0, 1)) ∧
    (∀ b r, N.IsBoundaryLeg b r → N.strand r 0 = (X.bdryPt b, 0) ∧
      (¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        IsHalfTwist X.orientation (N.strand r) (N.framing r))) ∧
    ∃ (Φ : X.Bulk → ℝ × ℝ → X.carrier) (O : X.Bulk → Set (ℝ × ℝ)),
      (∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p')) ∧
      ∀ p, IsOpen (O p) ∧ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ⊆ O p ∧ InjOn (Φ p) (O p) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (Φ p) (O p) ∧
        MapsTo (Φ p) (O p) ((𝓡∂ 2).interior X.carrier) ∧
        (∀ q ∈ O p, IsPositivePair X.orientation (Φ p q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) q (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) q (0, 1))) ∧
        Φ p (0, 0) = X.bulkPt p ∧
        (∃ a > (0 : ℝ),
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) (0, 0) (0, 1) : EuclideanSpace ℝ (Fin 2)) =
            a • (X.bulkVec p : EuclideanSpace ℝ (Fin 2))) ∧
        (∀ c, N.kind c = .bulkField p →
          ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q = Φ p (4 * q.1, 1 + q.2)) ∧
        ∀ above r, N.IsVertical p above r →
          IsColumn h (X.bulkPt p) (Φ p) above (N.strand r) (N.framing r)

/-- The shadow is a decomposition of `X` with the edges on the boundary pushed inwards: in a collar
lies the shifted boundary, and beyond it every component of the complement is an open disc. -/
def HasCellDecomposition : Prop :=
  ∃ (d : X.carrier → ℝ) (π : X.carrier → X.carrier),
    IsCollar d π ∧ N.IsShiftedBoundary d π ∧ HasDiscFaces d N.shadow

/-- The network is made from the oriented world sheet `X` by the prescription of Fuchs, Runkel and
Schweigert: it is the ribbon graph that their steps (iii)–(ix) place on some triangulation of `X`
(`DefectTQFT.FRS.Network.isFRS_iff_exists_placement`), inside the connecting region `t² ≤ h` of the
double `D`.  The prescription for unoriented world sheets is left out.

* Combinatorics: each insertion has one field coupon and a bulk one also one pair; the coupons
  have the shapes of their kinds; outgoing `A`-ribbons meet at edges, module ribbons run from one
  boundary coupon into the next; free ends are starts of ribbons of fields.
* Drawing: planar ribbons lie in the slice, inside `X`, with vertical framing, except that of a
  boundary field whose germ is negative, which makes a half twist; the vertical ribbons at a bulk
  insertion stand in a chart whose second axis starts along the germ, these charts apart.
* Faces and boundary: a collar holds the shifted copy of the boundary and the short ribbons of
  boundary fields; beyond it every component of the complement of the shadow is an open disc.

See more: ffrs-tft-construction-rcft p.54 ; ffrs-tft-construction-rcft p.55 ; frs-tft-construction-rcft p.75
Convention: oriented sheets only; decomposition = shadow, boundary pushed in, a coupon on each circle; one coupon per fragment; 2-orientations reversed, white facing `U`; as drawn: bulk coupon axis along the germ, negative boundary germ: half twist leaning right; any Frobenius `A`, theorems: special symmetric. -/
def IsFRS (D : Double X) : Prop :=
  N.IsAssembled ∧ N.IsPlacedIn D.height ∧ N.HasCellDecomposition

end Network

end DefectTQFT.FRS

end

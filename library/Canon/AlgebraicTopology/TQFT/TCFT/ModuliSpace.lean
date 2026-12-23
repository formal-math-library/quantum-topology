import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.AlgebraicTopology.TQFT.TCFT.Basic

open Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

/-- The special points of a nodal object: the marks, then both branches of every node.
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered.
Catalogue: qt-con-moduli-space-n-g-h-r-s-of-riemann-surfaces-with-boundary-and. -/
def nodalSpecialPoints {X ι : Type*} {k : ℕ} (mark : ι → X) (node : Fin k → X × X) :
    ι ⊕ Fin k × Bool → X :=
  Sum.elim mark fun p => if p.2 then (node p.1).2 else (node p.1).1

/-- The smoothing relation of width `ε`: at each node, the boundary arc `ζ₁ e^{it}`, `|t| ≤ ε`,
at the first branch is glued to the arc `ζ₂ e^{-it}` at the second (orientation-reversing).
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered.
Catalogue: qt-con-partial-compactification-n-g-h-r-s. -/
def BoundaryCoordinates.SmoothingRel {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n k : ℕ}
    (c : BoundaryCoordinates X n) (node : Fin k → (Fin n × Circle) × (Fin n × Circle)) (ε : ℝ)
    (x y : c.surface) : Prop :=
  ∃ j, ∃ t : ℝ, |t| ≤ ε ∧ (x : X) = c.boundaryParam (node j).1.1 ((node j).1.2 * Circle.exp t) ∧
    (y : X) = c.boundaryParam (node j).2.1 ((node j).2.2 * Circle.exp (-t))

/-- A Riemann surface of type `(g, h, r, s)` with possibly nodal boundary: a normalisation (compact
Riemann surface minus `holes` coordinate discs), boundary nodes, `r` boundary and `s` interior
marked points (distinct; interior ones off the closed discs), whose smoothing is, for all small `ε`,
homeomorphic to the genus-`g` surface with `h` holes (so connected).
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered.
Catalogue: qt-con-moduli-space-n-g-h-r-s-of-riemann-surfaces-with-boundary-and. -/
structure MarkedBorderedSurface (g h r s : ℕ) where
  /-- The closed Riemann surface capping the normalisation. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [riemannSurface : RiemannSurface carrier]
  [compactSpace : CompactSpace carrier]
  /-- The number of boundary circles of the normalisation. -/
  holes : ℕ
  /-- The holes. -/
  coords : BoundaryCoordinates carrier holes
  /-- The number of boundary nodes. -/
  nodes : ℕ
  /-- The two branches of each node. -/
  node : Fin nodes → (Fin holes × Circle) × (Fin holes × Circle)
  /-- The boundary marked points. -/
  boundaryMark : Fin r → Fin holes × Circle
  /-- The interior marked points. -/
  interiorMark : Fin s → carrier
  injective_special : Function.Injective (nodalSpecialPoints boundaryMark node)
  injective_interiorMark : Function.Injective interiorMark
  interiorMark_not_mem : ∀ i j, interiorMark i ∉ (coords.coord j).symm '' Metric.closedBall 0 1
  smoothing : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ B : Canon.Skein.BorderedSurface, B.genus = g ∧
    B.holes = h ∧ Nonempty (Quot (coords.SmoothingRel node ε) ≃ₜ B.Carrier)

namespace MarkedBorderedSurface

variable {g h r s : ℕ}

attribute [instance] topologicalSpace chartedSpace riemannSurface

/-- Isomorphism: a homeomorphism of the bordered surfaces, holomorphic inside, matching boundary
circles, nodes (either order) and each marked point with the one of the same index.
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered.
Catalogue: qt-con-partial-compactification-n-g-h-r-s. -/
def Iso (S T : MarkedBorderedSurface g h r s) : Prop :=
  ∃ (Φ : S.carrier → T.carrier) (Ψ : T.carrier → S.carrier) (σ : Fin S.holes ≃ Fin T.holes)
    (ψ : Fin S.holes → Circle ≃ₜ Circle) (τ : Fin S.nodes ≃ Fin T.nodes),
    let f : Fin S.holes × Circle → Fin T.holes × Circle := fun p => (σ p.1, ψ p.1 p.2)
    BijOn Φ S.coords.surface T.coords.surface ∧ InvOn Ψ Φ S.coords.surface T.coords.surface ∧
    ContinuousOn Φ S.coords.surface ∧ ContinuousOn Ψ T.coords.surface ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior S.coords.surface) ∧
    (∀ i ζ, Φ (S.coords.boundaryParam i ζ) = T.coords.boundaryParam (σ i) (ψ i ζ)) ∧
    (∀ k, T.node (τ k) = (f (S.node k).1, f (S.node k).2) ∨
      T.node (τ k) = (f (S.node k).2, f (S.node k).1)) ∧
    (∀ i, T.boundaryMark i = f (S.boundaryMark i)) ∧ ∀ i, T.interiorMark i = Φ (S.interiorMark i)

/-- A component of genus `g` with `h` holes, `r` boundary and `s` interior special points is
stable iff its double is: `4 g + 2 h + r + 2 s > 4`. Then it has finitely many automorphisms.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-moduli-space-n-g-h-r-s-of-stable-riemann-surfaces-with-nodal. -/
def IsStableType (g h r s : ℕ) : Prop := 4 < 4 * g + 2 * h + r + 2 * s

/-- Stable: every component of the normalisation is stable, node branches counted as boundary
special points. So a disc without interior marked point has at least three boundary special points,
also if it is attached at a node.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-moduli-space-n-g-h-r-s-of-stable-riemann-surfaces-with-nodal. -/
def IsStable (S : MarkedBorderedSurface g h r s) : Prop :=
  ∀ x : S.carrier, IsStableType (Surface.genus (connectedComponent x))
    (Nat.card {i // S.coords.point i ∈ connectedComponent x})
    (Nat.card {p // S.coords.point (nodalSpecialPoints S.boundaryMark S.node p).1 ∈
      connectedComponent x}) (Nat.card {j // S.interiorMark j ∈ connectedComponent x})

/-- `N̄_{g,h,r,s}`: stable surfaces with possibly nodal boundary of type `(g, h, r, s)` up to
isomorphism. This is the set of points; the structure of an orbifold with corners is not included.
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered, and §6.1, p. 31, prose.
Catalogue: qt-con-partial-compactification-n-g-h-r-s,
qt-con-moduli-space-n-g-h-r-s-of-stable-riemann-surfaces-with-nodal. -/
def Moduli (g h r s : ℕ) : Type 1 :=
  Quot fun S T : {S : MarkedBorderedSurface g h r s // S.IsStable} => S.1.Iso T.1

/-- `U` is `S` with its boundary marked points `i ≠ j` glued: `U ≅ S` matching the boundary
coordinates, with one new node joining marks `i` and `j`; the other boundary marks are kept in
their order (`ι` order-preserving onto the complement of `{i, j}`), and the holes, old nodes and
interior marks are kept. The type `(g', h')` of `U` is that of its smoothing.
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered.
Catalogue: qt-con-partial-compactification-n-g-h-r-s. -/
def IsSelfGluing {g' h' r' : ℕ} (S : MarkedBorderedSurface g h r s) (i j : Fin r)
    (U : MarkedBorderedSurface g' h' r' s) : Prop :=
  i ≠ j ∧ ∃ (e : RiemannSurface.Biholomorph S.carrier U.carrier) (σ : Fin S.holes ≃ Fin U.holes)
    (τ : Fin U.nodes ≃ Fin S.nodes ⊕ Unit) (ι : Fin r' → Fin r),
    let f : Fin S.holes × Circle → Fin U.holes × Circle := fun q => (σ q.1, q.2)
    StrictMono ι ∧ range ι = {k | k ≠ i ∧ k ≠ j} ∧
    (∀ k, e.toEquiv (S.coords.point k) = U.coords.point (σ k) ∧
      ∀ ζ, e.toEquiv (S.coords.boundaryParam k ζ) = U.coords.boundaryParam (σ k) ζ) ∧
    (∀ k, s((U.node k).1, (U.node k).2) =
      Sum.elim (fun a => Sym2.map f s((S.node a).1, (S.node a).2))
        (fun _ => s(f (S.boundaryMark i), f (S.boundaryMark j))) (τ k)) ∧
    (∀ k, U.boundaryMark k = f (S.boundaryMark (ι k))) ∧
    ∀ k, U.interiorMark k = e.toEquiv (S.interiorMark k)

/-- `N_{g,h,r,s} ⊆ N̄_{g,h,r,s}`: the classes of surfaces without nodes, as a set of points.
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered.
Catalogue: qt-con-moduli-space-n-g-h-r-s-of-riemann-surfaces-with-boundary-and. -/
def smoothLocus (g h r s : ℕ) : Set (Moduli g h r s) :=
  {x | ∃ S, Quot.mk _ S = x ∧ S.1.nodes = 0}

/-- Built from discs: every component of the normalisation is a disc (genus `0`, one hole) with at
most one interior marked point.
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered.
Catalogue: qt-con-orbi-cell-complex-d-g-h-r-s. -/
def IsBuiltFromDiscs (S : MarkedBorderedSurface g h r s) : Prop :=
  ∀ x : S.carrier, Surface.HasGenus (connectedComponent x) 0 ∧
    Nat.card {i // S.coords.point i ∈ connectedComponent x} = 1 ∧
    Nat.card {j // S.interiorMark j ∈ connectedComponent x} ≤ 1

/-- `D_{g,h,r,s} ⊆ N̄_{g,h,r,s}`: the classes of stable surfaces built from discs, as a set of
points; the orbi-cells are not included.
See more: Costello, TCFTs and Calabi–Yau categories, §1.7, unnumbered, and §6.1, p. 31, prose.
Catalogue: qt-con-orbi-cell-complex-d-g-h-r-s,
qt-con-orbi-cell-complex-d-g-h-r-s-of-surfaces-built-from-discs. -/
def discComplex (g h r s : ℕ) : Set (Moduli g h r s) :=
  {x | ∃ S, Quot.mk _ S = x ∧ S.1.IsBuiltFromDiscs}

end MarkedBorderedSurface

namespace BorderedNodalSurface

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ}

/-- The interior of the component carrying the closed outgoing boundary `c` (an annulus if `Σ`
is cellular).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 33, prose.
Catalogue: qt-con-cell-decomposition-of-a-nodal-surface-by-cutting-annuli-with. -/
def annulusComponent (S : BorderedNodalSurface α β) (c : Fin β.numClosed) : Opens S.carrier :=
  ⟨interior (connectedComponent (S.coords.point (S.closedOut c)) ∩ S.coords.surface),
    isOpen_interior⟩

/-- The boundary `∂Σ`: the union of the boundary circles.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 33, prose.
Catalogue: qt-con-cell-decomposition-of-a-nodal-surface-by-cutting-annuli-with. -/
def boundary (S : BorderedNodalSurface α β) : Set S.carrier :=
  range fun p : Fin S.holes × Circle => S.coords.boundaryParam p.1 p.2

/-- Cut data: for each closed outgoing boundary `c`, with marked point `p`, the biholomorphism of
its annulus with `{1 < |z| < 2}` whose inverse tends to `p` at `1` (unique: closed side `|z| = 1`).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 33, prose.
Catalogue: qt-con-cell-decomposition-of-a-nodal-surface-by-cutting-annuli-with. -/
structure AnnulusCuts (S : BorderedNodalSurface α β) where
  /-- The biholomorphism of the annulus of `c` with `{1 < |z| < 2}`. -/
  chart : ∀ c, RiemannSurface.Biholomorph (S.annulusComponent c) (standardAnnulus 1)
  /-- Its inverse tends to the marked point of `c` as `z → 1`. -/
  tendsto_symm : ∀ c, Tendsto (fun z => ((chart c).toEquiv.symm z : S.carrier))
    (comap Subtype.val (𝓝 (1 : ℂ))) (𝓝 (S.coords.boundaryParam (S.closedOut c) (S.closedMark c)))

namespace AnnulusCuts

variable {S : BorderedNodalSurface α β}

/-- The cut of `c`: the closure of the preimage of the ray `(1, 2) ⊂ ℝ`, an arc from `p` to `∂Σ`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 33, prose.
Catalogue: qt-con-cell-decomposition-of-a-nodal-surface-by-cutting-annuli-with. -/
def cut (κ : S.AnnulusCuts) (c : Fin β.numClosed) : Set S.carrier :=
  closure {x | ∃ y : S.annulusComponent c, (y : S.carrier) = x ∧
    ∃ t : ℝ, 0 < t ∧ (((κ.chart c).toEquiv y : standardAnnulus 1) : ℂ) = t}

/-- The 1-skeleton: `∂Σ` and the cuts.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 33, prose.
Catalogue: qt-con-cell-decomposition-of-a-nodal-surface-by-cutting-annuli-with. -/
def skeleton1 (κ : S.AnnulusCuts) : Set S.carrier := S.boundary ∪ ⋃ c, κ.cut c

/-- The 0-skeleton: node branches, open and closed marked points, and the ends of the cuts.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 33, prose.
Catalogue: qt-con-cell-decomposition-of-a-nodal-surface-by-cutting-annuli-with. -/
def skeleton0 (κ : S.AnnulusCuts) : Set S.carrier :=
  (fun p : Fin S.holes × Circle => S.coords.boundaryParam p.1 p.2) ''
      (range (specialPoints S.openIn S.openOut S.node) ∪ range fun c => (S.closedOut c,
        S.closedMark c)) ∪ ⋃ c, (κ.cut c ∩ S.boundary)

end AnnulusCuts

/-- `U` glues `S ∈ N(α, β)` to `T ∈ N(β, γ)`: `U ≅ S ⊔ T` matching holes, with the nodes of both
and, for each `o`, a node joining outgoing `o` of `S` to incoming `o` of `T`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsGluing (S : BorderedNodalSurface α β) (T : BorderedNodalSurface β γ)
    (U : BorderedNodalSurface α γ) : Prop :=
  ∃ (e : RiemannSurface.Biholomorph (S.carrier ⊕ T.carrier) U.carrier)
    (σ : Fin S.holes ⊕ Fin T.holes ≃ Fin U.holes)
    (τ : Fin U.nodes ≃ Fin S.nodes ⊕ Fin T.nodes ⊕ Fin β.numOpen),
    let fS : Fin S.holes × Circle → Fin U.holes × Circle := fun p => (σ (.inl p.1), p.2)
    let fT : Fin T.holes × Circle → Fin U.holes × Circle := fun p => (σ (.inr p.1), p.2)
    (∀ i, e.toEquiv (.inl (S.coords.point i)) = U.coords.point (σ (.inl i)) ∧ ∀ ζ,
      e.toEquiv (.inl (S.coords.boundaryParam i ζ)) = U.coords.boundaryParam (σ (.inl i)) ζ) ∧
    (∀ i, e.toEquiv (.inr (T.coords.point i)) = U.coords.point (σ (.inr i)) ∧ ∀ ζ,
      e.toEquiv (.inr (T.coords.boundaryParam i ζ)) = U.coords.boundaryParam (σ (.inr i)) ζ) ∧
    (∀ k, s((U.node k).1, (U.node k).2) =
      Sum.elim (fun a => Sym2.map fS (s((S.node a).1, (S.node a).2)))
      (Sum.elim (fun b => Sym2.map fT (s((T.node b).1, (T.node b).2)))
        fun o => s(fS (S.openOut o), fT (T.openIn o))) (τ k)) ∧
    (∀ o, U.openIn o = fS (S.openIn o)) ∧ (∀ o, U.openOut o = fT (T.openOut o)) ∧
    (∀ c, U.closedOut c = σ (.inr (T.closedOut c)) ∧ U.closedMark c = T.closedMark c) ∧
    (∀ p, U.label (fS p) = S.label p) ∧ ∀ p, U.label (fT p) = T.label p

/-- `D` is a node-free union of discs: every component of `Σ̃` has genus `0` and one hole.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsDiscUnion (D : BorderedNodalSurface α β) : Prop :=
  D.nodes = 0 ∧ ∀ i, Surface.HasGenus (connectedComponent (D.coords.point i)) 0 ∧
    ∀ j, D.coords.point j ∈ connectedComponent (D.coords.point i) → j = i

/-- `T ∈ N(β, γ)` is an exceptional disc on the incoming points `P` beside identity strands: a
node-free union of discs, one carrying exactly the incoming points in `P` (none if `P = ∅`) and,
for each `c`, one carrying exactly incoming `ι c` and outgoing `c` (`ι` order-preserving onto the
complement of `P`).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsExceptionalIn (T : BorderedNodalSurface β γ) (P : Set (Fin β.numOpen))
    (ι : Fin γ.numOpen → Fin β.numOpen) : Prop :=
  T.IsDiscUnion ∧ StrictMono ι ∧ range ι = Pᶜ ∧ Function.Surjective (fun b => (T.openIn b).1) ∧
    (∀ b b', (T.openIn b).1 = (T.openIn b').1 ↔ b = b' ∨ b ∈ P ∧ b' ∈ P) ∧
    ∀ c, (T.openOut c).1 = (T.openIn (ι c)).1

/-- `D ∈ N(α, β)` is an exceptional disc on the outgoing points `P` beside identity strands: a
node-free union of discs, one carrying exactly the outgoing points in `P` (none if `P = ∅`) and,
for each `a`, one carrying exactly incoming `a` and outgoing `ι a` (`ι` order-preserving onto the
complement of `P`).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsExceptionalOut (D : BorderedNodalSurface α β) (P : Set (Fin β.numOpen))
    (ι : Fin α.numOpen → Fin β.numOpen) : Prop :=
  D.IsDiscUnion ∧ StrictMono ι ∧ range ι = Pᶜ ∧ Function.Surjective (fun b => (D.openOut b).1) ∧
    (∀ b b', (D.openOut b).1 = (D.openOut b').1 ↔ b = b' ∨ b ∈ P ∧ b' ∈ P) ∧
    ∀ a, (D.openIn a).1 = (D.openOut (ι a)).1

/-- `T ∈ N(β, β)` is the identity surface: a node-free union of `O(β)` discs, the `o`-th carrying
exactly incoming `o` and outgoing `o`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsIdentity (T : BorderedNodalSurface β β) : Prop := T.IsExceptionalIn ∅ id

/-- `U` is `S` with its open marked points `p ≠ p'` (incoming `inl`, outgoing `inr`) joined by one
new node; the other marked points (in their order), closed circles, nodes and free labels are kept.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsSelfGluing {α' β' : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    (p p' : Fin α.numOpen ⊕ Fin β.numOpen) (U : BorderedNodalSurface α' β') : Prop :=
  p ≠ p' ∧ ∃ (e : RiemannSurface.Biholomorph S.carrier U.carrier) (σ : Fin S.holes ≃ Fin U.holes)
    (τ : Fin U.nodes ≃ Fin S.nodes ⊕ Unit) (ιIn : Fin α'.numOpen → Fin α.numOpen)
    (ιOut : Fin β'.numOpen → Fin β.numOpen) (κ : Fin β'.numClosed → Fin β.numClosed),
    let f : Fin S.holes × Circle → Fin U.holes × Circle := fun q => (σ q.1, q.2)
    StrictMono ιIn ∧ range ιIn = {o | .inl o ≠ p ∧ .inl o ≠ p'} ∧
    StrictMono ιOut ∧ range ιOut = {o | .inr o ≠ p ∧ .inr o ≠ p'} ∧
    StrictMono κ ∧ Function.Surjective κ ∧
    (∀ i, e.toEquiv (S.coords.point i) = U.coords.point (σ i) ∧
      ∀ ζ, e.toEquiv (S.coords.boundaryParam i ζ) = U.coords.boundaryParam (σ i) ζ) ∧
    (∀ k, s((U.node k).1, (U.node k).2) =
      Sum.elim (fun a => Sym2.map f s((S.node a).1, (S.node a).2))
        (fun _ => s(f (Sum.elim S.openIn S.openOut p), f (Sum.elim S.openIn S.openOut p'))) (τ k)) ∧
    (∀ o, U.openIn o = f (S.openIn (ιIn o))) ∧ (∀ o, U.openOut o = f (S.openOut (ιOut o))) ∧
    (∀ c, U.closedOut c = σ (S.closedOut (κ c)) ∧ U.closedMark c = S.closedMark (κ c)) ∧
    ∀ q, q ∉ range (specialPoints S.openIn S.openOut S.node) → U.label (f q) = S.label q

/-- `U` is `S` with its open marked point `p` (incoming `inl`, outgoing `inr`) forgotten; the other
marked points (in their order), closed circles, nodes and free labels are kept.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsForgetting {α' β' : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    (p : Fin α.numOpen ⊕ Fin β.numOpen) (U : BorderedNodalSurface α' β') : Prop :=
  ∃ (e : RiemannSurface.Biholomorph S.carrier U.carrier) (σ : Fin S.holes ≃ Fin U.holes)
    (τ : Fin U.nodes ≃ Fin S.nodes) (ιIn : Fin α'.numOpen → Fin α.numOpen)
    (ιOut : Fin β'.numOpen → Fin β.numOpen) (κ : Fin β'.numClosed → Fin β.numClosed),
    let f : Fin S.holes × Circle → Fin U.holes × Circle := fun q => (σ q.1, q.2)
    StrictMono ιIn ∧ range ιIn = {o | .inl o ≠ p} ∧
    StrictMono ιOut ∧ range ιOut = {o | .inr o ≠ p} ∧ StrictMono κ ∧ Function.Surjective κ ∧
    (∀ i, e.toEquiv (S.coords.point i) = U.coords.point (σ i) ∧
      ∀ ζ, e.toEquiv (S.coords.boundaryParam i ζ) = U.coords.boundaryParam (σ i) ζ) ∧
    (∀ k, s((U.node k).1, (U.node k).2) = Sym2.map f s((S.node (τ k)).1, (S.node (τ k)).2)) ∧
    (∀ o, U.openIn o = f (S.openIn (ιIn o))) ∧ (∀ o, U.openOut o = f (S.openOut (ιOut o))) ∧
    (∀ c, U.closedOut c = σ (S.closedOut (κ c)) ∧ U.closedMark c = S.closedMark (κ c)) ∧
    ∀ q, q ∉ range (specialPoints S.openIn S.openOut S.node) → U.label (f q) = S.label q

end BorderedNodalSurface

namespace ComplementaryLemmas

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ}

/-- A stage in the gluing of `S ∈ N(α, β)` to `T ∈ N(β, γ)`: a surface with boundary nodes that
consists of the components of `S` and `T` except some discs, which have been contracted. Its nodes
and its open marked points are points of the boundary circles of `S` and `T`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
structure GluingStage (S : BorderedNodalSurface α β) (T : BorderedNodalSurface β γ) where
  /-- The boundary circles of the contracted discs. -/
  contracted : Set (Fin S.holes ⊕ Fin T.holes)
  /-- The nodes, each as the unordered pair of its branches. -/
  node : Set (Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle))
  /-- The incoming open marked points. -/
  openIn : Fin α.numOpen → (Fin S.holes ⊕ Fin T.holes) × Circle
  /-- The outgoing open marked points. -/
  openOut : Fin γ.numOpen → (Fin S.holes ⊕ Fin T.holes) × Circle

namespace GluingStage

variable {S : BorderedNodalSurface α β} {T : BorderedNodalSurface β γ}

variable (S T) in
/-- The first stage: `S` and `T` with their nodes and, for each `o`, a node that joins outgoing `o`
of `S` to incoming `o` of `T`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def nodal : GluingStage S T where
  contracted := ∅
  node := range (fun k => s(Prod.map .inl id (S.node k).1, Prod.map .inl id (S.node k).2)) ∪
    range (fun k => s(Prod.map .inr id (T.node k).1, Prod.map .inr id (T.node k).2)) ∪
    range fun o => s(Prod.map .inl id (S.openOut o), Prod.map .inr id (T.openIn o))
  openIn o := Prod.map .inl id (S.openIn o)
  openOut o := Prod.map .inr id (T.openOut o)

/-- The special points on the boundary circle `i`: open marked points and branches of nodes.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def special (G : GluingStage S T) (i : Fin S.holes ⊕ Fin T.holes) :
    Set ((Fin S.holes ⊕ Fin T.holes) × Circle) :=
  {p | p.1 = i ∧ (p ∈ range G.openIn ∨ p ∈ range G.openOut ∨ ∃ z ∈ G.node, p ∈ z)}

variable (S T) in
/-- The boundary circle `i` bounds a disc: a component of genus `0` without other circles.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsDisc (i : Fin S.holes ⊕ Fin T.holes) : Prop :=
  let point := Sum.map S.coords.point T.coords.point
  Surface.HasGenus (connectedComponent (point i)) 0 ∧
    ∀ j, point j ∈ connectedComponent (point i) → j = i

/-- `H` is `G` with one unstable disc contracted: the disc has at most two special points, and one
of them is a branch of a node whose other branch `r` lies on another circle. The disc is contracted
to `r`, so that its other special point, if there is one, comes to lie at `r`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def Contracts (G H : GluingStage S T) : Prop :=
  ∃ q r, s(q, r) ∈ G.node ∧ r.1 ≠ q.1 ∧ IsDisc S T q.1 ∧ (G.special q.1).encard ≤ 2 ∧
    let c : (Fin S.holes ⊕ Fin T.holes) × Circle → (Fin S.holes ⊕ Fin T.holes) × Circle :=
      fun p => if p.1 = q.1 then r else p
    H.contracted = insert q.1 G.contracted ∧ H.node = Sym2.map c '' (G.node \ {s(q, r)}) ∧
      H.openIn = c ∘ G.openIn ∧ H.openOut = c ∘ G.openOut

/-- The discs whose only special points are the two branches of one node.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def loops (G : GluingStage S T) : Set (Fin S.holes ⊕ Fin T.holes) :=
  {i | IsDisc S T i ∧ ∃ q r, s(q, r) ∈ G.node ∧ G.special i = {q, r}}

/-- `U` is the surface of the stage `G`: `e` embeds it as the components of `S` and `T` that are not
contracted, with the nodes, marked points and labels of `G`. Only a disc whose special points are
the two branches of one node is replaced, by an exceptional annulus: a second hole is cut out, and
the two circles carry the labels of the two arcs between the branches.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def Presents (G : GluingStage S T) (U : BorderedNodalSurface α γ) : Prop :=
  ∃ (e : U.carrier → S.carrier ⊕ T.carrier) (σ : Fin S.holes ⊕ Fin T.holes → Fin U.holes),
    let f : (Fin S.holes ⊕ Fin T.holes) × Circle → Fin U.holes × Circle := fun p => (σ p.1, p.2)
    let point := Sum.map S.coords.point T.coords.point
    let label : (Fin S.holes ⊕ Fin T.holes) × Circle → Λ := fun p =>
      Sum.elim (fun i => S.label (i, p.2)) (fun i => T.label (i, p.2)) p.1
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ IsOpenEmbedding e ∧
    range e = {x | ∀ i ∈ G.contracted, x ∉ connectedComponent (point i)} ∧
    (∀ i ∉ G.contracted, e (U.coords.point (σ i)) = point i ∧ ∀ ζ,
      e (U.coords.boundaryParam (σ i) ζ) =
        Sum.map (S.coords.boundaryParam · ζ) (T.coords.boundaryParam · ζ) i) ∧
    (∀ j ∉ σ '' G.contractedᶜ, ∃ i ∈ G.loops,
      e (U.coords.point j) ∈ connectedComponent (point i)) ∧
    range (fun k => s((U.node k).1, (U.node k).2)) =
      Sym2.map f '' {z ∈ G.node | ∀ p ∈ z, p.1 ∉ G.loops} ∧
    U.openIn = f ∘ G.openIn ∧ U.openOut = f ∘ G.openOut ∧
    (∀ c, U.closedOut c = σ (.inr (T.closedOut c)) ∧ U.closedMark c = T.closedMark c) ∧
    (∀ p, p.1 ∉ G.contracted → p.1 ∉ G.loops → p ∉ (nodal S T).special p.1 →
      U.label (f p) = label p) ∧
    ∀ i ∈ G.loops, U.IsExceptionalAnnulus (σ i) ∧ ∃ q r j, s(q, r) ∈ G.node ∧ q.1 = i ∧
      j ≠ σ i ∧ U.coords.point j ∈ connectedComponent (U.coords.point (σ i)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ζ, U.label (σ i, ζ) = label (i, q.2 * Circle.exp t) ∧
        U.label (j, ζ) = label (i, q.2 * Circle.exp (-t))

end GluingStage

/-- `U ∈ N(α, γ)` is the composite of `S ∈ N(α, β)` and `T ∈ N(β, γ)`: outgoing `o` of `S` and
incoming `o` of `T` are joined by a node, for each `o`, and then the unstable discs are contracted
one after another. So a disc with one incoming and one outgoing point acts as the identity beside
any other components, a disc with two incoming points joins the points to which it is glued, and a
disc with one point forgets the point to which it is glued.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
def IsStableGluing (S : BorderedNodalSurface α β) (T : BorderedNodalSurface β γ)
    (U : BorderedNodalSurface α γ) : Prop :=
  ∃ G : GluingStage S T, Relation.ReflTransGen GluingStage.Contracts (.nodal S T) G ∧ G.Presents U

end ComplementaryLemmas

namespace BorderedNodalSurface

/-- The open gluing maps `N(α, β) × N(β, γ) → N(α, γ)` (empty unless `C(α) = C(β) = 0`). They send
`(S, T)` to the surface that is left when `S` and `T` are glued by nodes and unstable discs are
contracted, for any `S` and `T`. The other laws spell out common cases: nothing is contracted, or
one of the two surfaces consists of identity strands (any number of them) and at most one other
disc with one or two points. That disc joins the two points of the other surface to which it is
glued by a node, or forgets the one point.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 31, prose.
Catalogue: qt-con-gluing-maps-for-the-moduli-spaces-n. -/
structure OpenGluing (Λ : Type*) where
  /-- The gluing map `N(α, β) × N(β, γ) → N(α, γ)`. -/
  glue {α β γ : OpenClosedBoundary Λ} : Moduli α β → Moduli β γ → Moduli α γ
  /-- It sends `(S, T)` to their composite: nodes, then contraction of unstable discs. -/
  glue_stable {α β γ : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ) :
    ComplementaryLemmas.IsStableGluing S T U → glue (Moduli.mk S) (Moduli.mk T) = Moduli.mk U
  /-- It sends `(S, T)` to any gluing `U` of `S` and `T`. -/
  glue_mk {α β γ : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ) :
    S.IsGluing T U → glue (Moduli.mk S) (Moduli.mk T) = Moduli.mk U
  /-- Gluing the identity surface on the right is the identity. -/
  glue_identity_right {α β : OpenClosedBoundary Λ} (x : Moduli α β)
    (T : BorderedNodalSurface β β) : T.IsIdentity → glue x (Moduli.mk T) = x
  /-- Gluing the identity surface on the left is the identity. -/
  glue_identity_left {β γ : OpenClosedBoundary Λ} (T : BorderedNodalSurface β β)
    (y : Moduli β γ) : T.IsIdentity → glue (Moduli.mk T) y = y
  /-- A disc component with two incoming points `o`, `o'` beside identity strands `ι c → c` joins
  the outgoing points `o`, `o'` of `S` by a node. -/
  glue_selfGluing_right {α β γ : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ) (o o' : Fin β.numOpen)
    (ι : Fin γ.numOpen → Fin β.numOpen) : T.IsExceptionalIn {o, o'} ι →
      S.IsSelfGluing (.inr o) (.inr o') U → glue (Moduli.mk S) (Moduli.mk T) = Moduli.mk U
  /-- A disc component with two outgoing points `o`, `o'` beside identity strands `a → ι a` joins
  the incoming points `o`, `o'` of `T` by a node. -/
  glue_selfGluing_left {α β γ : OpenClosedBoundary Λ} (D : BorderedNodalSurface α β)
    (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ) (o o' : Fin β.numOpen)
    (ι : Fin α.numOpen → Fin β.numOpen) : D.IsExceptionalOut {o, o'} ι →
      T.IsSelfGluing (.inl o) (.inl o') U → glue (Moduli.mk D) (Moduli.mk T) = Moduli.mk U
  /-- A disc component with one incoming point `o` beside identity strands `ι c → c` forgets the
  outgoing point `o` of `S`. -/
  glue_forgetting_right {α β γ : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
    (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ) (o : Fin β.numOpen)
    (ι : Fin γ.numOpen → Fin β.numOpen) : T.IsExceptionalIn {o} ι →
      S.IsForgetting (.inr o) U → glue (Moduli.mk S) (Moduli.mk T) = Moduli.mk U
  /-- A disc component with one outgoing point `o` beside identity strands `a → ι a` forgets the
  incoming point `o` of `T`. -/
  glue_forgetting_left {α β γ : OpenClosedBoundary Λ} (D : BorderedNodalSurface α β)
    (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ) (o : Fin β.numOpen)
    (ι : Fin α.numOpen → Fin β.numOpen) : D.IsExceptionalOut {o} ι →
      T.IsForgetting (.inl o) U → glue (Moduli.mk D) (Moduli.mk T) = Moduli.mk U

end BorderedNodalSurface

/-- A morphism `m → n` of `M`: a stable, possibly disconnected, curve by its normalisation, with
`nodes` pairs of points glued, `m` incoming then `n` outgoing marked points, special points
distinct, every component with `2 g_v - 2 + n_v > 0`.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-def-m-the-deligne-mumford-analog-of-segal-s-category. -/
structure StableCurve (m n : ℕ) where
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
  /-- The incoming, then outgoing, marked points. -/
  mark : Fin m ⊕ Fin n → carrier
  injective_special : Function.Injective (nodalSpecialPoints mark node)
  stable : ∀ x : carrier, 3 ≤ 2 * Surface.genus (connectedComponent x) +
    Nat.card {p // nodalSpecialPoints mark node p ∈ connectedComponent x}

namespace StableCurve

attribute [instance] topologicalSpace chartedSpace riemannSurface

variable {l m n : ℕ}

/-- `e`, `τ` form an isomorphism `C ≅ D`: nodes to nodes (either order), marks to marks.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-def-m-the-deligne-mumford-analog-of-segal-s-category. -/
def IsoVia (C D : StableCurve m n) (e : RiemannSurface.Biholomorph C.carrier D.carrier)
    (τ : Fin C.nodes ≃ Fin D.nodes) : Prop :=
  (∀ k, D.node (τ k) = Prod.map e.toEquiv e.toEquiv (C.node k) ∨
    D.node (τ k) = (Prod.map e.toEquiv e.toEquiv (C.node k)).swap) ∧
  ∀ i, D.mark i = e.toEquiv (C.mark i)

/-- `M(m, n)`: stable curves up to isomorphism.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-def-m-the-deligne-mumford-analog-of-segal-s-category. -/
def Moduli (m n : ℕ) : Type 1 := Quot fun C D : StableCurve m n => ∃ e τ, IsoVia C D e τ

/-- `e`, `τ` exhibit `E` as `C` then `D`: `e : C ⊔ D ≅ E`, with the nodes of both and one joining
outgoing `j` of `C` to incoming `j` of `D`, for each `j`.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-def-m-the-deligne-mumford-analog-of-segal-s-category. -/
def IsGluingVia (C : StableCurve l m) (D : StableCurve m n) (E : StableCurve l n)
    (e : RiemannSurface.Biholomorph (C.carrier ⊕ D.carrier) E.carrier)
    (τ : Fin E.nodes ≃ Fin C.nodes ⊕ Fin D.nodes ⊕ Fin m) : Prop :=
    (∀ k, s((E.node k).1, (E.node k).2) = Sym2.map e.toEquiv
      (Sum.elim (fun a => Sym2.map Sum.inl (s((C.node a).1, (C.node a).2)))
        (Sum.elim (fun b => Sym2.map Sum.inr (s((D.node b).1, (D.node b).2)))
          fun j => s(Sum.inl (C.mark (.inr j)), Sum.inr (D.mark (.inl j)))) (τ k))) ∧
    (∀ i, E.mark (.inl i) = e.toEquiv (.inl (C.mark (.inl i)))) ∧
    ∀ j, E.mark (.inr j) = e.toEquiv (.inr (D.mark (.inr j)))

/-- `E` is `C` then `D`: `E ≅ C ⊔ D`, with the nodes of both and one joining outgoing `j` of `C`
to incoming `j` of `D`, for each `j`.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-def-m-the-deligne-mumford-analog-of-segal-s-category. -/
def IsGluing (C : StableCurve l m) (D : StableCurve m n) (E : StableCurve l n) : Prop :=
  ∃ e τ, C.IsGluingVia D E e τ

/-- `χ(Σ)` in the degree formula: `∑_v (2 - 2 g_v) - 2 #nodes - m - n`, the Euler characteristic of
`Σ` without its marked points and its nodes. A smooth curve near `Σ` has the same value, and the
values of two curves add up when they are composed. The nodal curve itself, without its marked
points only, has a larger Euler characteristic, by one for every node.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-the-tcft-associated-to-gromov-witten-invariants-of-a-compact. -/
def eulerChar (C : StableCurve m n) : ℤ :=
  (∑ᶠ K : ConnectedComponents C.carrier,
    (2 - 2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ))) - 2 * C.nodes - m - n

/-- The real virtual dimension `d (χ(Σ) + #I + #J)` of maps `Σ → X`, `dim X = 2d`, `c₁(X) = 0`:
`d (2 - 2 g)` for a connected curve of arithmetic genus `g`, smooth or nodal.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-the-tcft-associated-to-gromov-witten-invariants-of-a-compact. -/
def virtualDimension (d : ℤ) (C : StableCurve m n) : ℤ := d * (C.eulerChar + m + n)

/-- The degree `d χ(Σ) + d #J - d #I` of the operation `C_*(X)^{⊗I} → C_*(X)^{⊗J}` of `Σ`. The
degree of a composite is the sum of the degrees.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-the-tcft-associated-to-gromov-witten-invariants-of-a-compact. -/
def gromovWittenDegree (d : ℤ) (C : StableCurve m n) : ℤ := d * C.eulerChar + d * n - d * m

end StableCurve

/-- `M`: objects `n : ℕ`, morphisms `M(m, n)`, an associative composition sending `(C, D)` to any
gluing of them.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-def-m-the-deligne-mumford-analog-of-segal-s-category. -/
structure DeligneMumfordSegalCategory where
  /-- The composition `M(l, m) × M(m, n) → M(l, n)`. -/
  comp {l m n : ℕ} : StableCurve.Moduli l m → StableCurve.Moduli m n → StableCurve.Moduli l n
  /-- It sends `(C, D)` to any gluing `E` of `C` and `D`. -/
  comp_mk {l m n : ℕ} (C : StableCurve l m) (D : StableCurve m n) (E : StableCurve l n) :
    C.IsGluing D E → comp (Quot.mk _ C) (Quot.mk _ D) = Quot.mk _ E
  /-- It is associative. -/
  comp_assoc {k l m n : ℕ} (x : StableCurve.Moduli k l) (y : StableCurve.Moduli l m)
    (z : StableCurve.Moduli m n) : comp (comp x y) z = comp x (comp y z)

/-- The derivative at `x` of a biholomorphism `e`, in the charts at `x` and `e x`: Mathlib's
manifold derivative `mfderiv 𝓘(ℂ) 𝓘(ℂ) e x` applied to `1`.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
abbrev RiemannSurface.Biholomorph.chartDeriv {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] (e : RiemannSurface.Biholomorph X Y) (x : X) : ℂ :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x (1 : ℂ)

/-- A morphism of `M'`: a stable curve with a tangent direction at each marked point (the unit `u`
in the chart there) and at each node a unit of the chart-trivialised `T_a ⊗ T_b`.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
structure DecoratedStableCurve (m n : ℕ) extends StableCurve m n where
  /-- The tangent direction at each marked point, as a unit in the chart there. -/
  markDirection : Fin m ⊕ Fin n → Circle
  /-- At each node, a unit of `T_a ⊗ T_b` in the product of the charts at its branches. -/
  nodeTwist : Fin nodes → Circle

namespace DecoratedStableCurve

variable {l m n : ℕ}

/-- An isomorphism of curves turning each decoration by the phase of its chart derivative(s).
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
def IsoVia (C D : DecoratedStableCurve m n) (e : RiemannSurface.Biholomorph C.carrier D.carrier)
    (τ : Fin C.nodes ≃ Fin D.nodes) : Prop :=
  StableCurve.IsoVia C.toStableCurve D.toStableCurve e τ ∧
    (∀ i, (D.markDirection i : ℂ) * ‖e.chartDeriv (C.mark i)‖ =
      C.markDirection i * e.chartDeriv (C.mark i)) ∧
    ∀ k, (D.nodeTwist (τ k) : ℂ) * ‖e.chartDeriv (C.node k).1 * e.chartDeriv (C.node k).2‖ =
      C.nodeTwist k * (e.chartDeriv (C.node k).1 * e.chartDeriv (C.node k).2)

/-- `M'(m, n)`: decorated stable curves up to isomorphism.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
def Moduli (m n : ℕ) : Type 1 := Quot fun C D : DecoratedStableCurve m n => ∃ e τ, IsoVia C D e τ

/-- The functor `M' → M` on morphisms: forget the decorations.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
def forget : Moduli m n → StableCurve.Moduli m n :=
  Quot.lift (fun C => Quot.mk _ C.toStableCurve) fun _ _ ⟨e, τ, h, _⟩ => Quot.sound ⟨e, τ, h⟩

/-- The source decoration of node `k` of a gluing `τ` of `C` and `D`, with its two branches in
`C ⊔ D`: an old node keeps its twist; the new node `j` gets `u_j v_j`, the product of the outgoing
direction of `C` and the incoming direction of `D` at `j`.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
def gluedTwist (C : DecoratedStableCurve l m) (D : DecoratedStableCurve m n) :
    Fin C.nodes ⊕ Fin D.nodes ⊕ Fin m →
      Circle × (C.carrier ⊕ D.carrier) × (C.carrier ⊕ D.carrier) :=
  Sum.elim (fun a => (C.nodeTwist a, .inl (C.node a).1, .inl (C.node a).2))
    (Sum.elim (fun b => (D.nodeTwist b, .inr (D.node b).1, .inr (D.node b).2))
      fun j => (C.markDirection (.inr j) * D.markDirection (.inl j), .inl (C.mark (.inr j)),
        .inr (D.mark (.inl j))))

/-- `E` is `C` then `D` in `M'`: a gluing `e`, `τ` of the curves carrying each decoration of `C`
and `D` over to `E` (turned by the phase of the chart derivative of `e`), the twist at the new node
`j` being the product of the two glued marked directions.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
def IsGluing (C : DecoratedStableCurve l m) (D : DecoratedStableCurve m n)
    (E : DecoratedStableCurve l n) : Prop :=
  ∃ e τ, StableCurve.IsGluingVia C.toStableCurve D.toStableCurve E.toStableCurve e τ ∧
    (∀ i, (E.markDirection (.inl i) : ℂ) * ‖e.chartDeriv (.inl (C.mark (.inl i)))‖ =
      C.markDirection (.inl i) * e.chartDeriv (.inl (C.mark (.inl i)))) ∧
    (∀ j, (E.markDirection (.inr j) : ℂ) * ‖e.chartDeriv (.inr (D.mark (.inr j)))‖ =
      D.markDirection (.inr j) * e.chartDeriv (.inr (D.mark (.inr j)))) ∧
    ∀ k, (E.nodeTwist k : ℂ) * ‖e.chartDeriv (gluedTwist C D (τ k)).2.1 *
      e.chartDeriv (gluedTwist C D (τ k)).2.2‖ = (gluedTwist C D (τ k)).1 *
        (e.chartDeriv (gluedTwist C D (τ k)).2.1 * e.chartDeriv (gluedTwist C D (τ k)).2.2)

end DecoratedStableCurve

/-- `M'`: objects `n : ℕ`, morphisms `M'(m, n)`, an associative composition sending `(C, D)` to
any decorated gluing of them.
See more: Costello, TCFTs and Calabi–Yau categories, §2.4, unnumbered.
Catalogue: qt-con-real-oriented-blow-up-of-deligne-mumford-moduli-space-kimura. -/
structure DecoratedDeligneMumfordSegalCategory where
  /-- The composition `M'(l, m) × M'(m, n) → M'(l, n)`. -/
  comp {l m n : ℕ} : DecoratedStableCurve.Moduli l m → DecoratedStableCurve.Moduli m n →
    DecoratedStableCurve.Moduli l n
  /-- It sends `(C, D)` to any decorated gluing `E` of `C` and `D`. -/
  comp_mk {l m n : ℕ} (C : DecoratedStableCurve l m) (D : DecoratedStableCurve m n)
    (E : DecoratedStableCurve l n) :
    C.IsGluing D E → comp (Quot.mk _ C) (Quot.mk _ D) = Quot.mk _ E
  /-- It is associative. -/
  comp_assoc {k l m n : ℕ} (x : DecoratedStableCurve.Moduli k l)
    (y : DecoratedStableCurve.Moduli l m) (z : DecoratedStableCurve.Moduli m n) :
    comp (comp x y) z = comp x (comp y z)

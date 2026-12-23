/-
Nice bordered Heegaard diagrams of manifolds with torus boundary and their type D structures.
-/
import Canon.BorderedFloer.TypeD
import Canon.HeegaardFloer.Hat
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Bordered Floer type D structures from nice diagrams

A bordered Heegaard diagram of a three-manifold `M` with torus boundary is drawn on a closed
surface: the two α-arcs are closed up to two loops through one extra point `p`, whose removal
gives back the surface with boundary.  The four corners at `p` are numbered counterclockwise by
the labels `0, 1, 2, 3` of the boundary regions, the corner `0` lying in the region of the base
point.  In a nice diagram the type D structure counts empty embedded bigons and squares in the
interior and triangles with a corner at `p`, possibly covering several adjacent corners there.

The combinatorics is that of the cell codes of `HeegaardFloer`, with one crossing singled out.

## Main definitions

* `BorderedFloer.IsBorderedStructure`: bordered three-manifolds with torus boundary.
* `BorderedFloer.IsBorderedDiagram`: bordered Heegaard diagrams with torus boundary.
* `BorderedFloer.IsBorderedDiagramOf`: bordered Heegaard diagrams of a parametrised manifold.
* `BorderedFloer.IsBorderedCode`: codes read off diagrams.
* `BorderedFloer.IsNiceBorderedDiagram`: nice diagrams.
* `BorderedFloer.typeDMatrix`: the structure matrix of a code read off a diagram.
* `BorderedFloer.IsCFD`: the type D invariant.
-/

open Set Topology HeegaardFloer

namespace BorderedFloer

noncomputable section

variable {M : Type*} [TopologicalSpace M]

/-- The pair of a space `M` with the set `bd` and the map `φ` is a *bordered three-manifold*: `M` is
a compact connected orientable three-manifold, `bd` is its boundary, and `φ` parametrises the
boundary as the standard torus, a continuous map of the plane onto it whose fibres are the
translates of the lattice `ℤ × ℤ`.  As `M` is Hausdorff this is a homeomorphism of the torus with
the boundary.  It sends the vertical axis to the curve `α` and the horizontal one to `β`; the base
point is next to their meeting point, the image of the lattice.

See more: hrw-bordered-floer-homology p.11 ; hrw-bordered-floer-homology p.15
Convention: manifolds are topological, in dimension three the same as smooth; of the two orientations of `M` the one meant is that whose boundary orientation, outward normal first, is the orientation `φ` carries from the plane, so that `β · α = 1`. -/
structure IsBorderedStructure (bd : Set M) (φ : ℝ × ℝ → M) : Prop where
  /-- The space is a three-manifold, possibly with boundary. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 M
  /-- The manifold is compact. -/
  compactSpace : CompactSpace M
  /-- The manifold is connected. -/
  connectedSpace : ConnectedSpace M
  /-- The manifold is orientable. -/
  orientable : Nonempty (TopManifold.Orientation 3 M)
  /-- The set `bd` is the boundary of the manifold. -/
  boundary_eq : TopManifold.boundary 3 M = bd
  /-- The parametrisation is continuous. -/
  continuous : Continuous φ
  /-- The parametrisation is onto the boundary. -/
  range_eq : range φ = bd
  /-- Its fibres are the translates of the lattice. -/
  apply_eq_iff : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))

/-- The point of the axis `s` of the plane at height `t`: `s = 0` is the vertical axis. -/
def axisPoint (s : Fin 2) (t : ℝ) : ℝ × ℝ :=
  if s = 0 then (0, t) else (t, 0)

/-- The surface with one boundary circle that is left of the closed surface `S` when the open disc
of radius one half of the chart `e` is taken out. -/
def borderedSurface (S : Set M) (e : OpenPartialHomeomorph S ℂ) : Set M :=
  S \ (fun x => ((e.symm x : S) : M)) '' Metric.ball 0 (1 / 2)

variable {m g : ℕ}

/-- A *bordered Heegaard diagram* of genus `g + 1` with torus boundary.  Its surface is
`borderedSurface S e`: a disc of a closed surface `S` is taken out, and the chart `e` around the
disc orients the surface.

* The `g + 1` circles `b` and the `g` circles `a` are simple closed curves in the interior, disjoint
  in each family.
* The two arcs are what is left of the loops `l 0` and `l 1`, simple closed curves that meet only
  at the centre `l 0 1` of the disc, miss the circles `a` and are the axes of the chart.
* The base point `z` is on the boundary circle, off the arcs.  Along the boundary come next the end
  of `l 0`, the start of `l 1`, the start of `l 0` and the end of `l 1`.
* The circles `b` cross the circles `a` and the arcs transversely.
* Neither the circles `b` nor the circles `a` with the arcs separate the surface.

See more: lot-bordered-heegaard-floer p.36 ; lot-bordered-heegaard-floer p.37 ; lot-bordered-heegaard-floer p.132
Convention: torus boundary, so two arcs; `S` lies in any space `M`; a disc fills in the boundary circle, and the arcs are closed up through one point of it; its chart `e` orients the surface; the arcs are numbered and directed by the order of their ends after the base point; transversality is by charts. -/
structure IsBorderedDiagram (S : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (e : OpenPartialHomeomorph S ℂ) (z : M) : Prop where
  /-- The surface with the disc is closed of genus `g + 1`. -/
  nonempty_homeomorph : Nonempty (S ≃ₜ frontier (Manifold3.handlebody (g + 1)))
  /-- The β-circles are disjoint simple closed curves in the interior of the surface. -/
  upper : (∀ j, IsEmbedding (b j) ∧ range (b j) ⊆ S \ (↑) '' e.source) ∧
    Pairwise fun j j' => Disjoint (range (b j)) (range (b j'))
  /-- The α-circles are disjoint simple closed curves in the interior of the surface. -/
  lower : (∀ i, IsEmbedding (a i) ∧ range (a i) ⊆ S \ (↑) '' e.source) ∧
    Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))
  /-- The loops are simple, miss the α-circles and meet only at their common base point. -/
  loops : (∀ s, IsEmbedding (l s) ∧ range (l s) ⊆ S ∧ ∀ i, Disjoint (range (a i)) (range (l s))) ∧
    range (l 0) ∩ range (l 1) = {l 0 1} ∧ l 1 1 = l 0 1
  /-- In the chart the loops are the axes and meet at the centre. -/
  isCrossingChart : Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) e
  /-- The last parts of the loops are the positive axes. -/
  ends : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ r ∈ Ioo (0 : ℝ) 1,
      l 0 (Circle.exp (2 * Real.pi * -t)) = ((e.symm (r : ℂ) : S) : M)) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1,
      l 1 (Circle.exp (2 * Real.pi * -t)) = ((e.symm (r * Complex.I) : S) : M)
  /-- The base point is on the boundary circle between the positive axes. -/
  basepoint : ∃ θ ∈ Ioo 0 (Real.pi / 2),
    z = ((e.symm (Complex.exp (θ * Complex.I) / 2) : S) : M)
  /-- The β-circles cross the α-circles and the arcs transversely. -/
  transverse : ∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ ⋃ j, range (b j),
    ∃ c, Manifold3.IsCrossingChart S ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
      (⋃ j, range (b j)) y c
  /-- The complements of the β-circles and of the α-curves are connected. -/
  connected : IsConnected (borderedSurface S e \ ⋃ j, range (b j)) ∧
    IsConnected (borderedSurface S e \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)))

/-- The curves `a`, `b` and `l` on the surface `C ∩ U` are a bordered Heegaard diagram *of* the
bordered three-manifold `(M, φ)`:

* `M` is the union of `C` and a handlebody `U` of genus `g + 1` along the boundary surface of
  `U`, and the boundary of `M` lies in `C` off `U`;
* the circles `b` bound discs in `U`, and the circles `a` bound disjoint discs `D` in `C` off the
  boundary of `M`;
* the loops `l 0` and `l 1` are joined inside `C`, off the discs, by embedded annuli `G s` to the
  images of the vertical and the horizontal axis, the annuli meeting in a single segment;
* what is left of `C` off the surface, the boundary, the discs and the annuli is an open ball.

See more: lot-bordered-heegaard-floer p.38 ; lot-bordered-heegaard-floer p.41 ; hrw-bordered-floer-homology p.12
Convention: a classical Heegaard diagram of `M` with two further loops on its surface, the arcs closed up, which are parallel to the curves `α` and `β` of the parametrised boundary; the orientation of the surface, given where the loops cross, is that of the boundary seen from inside `M`. -/
structure IsBorderedDiagramOf [T2Space M] (bd : Set M) (φ : ℝ × ℝ → M) (g : ℕ)
    (C U : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) : Prop where
  /-- The pair is a bordered three-manifold. -/
  isBorderedStructure : IsBorderedStructure bd φ
  /-- The curves are a bordered diagram on the surface. -/
  exists_isBorderedDiagram : ∃ e z, IsBorderedDiagram (C ∩ U) a b l e z
  /-- The pieces cover `M`. -/
  union_eq_univ : C ∪ U = univ
  /-- The piece `C` is closed. -/
  isClosed : IsClosed C
  /-- The piece `U` is a handlebody of genus `g + 1` with boundary surface `C ∩ U`. -/
  exists_homeomorph : ∃ e : U ≃ₜ Manifold3.handlebody (g + 1),
    ∀ x : U, (x : M) ∈ C ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 1))
  /-- The handlebody misses the boundary of `M`. -/
  disjoint_boundary : Disjoint U bd
  /-- The β-circles bound discs in the handlebody. -/
  upper_bounds : ∀ j, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ U ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ C ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = b j u
  /-- Discs and annuli cut `C` into a ball. -/
  exists_cut : ∃ (D : Fin g → Metric.closedBall (0 : ℂ) 1 → M)
      (G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M),
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ C ∧ Disjoint (range (D i)) bd ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, D i z ∈ U ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D i z = a i u) ∧
    (Pairwise fun i i' => Disjoint (range (D i)) (range (D i'))) ∧
    (∀ i s, Disjoint (range (D i)) (range (G s))) ∧
    (∀ s, IsEmbedding (G s) ∧ range (G s) ⊆ C ∧ (∀ u r, G s (u, r) ∈ U ↔ r = 0) ∧
      (∀ u r, G s (u, r) ∈ bd ↔ r = 1) ∧ (∀ u, G s (u, 0) = l s u) ∧
      ∀ t : ℝ, G s (Circle.exp (2 * Real.pi * t), 1) = φ (axisPoint s t)) ∧
    (∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2) ∧
    Nonempty (↥(C \ (U ∪ bd ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s))) ≃ₜ
      Metric.ball (0 : ℂ × ℝ) 1)

/-- The points `pt`, the charts `c` and the point `w` show the code `(p₀, edge, low, up, P)` to be
read off a bordered diagram with surface `S`, α-circles `a`, loops `l` and β-circles `b`.  The
crossings are `l 0 1`, numbered `p₀`, and the points where a β-circle meets an α-circle or loop;
`low` and `up` tell the curves through a crossing.  Charts at the crossings, inducing one
orientation, send the α-curves to the real and the β-curves to the imaginary axis; at `p₀` they
send `l 0` to the real and `l 1` to the imaginary axis, the ends in the directions `1, i, -1, -i`
being the starts of `l 0` backwards, `l 1` backwards, `l 0` forwards and `l 1` forwards.  The arcs
and corners are as for `HeegaardFloer.IsCellCode`, the point `w` is in the region of the corner
`(p₀, 0)`, that of the base point, and `P` consists of the corners in that region. -/
def IsBorderedCodeAt (S : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (P : Finset (Fin m × ZMod 4)) (pt : Fin m → M) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (w : M) : Prop :=
  let A : Set M := (⋃ i, range (a i)) ∪ ⋃ s, range (l s)
  let B : Set M := ⋃ j, range (b j)
  (Function.Injective pt ∧ pt p₀ = l 0 1 ∧ pt p₀ ∉ B ∧
    ∀ y, y ∈ range pt ↔ y = l 0 1 ∨ y ∈ A ∩ B) ∧
  (∀ p, p ≠ p₀ → (∃ u, Sum.elim a l (low p) u = pt p) ∧ ∃ u, b (up p) u = pt p) ∧
  (∀ p, (c p).target = Metric.ball 0 1 ∧ (((c p).symm 0 : S) : M) = pt p ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((((c p).symm z : S) : M) ∈ (if p = p₀ then range (l 0) else A) ↔ z.im = 0) ∧
      ((((c p).symm z : S) : M) ∈ (if p = p₀ then range (l 1) else B) ↔ z.re = 0) ∧
      (p = p₀ → (((c p).symm z : S) : M) ∈ A → z.im = 0 ∨ z.re = 0) ∧
      (p = p₀ → (((c p).symm z : S) : M) ∉ B)) ∧
  (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ r ∈ Ioo (0 : ℝ) 1,
      l 0 (Circle.exp (2 * Real.pi * -t)) = (((c p₀).symm (r : ℂ) : S) : M)) ∧
    (∃ r ∈ Ioo (0 : ℝ) 1,
      l 1 (Circle.exp (2 * Real.pi * -t)) = (((c p₀).symm (r * Complex.I) : S) : M))) ∧
  AreCoherentlyOriented c ∧
  (∀ d, edge (edge d) = d ∧ edge d ≠ d ∧ ∃ h : ℝ → ℝ → M,
    ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
    h 0 0 = pt d.1 ∧ h 1 0 = pt (edge d).1 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ A ∪ B ∧ h t 0 ∉ range pt) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : M)) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = (((c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) : S) : M)) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c d.1) d.2 ∧
      h 1 s ∈ cornerSet (c (faceNext edge d).1) (faceNext edge d).2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (A ∪ B)) ∧
  cornerSet (c p₀) 0 ⊆ region S (A ∪ B) w ∧
    ∀ d, d ∈ P ↔ cornerSet (c d.1) d.2 ⊆ region S (A ∪ B) w

/-- The code `(p₀, edge, low, up, P)` is read off a bordered diagram with surface `S`, α-circles
`a`, loops `l` and β-circles `b`: some crossing points, charts and a point in the region of the
base point show it, as in `BorderedFloer.IsBorderedCodeAt`.  Thus the corner `j` at `p₀` is the
boundary region `j`: counterclockwise in the surface, opposite to the order induced on the
boundary, starting from the region of the base point.  Nothing is asked of the other regions.

See more: lot-bordered-heegaard-floer p.128 ; hrw-bordered-floer-homology p.12
Convention: closed surface, extra point `l 0 1`; oriented by the charts, fixed there by the loops: along the boundary from the base point come the start of `α₁ᵃ = -l 0`, the start of `α₂ᵃ = l 1`, the end of `α₁ᵃ`, the end of `α₂ᵃ`, named as on hrw p.12; lot p.128 calls `l 0` the arc `α₂ᵃ`. -/
def IsBorderedCode (S : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (P : Finset (Fin m × ZMod 4)) : Prop :=
  ∃ (pt : Fin m → M) (c : Fin m → OpenPartialHomeomorph S ℂ) (w : M),
    IsBorderedCodeAt S a b l p₀ edge low up P pt c w

/-- Every face away from the base point is a bigon or a square without a corner at `p₀`, or a
triangle with one corner there: the bound on the corners in `IsNiceBorderedDiagram`. -/
def HasSmallFaces (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) : Prop :=
  ∀ d, d ∉ P →
    if p₀ ∈ (faceOf edge d).image Prod.fst then
      (faceOf edge d).card = 3 ∧ ((faceOf edge d).filter fun e => e.1 = p₀).card = 1
    else (faceOf edge d).card = 2 ∨ (faceOf edge d).card = 4

/-- The diagram with surface `S`, α-circles `a`, loops `l` and β-circles `b` is nice: every
component of the surface off the curves, other than that of the base point, is an open disc with
a corner, and going round it there are two or four corners in the interior and, at the boundary,
three with one at `l 0 1`.  The corners and the region of the base point are read through some code
of the diagram; nothing beyond the curves is part of the data.

See more: lot-bordered-heegaard-floer p.107
Convention: on the closed surface a rectangle with a side on the boundary, between two α-arcs and one β-arc, is a triangle with a corner at the extra point; the base point is in the corner that the oriented loops label `0`. -/
def IsNiceBorderedDiagram (S : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) : Prop :=
  let curves : Set M := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)
  ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4))
    (pt : Fin m → M) (c : Fin m → OpenPartialHomeomorph S ℂ) (w : M),
    IsBorderedCodeAt S a b l p₀ edge low up P pt c w ∧
      (∀ y ∈ S \ curves, w ∉ region S curves y →
        Nonempty (region S curves y ≃ₜ Metric.ball (0 : ℂ) 1) ∧
          ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S curves y) ∧
      HasSmallFaces p₀ edge P

/-- A generator: a set of crossings other than `p₀` with exactly one on each β-circle, one on each
α-circle and one on the two loops together. -/
def IsBorderedGenerator (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (x : Finset (Fin m)) : Prop :=
  p₀ ∉ x ∧ (∀ j, (x.filter fun p => up p = j).card = 1) ∧
    (∀ i, (x.filter fun p => low p = Sum.inl i).card = 1) ∧
    (x.filter fun p => ∃ s, low p = Sum.inr s).card = 1

instance (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (x : Finset (Fin m)) : Decidable (IsBorderedGenerator p₀ low up x) := by
  unfold IsBorderedGenerator
  infer_instance

/-- The idempotent of a generator: `ι₀` when it occupies the loop of the vertical axis `α`. -/
def generatorIdem (low : Fin m → Fin g ⊕ Fin 2) (x : Finset (Fin m)) : ZMod 2 :=
  if ∃ p ∈ x, low p = Sum.inr 0 then 0 else 1

/-- The set of corners `S` is a domain from `x` to `y` that the differential counts: with
multiplicity one it is a domain from `x` to `y` away from `p₀`; it is an embedded disc with no
point of `x` or `y` inside and no crossing other than `p₀` with three corners; and either it has
no corner at `p₀` and turns at two or four crossings, or it has some, none of them the corner
`0`, and turns at two further crossings. -/
def IsCountedPolygon (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (S : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) : Prop :=
  (∀ p, p ≠ p₀ →
    (if (p, 1) ∈ S then 1 else 0) + (if (p, 3) ∈ S then 1 else 0) -
        (if (p, 0) ∈ S then 1 else 0) - (if (p, 2) ∈ S then (1 : ℤ) else 0) =
      (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)) ∧
    (∀ p, p ≠ p₀ → cornerCount S p ≠ 3) ∧ (∀ p, p ∈ x ∪ y → cornerCount S p ≠ 4) ∧
    IsEmbeddedDisc edge S ∧ (p₀, 0) ∉ S ∧
    if cornerCount S p₀ = 0 then
      (Finset.univ.filter fun p => cornerCount S p = 1).card = 2 ∨
        (Finset.univ.filter fun p => cornerCount S p = 1).card = 4
    else (Finset.univ.filter fun p => p ≠ p₀ ∧ cornerCount S p = 1).card = 2

instance (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S : Finset (Fin m × ZMod 4))
    (x y : Finset (Fin m)) : Decidable (IsCountedPolygon p₀ edge S x y) := by
  unfold IsCountedPolygon
  infer_instance

/-- The structure matrix of a code on its generators: a counted union of faces away from the base
point from `x` to `y` contributes one, or the Reeb element of the labels of its corners at `p₀`
when there are some, between the idempotents of `x` and `y`, which occupy the other arc on the
type D side.  As the labels run against the boundary orientation, this Reeb element is that of
the reversed chord.  A single chord across two regions has both ends on one arc and so is killed
by the idempotents; in a nice diagram `ρ₁₂` and `ρ₂₃` come up as products of two arrows, once
arrows without chord are cancelled.

For a code read off a nice diagram the entries are the coefficients of `δ¹` that count holomorphic
curves, by the theorem `BorderedFloer.exists_equiv_algebraPart_typeDCoefficient`; for other codes
they need not be.

See more: lot-bordered-heegaard-floer p.108 ; lot-bordered-heegaard-floer p.129 ; lot-bordered-heegaard-floer p.79
Convention: the differential of CFD in a nice diagram, one part per chord sequence; with labels against the boundary orientation (p.128) the Reeb element of the corners is a(-ρ); by the lemma of p.80 the idempotents remove a chord with both ends on one arc, that is a union of two corners at `p₀`. -/
def typeDMatrix (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4)) :
    Matrix {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}
      {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} TorusAlgebra :=
  fun x y => TorusAlgebra.ι (generatorIdem low x.1) *
    (∑ F ∈ (faces edge P).powerset.filter fun F => IsCountedPolygon p₀ edge (F.biUnion id) x.1 y.1,
      if cornerCount (F.biUnion id) p₀ = 0 then 1
      else TorusAlgebra.ρ (Finset.univ.filter fun j => (p₀, j) ∈ F.biUnion id)) *
    TorusAlgebra.ι (generatorIdem low y.1)

/-- The type D structure `N` is the invariant `CFD(M, α, β)` of the parametrised manifold `(M, φ)`
up to homotopy equivalence: it is homotopy equivalent to the type D structure of some nice
bordered Heegaard diagram of `(M, φ)`, whose differential counts bigons, squares and triangles.

For smooth manifolds this is the invariant that counts holomorphic curves in any provincially
admissible diagram, by the theorem `BorderedFloer.isCFD_iff_isTypeDRepresentative`.  The definition
does not use this.

See more: hrw-bordered-floer-homology p.12 ; lot-bordered-heegaard-floer p.107 ; lot-bordered-heegaard-floer p.128
Convention: polygons in a nice diagram are counted, in the source holomorphic curves in any diagram; this is a relation; that every parametrised manifold has a nice diagram and that two of them give homotopy equivalent structures are theorems, not used here. -/
def IsCFD [T2Space M] (bd : Set M) (φ : ℝ × ℝ → M) {G : Type*} [Fintype G]
    [DecidableEq G] (N : TypeD G) : Prop :=
  IsBorderedStructure bd φ ∧
  ∃ (g : ℕ) (C U : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4))
    (N' : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}),
    IsBorderedDiagramOf bd φ g C U a b l ∧
      IsNiceBorderedDiagram (C ∩ U) a b l ∧
      IsBorderedCode (C ∩ U) a b l p₀ edge low up P ∧
      (∀ x, N'.idem x = generatorIdem low x.1) ∧ N'.δ = typeDMatrix p₀ edge low up P ∧
      N.IsHomotopyEquivalent N'

end

end BorderedFloer

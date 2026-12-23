/-
Cell decompositions drawn on an oriented surface and their dual coloured graphs.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.CombinatorialMap.Basic

/-!
# Cell decompositions of a surface and dual graphs

A cell decomposition of a closed oriented surface in Kirillov's sense, a PLCW decomposition, is
drawn on the surface by giving the points of the vertices, a path along every dart and a polygon
for every face, for a combinatorial map that records how they meet. A coloured graph is dual to
it when it has one vertex in every 2-cell and one edge across every edge of the decomposition.

## Main definitions

* `BordismPresentation.StringNet.CellDecomposition`: a combinatorial map drawn on a surface as a
  cell decomposition.
* `BordismPresentation.StringNet.IsDualGraph`: a coloured graph is the dual graph of a cell
  decomposition with given colours.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open scoped Manifold

universe s v u t

namespace BordismPresentation.StringNet

/-- The boundary of the unit square, run counterclockwise from the corner `0` at constant speed on
each side, the time from `0` to `1`. -/
noncomputable def rim (t : ℝ) : ℂ :=
  if t ≤ 1 / 4 then ⟨4 * t, 0⟩ else if t ≤ 1 / 2 then ⟨1, 4 * t - 1⟩
  else if t ≤ 3 / 4 then ⟨3 - 4 * t, 1⟩ else ⟨0, 4 - 4 * t⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]

/-- A cell decomposition of a closed oriented surface, drawn on it: a combinatorial map with a
point for every vertex, a piecewise-linear path for every dart and, for every face, a map of the
square, which is embedded and orientation preserving on the open square and runs along the sides
of the face on the rim, counterclockwise from the first side. The points, the open edges and the
open 2-cells are disjoint and cover the surface.

See more: kirillov-string-net-turaev-viro p.10
Convention: the PLCW decompositions of the source, with the combinatorics recorded by a combinatorial map: each 2-cell is an n-gon, n ≥ 1, whose sides may be identified, read here on the rim of a square. The surface, Hausdorff where it is used, is then compact. -/
structure CellDecomposition (σ : SurfaceOrientation S) (M : CombinatorialMapB D V E F)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) where
  /-- The point of a vertex. -/
  point : V → S
  /-- The path along a dart, from the vertex at which the dart starts. -/
  arc : D → ℝ → S
  /-- The polygon of a face, as a map of the square. -/
  cell : F → ℂ → S
  /-- The points of different vertices differ. -/
  point_injective : Function.Injective point
  /-- The paths are piecewise linear. -/
  isPLPath : ∀ d, IsPLPath (arc d)
  /-- The two darts of an edge have opposite paths. -/
  arc_flip : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, arc (M.flip d) t = arc d (1 - t)
  /-- A dart starts at its vertex. -/
  arc_zero : ∀ d, arc d 0 = point (M.vert d)
  /-- An edge does not meet itself away from its ends. -/
  arc_injOn : ∀ d, InjOn (arc d) (Ioo 0 1)
  /-- An edge does not pass through a vertex. -/
  arc_notMem : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, arc d t ∉ range point
  /-- Two edges do not meet away from their ends. -/
  arc_disjoint : ∀ d d', M.edge d ≠ M.edge d' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    arc d t ≠ arc d' t'
  /-- The polygons are piecewise linear. -/
  isPLMap_cell : ∀ f, PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict (cell f))
  /-- A polygon is injective inside. -/
  cell_injOn : ∀ f, InjOn (cell f) openUnitSquare
  /-- It preserves the orientation inside. -/
  cell_positive : ∀ f, ∀ z ∈ openUnitSquare, σ.IsPositiveAt (cell f) z
  /-- On the rim it runs along the sides of the face, in counterclockwise order. -/
  cell_rim : ∀ f, ∀ j : Fin (_root_.StringNet.walk M (base.1 f)).length,
    ∀ t ∈ Icc (0 : ℝ) 1,
      cell f (rim ((j.1 + t) / (_root_.StringNet.walk M (base.1 f)).length)) =
        arc ((_root_.StringNet.walk M (base.1 f)).get j) t
  /-- The open 2-cells miss the points and the edges. -/
  cell_notMem : ∀ f, ∀ z ∈ openUnitSquare,
    cell f z ∉ range point ∪ ⋃ d, arc d '' Icc (0 : ℝ) 1
  /-- Two open 2-cells do not meet. -/
  cell_disjoint : ∀ f f', f ≠ f' → ∀ z ∈ openUnitSquare, ∀ z' ∈ openUnitSquare,
    cell f z ≠ cell f' z'
  /-- The cells cover the surface. -/
  cover : ∀ x, x ∈ range point ∪ (⋃ d, arc d '' Icc (0 : ℝ) 1) ∪ ⋃ f, cell f '' openUnitSquare

namespace CellDecomposition

variable {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The union of the vertices and the edges. -/
def skeleton (Δ : CellDecomposition σ M base) : Set S :=
  range Δ.point ∪ ⋃ d, Δ.arc d '' Icc (0 : ℝ) 1

end CellDecomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The coloured graph `G` on the surface without the vertices of the cell decomposition `Δ` is
the dual graph of `Δ` with the object `X e` across every edge `e` and the morphism `ψ f` in every
face `f`. It has one vertex inside every 2-cell and one edge for every edge of `Δ`, which meets
`Δ` once, crossing that edge from the left to the right of its positive dart; the half-edges at
the vertex in a face are those across its sides, in counterclockwise order from the first side.

See more: kirillov-string-net-turaev-viro p.11
Convention: the colour `X e` goes with the dual edge directed from the left to the right of the positive dart of `e`, as in the state space, where the sides of a face that are positive darts carry the colour and the others the dual. -/
def IsDualGraph (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)
    (G : ColouredGraph C σ (range Δ.point)ᶜ) : Prop :=
  ∃ (vf : F ≃ Fin G.numVertices) (ve : E ≃ Fin G.numEdges),
    (∀ f, G.vertex (vf f) ∈ Δ.cell f '' openUnitSquare) ∧
    (∀ e, G.colour (ve e) = X e) ∧
    (∀ d, o.1 d = true → ∃ (h : ℂ → S) (φ χ : ℝ → ℝ), IsEmbeddedDisc σ (range Δ.point)ᶜ h ∧
      StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      StrictMonoOn χ (Icc 0 1) ∧ ContinuousOn χ (Icc 0 1) ∧ MapsTo χ (Icc 0 1) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Δ.arc d (φ u) = h ⟨u, 1 / 2⟩ ∧
        G.edge (ve (M.edge d)) (χ u) = h ⟨1 / 2, 1 - u⟩) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G.edge (ve (M.edge d)) t ∈ Δ.skeleton ↔ t = χ (1 / 2)) ∧
    ∀ f, G.halfEdges (vf f) =
        (_root_.StringNet.walk M (base.1 f)).map (fun d => (ve (M.edge d), o.1 d)) ∧
      ∃ h : lineObj (G.ends (vf f)) = _root_.StringNet.boundaryWord M o base.1 X f,
        G.vertexColour (vf f) ≫ eqToHom h = ψ f

end BordismPresentation.StringNet

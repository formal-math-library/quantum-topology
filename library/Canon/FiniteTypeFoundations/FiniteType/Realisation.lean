/-
Topological realisations of Jacobi diagrams in cobordisms, and the Y-graphs they split into.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Clasper.GraphRealisation
import Canon.Jacobi.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Topological realisations of Jacobi diagrams

A Jacobi diagram without struts with legs coloured by the top and the bottom handles is realised
in a cobordism by a graph clasper: an oriented thickening of the diagram whose annuli at the legs
are pushed off the framed meridians of the bottom handles and the framed parallels of the top
handles. Fission turns that clasper into one Y-graph for each trivalent vertex, with a pair of
Hopf-linked leaves for each edge between vertices.

## Main definitions

* `FiniteTypeFoundations.colourCurve`: the curve on the boundary that a colour stands for.
* `FiniteTypeFoundations.IsTopologicalRealisation D col P C`: the graph clasper `C` is a topological
  realisation of the diagram `D`.
* `FiniteTypeFoundations.IsRealisation D col P S`: the Y-graphs `S` realise the diagram `D`; they
  are what fission makes of a topological realisation.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f n m : ℕ}

/-- The closed curve on the boundary of a cobordism from `F_g` to `F_f` that a colour stands for:
for the top colour `j⁺` the parallel `β_j` of the handle `j` of the top surface, for the bottom
colour `j⁻` the meridian `α_j` of the handle `j` of the bottom surface, once round as the
parameter runs over `2π`. It is framed by the surface. These curves are disjoint simple closed
curves with the homology classes of `β_j` in the top and `α_j` in the bottom surface, by
`FiniteTypeFoundations.exists_circles_colourCurve`. Joined to the base point by a path they are
homotopic to the based loops `betaLoop` and `alphaLoop`:
`FiniteTypeFoundations.exists_homotopic_colourCurve`.

See more: chm-functorial-lmo-invariant p.41 ; chm-functorial-lmo-invariant p.8
Convention: the free curves of the classes `α_j`, `β_j`, with `α_j · β_j = 1`, on the model surface, before the parametrisation of the boundary is applied. -/
def colourCurve : Fin g ⊕ Fin f → ℝ → modelSurface g f
  | .inl j, t => modelTop g f ⟨parallelPoint j t, parallelPoint_mem j t⟩
  | .inr j, t => modelBottom g f ⟨meridianPoint j t, meridianPoint_mem j t⟩

/-- The leaf with the star chart `χ` of the interior piece `P` is a **push-off** into the interior
of the boundary curve `γ`: in the collar `c` it lies in the level `d`, its core over `γ`, and the
band between its core and its parallel stays in that level, so that it has the framing of the
surface. The core runs as the boundary of the surface does inside the annulus, clockwise. -/
def IsPushOff {M : Cobordism g f} (P : Cobordism.InteriorPiece M)
    (c : modelSurface g f × ℝ → M.carrier) (d : ℝ) (γ : ℝ → modelSurface g f)
    (χ : ℝ × ℂ → P.space.carrier) : Prop :=
  ∀ t : ℝ, P.map (χ (0, Complex.exp (-(t * Complex.I)))) = c (γ t, d) ∧
    ∀ r ∈ Icc (1 : ℝ) (3 / 2),
      P.map (χ (0, (r : ℂ) * Complex.exp (-(t * Complex.I)))) ∈ c '' (univ ×ˢ {d})

/-- The place for an end of an edge in a graph clasper of the shape of a diagram that belongs to a
half-edge: the half-edge `i` at a vertex has the slot `i` of its node, a leg has its leaf. -/
def halfEdgePlace {nl nd nn : ℕ} (node : Fin n → Fin nn) (leaf : Fin m → Fin nl) :
    Jacobi.HalfEdge (Fin n) (Fin m) → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  Sum.elim (fun a => Sum.inr (Sum.inr (node a.1, a.2))) fun l => Sum.inl (leaf l)

/-- The atlas `(ends, χ)` of the graph clasper `C` shows it as an oriented thickening of the diagram
`D` without struts, with its annuli along the curves of the colours `col`.

* `C` has the node `node v` for each vertex `v`, a leaf for each leg, and for each edge of `D` an
  edge between the places of its two halves; the slots of a node follow each other counterclockwise
  as the half-edges of its vertex do. The star charts have no twists, so they orient the surface.
* There is a collar `c` of the boundary, extending the parametrisation, in which the leaf of a leg
  `l` is a push-off of the framed curve of the colour of `l`, at a depth `d l` of its own. The core
  of an annulus is oriented as the circle of the boundary of the surface that lies in it. -/
def IsRealisationAtlas {M : Cobordism g f} (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (P : Cobordism.InteriorPiece M)
    (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (node : Fin n ≃ Fin C.numNodes)
    (ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool)
    (χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier) : Prop :=
  D.LegsOnVertices ∧ C.numDiskLeaves = 0 ∧
  Clasper.IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false) χ ∧
  ∃ (leaf : Fin m ≃ Fin C.numLeaves) (c : modelSurface g f × ℝ → M.carrier) (d : Fin m → ℝ),
    (∀ x, (ends (halfEdgePlace node leaf x)).1 = (ends (halfEdgePlace node leaf (D.pair x))).1) ∧
    IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c) ∧ (∀ x, c (x, 0) = M.param x) ∧
    Function.Injective d ∧ (∀ l, d l ∈ Ioo (0 : ℝ) 1) ∧
    ∀ l, IsPushOff P c (d l) (colourCurve (col l)) (χ (Sum.inl (leaf l)))

/-- The graph clasper `C` in the interior piece `P` of the cobordism `M` is a **topological
realisation** `C(D)` of the diagram `D` without struts, with legs coloured by `col`: the oriented
thickening of `D`, a disc for each vertex, an annulus for each leg and a band for each edge,
embedded in `M` so that the annuli are push-offs of the framed curves of the colours. Every diagram
without struts has a topological realisation in every cobordism
(`FiniteTypeFoundations.exists_isTopologicalRealisation`), and the surgery map of the source may be
computed from any one of them (`FurtherTheorems.LMOFunctor.isSurgeryMap_iff_exists_realisation`).

See more: chm-functorial-lmo-invariant p.41 -/
def IsTopologicalRealisation {M : Cobordism g f} (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (P : Cobordism.InteriorPiece M)
    (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)) : Prop :=
  ∃ node ends χ, IsRealisationAtlas D col P C node ends χ

/-- The band that fission cuts, in the model `ℝ³`: a strip of half-width `4` around the first axis,
in the plane `z = 0` up to `x = 0` and in the plane `y = 0` from `x = 1` on, with a quarter turn in
between. -/
def fissionBand : Set Space :=
  {p | ∃ u ∈ Icc (-4 : ℝ) 4, p 1 = u * Real.cos (Real.pi / 2 * Real.smoothTransition (p 0)) ∧
    p 2 = -(u * Real.sin (Real.pi / 2 * Real.smoothTransition (p 0)))}

/-- The place in the model `ℝ³` of the new leaf at the end `b` of the band, with what is left of
the band: an annulus around a circle of the standard Hopf link, in the plane `z = 0` for the first
end and in the plane `y = 0` for the second, and the end of the band on which it hangs. -/
def fissionLoop (b : Bool) : Set Space :=
  {p | ∃ r ∈ Ioo (1 / 2 : ℝ) (3 / 2), ∃ t, p = Clasper.hopfCircle b r t} ∪
    {p ∈ fissionBand | if b then 2 ≤ p 0 else p 0 ≤ -1}

/-- The Y-graphs `S` are the family `Y(C)` into which **fission** splits the graph clasper `C` with
the atlas `(ends, twist, χ)`, whose leaves are all annuli.  If `C` realises a diagram, its bracket
and that of the Y-graphs agree up to a sign modulo the next term of the Y-filtration:
`FiniteTypeFoundations.IsFissionFamily.sub_smul_mem_yFiltration`.  Every graph clasper whose leaves
are annuli, no two of them at one edge, has such a family:
`FurtherTheory.ClasperFission.exists_isFissionFamily`.

Convention: both signs are the source's reversed: the two leaves that replace an edge link `1`, the clasps by which surgery is defined `-1`; fission keeps surgery exactly if the two are opposite. Leaves are counterclockwise in the charts.

* They are disjoint, and `S v` has the node `node v` of `C`, with the same chart. If an edge joins
  the slot `i` of this node to a leaf of `C`, then `S v` has this leaf at the slot `i`, and the same
  twist in the edge.
* An edge `e` that joins two nodes is cut in a ball `φ e` away from `γ`, an oriented embedding of
  `ℝ³`. There `C` is the band `fissionBand` of `e`, and the Y-graphs lie in the two flat pieces
  `fissionLoop`, one at each end of the band. The new leaves at the two ends of `e` have the circles
  of the standard Hopf link as their cores, and framing zero. The twist of `e` stays at its second
  end.
* The balls of different edges are disjoint, and outside them `C` and the Y-graphs have the same
  surface.

The new leaves have linking number `1` and the clasps `Clasper.stdTube` by which surgery is defined
have `-1`. With these opposite signs surgery on the two new leaves links what hangs at the two ends
of the edge in the same way as surgery along `C` does.

See more: chm-functorial-lmo-invariant p.39 ; ggp-calculus-clovers-finite p.8 -/
def IsFissionFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
    (C : Clasper.GraphClasper o γ) (node : Fin n ≃ Fin C.numNodes)
    (ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool)
    (twist : Fin C.numEdges → Bool)
    (χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M)
    (S : Fin n → Clasper.GraphClasper o γ) : Prop :=
  C.numDiskLeaves = 0 ∧
  Clasper.IsAtlas o γ C.leaf C.diskLeaf C.node C.edge ends twist χ ∧
  (∀ v, (S v).IsYGraph) ∧ Pairwise (fun v w => Disjoint (S v).carrier (S w).carrier) ∧
  ∃ (ends' : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool) (twist' : ∀ v, Fin (S v).numEdges → Bool)
    (ψ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M)
    (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves) (φ : Fin C.numEdges → Space → M),
    let A : Set (Fin C.numEdges) := {e | ∀ b, ∃ x, ends (Sum.inr (Sum.inr x)) = (e, b)}
    (∀ v, Clasper.IsAtlas o γ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends' v) (twist' v)
      (ψ v)) ∧
    (∀ v i u, (ends' v (Sum.inl (leafAt v i))).1 = (ends' v (Sum.inr (Sum.inr (u, i)))).1) ∧
    (∀ v u, EqOn (ψ v (Sum.inr (Sum.inr u))) (χ (Sum.inr (Sum.inr (node v)))) Clasper.stdDisc) ∧
    (∀ v i l, (ends (Sum.inr (Sum.inr (node v, i)))).1 = (ends (Sum.inl l)).1 →
      EqOn (ψ v (Sum.inl (leafAt v i))) (χ (Sum.inl l)) Clasper.stdAnnulus ∧
        twist' v (ends' v (Sum.inl (leafAt v i))).1 = twist (ends (Sum.inl l)).1) ∧
    A.PairwiseDisjoint (fun e => range (φ e)) ∧
    C.carrier \ ⋃ e ∈ A, range (φ e) = (⋃ v, (S v).carrier) \ ⋃ e ∈ A, range (φ e) ∧
    ∀ e ∈ A, IsLocalDiffeomorph (𝓡 3) I ∞ (φ e) ∧ Function.Injective (φ e) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (φ e) ∧ Disjoint (range (φ e)) γ ∧
      C.carrier ∩ range (φ e) = φ e '' fissionBand ∧ φ e '' fissionBand ⊆ C.edge e ∧
      (⋃ v, (S v).carrier) ∩ range (φ e) ⊆ ⋃ b, φ e '' fissionLoop b ∧
      ∀ v i b, ends (Sum.inr (Sum.inr (node v, i))) = (e, b) →
        twist' v (ends' v (Sum.inl (leafAt v i))).1 = (b && twist e) ∧
        (S v).leaf (leafAt v i) ⊆ range (φ e) ∧
        ∀ t : ℝ, ψ v (Sum.inl (leafAt v i)) (0, Complex.exp (t * Complex.I)) =
            φ e (Clasper.hopfCircle b 1 t) ∧
          ψ v (Sum.inl (leafAt v i)) (0, (3 / 2 : ℝ) * Complex.exp (t * Complex.I)) =
            φ e (Clasper.hopfCircle b (11 / 10) t)

/-- The Y-graphs `S` in the interior piece `P` of the cobordism `M` are a **realisation by
Y-graphs** of the diagram `D` without struts, with legs coloured by `col`: the disjoint union
`Y(C(D))` into which fission splits a topological realisation `C(D)` of `D`, and by which surgery
along `C(D)` is defined. The Y-graph `S v` has the node of the vertex `v`. Every diagram without
struts has such a realisation in every cobordism (`FiniteTypeFoundations.exists_isRealisation`).

The bracket of `C(D)` and that of the Y-graphs agree up to a sign for each vertex and each
component, modulo the next term of the Y-filtration
(`FurtherTheorems.LMOFunctor.IsClasperBracket.sub_smul_mem_yFiltration`).

See more: chm-functorial-lmo-invariant p.42 ; chm-functorial-lmo-invariant p.39 ; chm-functorial-lmo-invariant p.41 ; ggp-calculus-clovers-finite p.8
Convention: the Y-graphs `Y(C(D))` by which surgery along the graph clasper `C(D)` of the source (`IsTopologicalRealisation`) is defined; their bracket is `(-1) ^ (n - c)` times that of `C(D)`, as there, for `c` components; leaves at an edge link `1`, there `-1`, and the clasps of surgery are opposite too. -/
def IsRealisation {M : Cobordism g f} (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (P : Cobordism.InteriorPiece M)
    (S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)) : Prop :=
  ∃ (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (node : Fin n ≃ Fin C.numNodes)
    (ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool)
    (χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier),
    IsRealisationAtlas D col P C node ends χ ∧ IsFissionFamily C node ends (fun _ => false) χ S

end FiniteTypeFoundations

end

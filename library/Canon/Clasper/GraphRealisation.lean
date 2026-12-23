/-
Realisations of trivalent graphs by families of Y-graphs with Hopf-linked leaves.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.FiniteType
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Realisations of trivalent graphs

A trivalent graph with a cyclic order of the half-edges at each vertex is realised in an oriented
three-manifold by disjoint Y-graphs, one for each vertex, with coherently oriented surfaces: the
leaves stand for the half-edges, in the cyclic order around the oriented disc, they have framing
zero, and the two leaves of an edge form a Hopf link inside a ball that meets nothing else.
These are the families of Y-graphs whose alternating sums detect the value of a universal finite
type invariant on the graph.

## Main definitions

* `Clasper.hopfCircle b r`: the two circles of the standard Hopf link, and their parallels.
* `Clasper.hopfStub b`: the half planes in which the two bands leave the ball of a Hopf link.
* `Clasper.IsGraphRealisation D S`: the family `S` of Y-graphs realises the graph `D`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Clasper

/-- The circles of radius `r` that carry the standard Hopf link of `ℝ³` and its parallels: for
`false` the circle around the origin in the plane `z = 0`, counterclockwise, and for `true` the
circle around `(1, 0, 0)` in the plane `y = 0`, in the sense that gives the two circles of radius
`1` linking number `+1`. -/
def hopfCircle (b : Bool) (r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (if b then ![1 + r * Real.cos t, 0, -(r * Real.sin t)]
    else ![r * Real.cos t, r * Real.sin t, 0])

/-- The open half plane in which the band of a leaf runs through the ball of the standard Hopf
link: for `false` the half `0 < y` of the plane `z = 0` of its circle, for `true` the half `z < 0`
of the plane `y = 0`.  The two half planes are disjoint, and a flat band in one of them neither
threads the other circle nor is knotted or clasped with the other band. -/
def hopfStub (b : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  if b then {p | p 1 = 0 ∧ p 2 < 0} else {p | 0 < p 1 ∧ p 2 = 0}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {m : ℕ}

/-- The family `S` of Y-graphs in the oriented three-manifold `(M, o)` is a **realisation** of the
trivalent graph `D` with vertices `Fin m` and its cyclic orders at the vertices:

* the Y-graphs are pairwise disjoint, and each has an atlas of star charts without twists, which
  orients its surface;
* the three leaves of the Y-graph of `v` correspond to the slots `(v, i)`, the band at slot `i`
  of its node going to the leaf of `(v, i)`; the slots follow each other counterclockwise on the
  oriented disc;
* for every edge of `D` there is a ball, an orientation-preserving embedding of `ℝ³`, that
  contains the two leaves of its halves, meets no other part of the Y-graphs but stubs of the
  bands of these two leaves, and in which the two cores, oriented by the surface, are the standard
  Hopf link of linking number `+1` and their parallels on the leaves are the flat parallels of its
  circles, so that each leaf has framing zero; the stubs are flat, each in the half plane
  `Clasper.hopfStub` of its circle, as when the link is inserted in the edge; the balls of
  different edges are disjoint.

See more: ohtsuki-problems-invariants p.60
Convention: leaves are oriented by the oriented surface, counterclockwise in their star charts, and the two leaves of an edge link `+1`; the parametrisations of the cores are absorbed in the embedding of the ball, and that the link is inserted in the edge is expressed by flat stubs of the two bands in the half planes `hopfStub`. -/
def IsGraphRealisation (D : Jacobi.Diagram (Fin m) Empty)
    (S : Fin m → GraphClasper o (∅ : Set M)) : Prop :=
  (∀ v, (S v).IsYGraph) ∧ Pairwise (fun v w => Disjoint (S v).carrier (S w).carrier) ∧
  ∃ (ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool)
    (χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M)
    (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves)
    (φ : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3) → M),
    (∀ v, IsAtlas o ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v) (fun _ => false)
      (χ v)) ∧
    (∀ v, Function.Bijective (leafAt v)) ∧
    (∀ v i n, (ends v (Sum.inl (leafAt v i))).1 = (ends v (Sum.inr (Sum.inr (n, i)))).1) ∧
    Set.Pairwise (D.tailSlots : Set (Fin m × Fin 3))
      (fun h h' => Disjoint (range (φ h)) (range (φ h'))) ∧
    ∀ h ∈ D.tailSlots,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ h) ∧ Function.Injective (φ h) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (φ h) ∧
      (∀ a ∈ ({h, D.slotPair h} : Set (Fin m × Fin 3)),
        (S a.1).leaf (leafAt a.1 a.2) ⊆ range (φ h)) ∧
      (∀ w, (S w).carrier ∩ range (φ h) ⊆
        ⋃ a ∈ {a : Fin m × Fin 3 | a = h ∨ a = D.slotPair h}, ⋃ (_ : a.1 = w),
          (S a.1).leaf (leafAt a.1 a.2) ∪
            (S a.1).edge (ends a.1 (Sum.inl (leafAt a.1 a.2))).1) ∧
      ((S h.1).edge (ends h.1 (Sum.inl (leafAt h.1 h.2))).1 ∩ range (φ h) ⊆
        φ h '' hopfStub false) ∧
      ((S (D.slotPair h).1).edge
          (ends (D.slotPair h).1
            (Sum.inl (leafAt (D.slotPair h).1 (D.slotPair h).2))).1 ∩ range (φ h) ⊆
        φ h '' hopfStub true) ∧
      ∀ t : ℝ,
        χ h.1 (Sum.inl (leafAt h.1 h.2)) (0, Complex.exp (t * Complex.I)) =
          φ h (hopfCircle false 1 t) ∧
        χ h.1 (Sum.inl (leafAt h.1 h.2)) (0, (3 / 2 : ℝ) * Complex.exp (t * Complex.I)) =
          φ h (hopfCircle false (11 / 10) t) ∧
        χ (D.slotPair h).1 (Sum.inl (leafAt (D.slotPair h).1 (D.slotPair h).2))
            (0, Complex.exp (t * Complex.I)) =
          φ h (hopfCircle true 1 t) ∧
        χ (D.slotPair h).1 (Sum.inl (leafAt (D.slotPair h).1 (D.slotPair h).2))
            (0, (3 / 2 : ℝ) * Complex.exp (t * Complex.I)) =
          φ h (hopfCircle true (11 / 10) t)

end Clasper

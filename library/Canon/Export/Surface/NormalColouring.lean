import Canon.Surface.IdealTriangulation
import Canon.Skein.HomotopicMulticurves
import Mathlib.Data.Set.Card
import Mathlib.Topology.Sets.Opens

/-!
# Normal colourings of diagrams on a triangulated marked surface

A diagram on a marked surface has its arcs ending at marked points, which are the missing vertices
of an ideal triangulation.  To count its crossings with the edges it is first shifted: each end is
slid along the boundary into the boundary edge just before its marked point, against the sense of
the boundary.  A shifted diagram can then be put in normal position, where it cuts every triangle
in arcs between different sides; the colouring of a diagram in normal position is the vector of the
numbers of its points on the edges.

## Main definitions

* `Export.IsTriangleNormal`: a set cuts every triangle in disjoint arcs between different sides.
* `Export.IsBoundaryShift`: curves in the punctured surface are a shift of a diagram.
* `Export.IsNormalColouring`: the numbers of points on the edges of a diagram in normal
  position.
-/

noncomputable section

open scoped Topology
open Set

namespace Export

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The subset `X` of a surface with an ideal triangulation is in **normal position with respect to
the triangles**: it cuts every triangle in finitely many disjoint simple arcs, each running
through the open triangle from a point of one side to a point of a different side.  So no piece
returns to the side it left and none is a closed curve inside a triangle.

See more: le-triangular p.29
Convention: the condition is read on the triangles before their sides are glued; the arcs are topological; this is normal position by corner arcs, which allows arcs with ends on the boundary, and no minimality of intersection numbers is asked. -/
def IsTriangleNormal (Δ : Surface.IdealTriangulation S F E) (X : Set S) : Prop :=
  ∀ f, ∃ (n : ℕ) (γ : Fin n → unitInterval → Surface.idealTriangle),
    (∀ i, Continuous (γ i) ∧ Function.Injective (γ i) ∧
      (∀ t, t ≠ 0 → t ≠ 1 → ∀ j, 0 < (γ i t : Fin 3 → ℝ) j) ∧
      ∃ k l : Fin 3, k ≠ l ∧ (γ i 0 : Fin 3 → ℝ) (k + 2) = 0 ∧
        (γ i 1 : Fin 3 → ℝ) (l + 2) = 0) ∧
    Pairwise (Function.onFun Disjoint fun i => range (γ i)) ∧
    Δ.faceMap f ⁻¹' X = ⋃ i, range (γ i)

/-- The path `w`, near its parameter `0`, is a **tail** at the marked point `w 0`: on `(0, 1/3]`
it runs along one boundary side of the triangulation, towards the head of this side as the
parameter tends to `0`. -/
def IsBoundaryTail {U : TopologicalSpace.Opens S} (Δ : Surface.IdealTriangulation U F E)
    (w : ℝ → S) : Prop :=
  ∃ (f : F) (k : Fin 3) (s : ℝ → ℝ), Δ.IsBoundaryEdge (Δ.side f k) ∧
    Filter.Tendsto s (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ Ioc (0 : ℝ) (1 / 3), ∃ u : U, (u : S) = w t ∧ Δ.IsSidePoint f k (s t) u

/-- The curves `y i` of the punctured surface are a **shift off the marked points** of the diagram
with the curves `x i`, a loop of period one when `loop i` and otherwise an arc on `[0, 1]` whose
ends are marked: the `y i` are pairwise disjoint simple curves; a loop is freely homotopic to the
loop that it shifts; an arc, prolonged at both ends along boundary sides to the marked points, is
homotopic to the arc that it shifts, the ends staying fixed and the open arc staying off the
marked points.  The boundary side used at a marked point is the one whose head is this point, the
sides of every triangle running counterclockwise: the edge before the point against the sense of
the boundary, reached by turning anticlockwise about that point.  For a single arc this is the
elementary lamination of the arc.  Only diagrams are compared: heights over the surface and states
play no part, and the slide of whole tangles, with their heights and with the state `+` at every
end, is `Export.IsShiftedLift`.

See more: le-yu-quantum-traces-sl p.67
See more: le-triangular p.28
See more: msw-bases-cluster-algebras p.12
Convention: surface = open set `U`; `Uᶜ` marked, on the boundary (no punctures); disjoint curves at once, up to homotopy; sources differ on the sense (Lê: along the boundary; Lê–Yu: left turns): here anticlockwise about each end, counterclockwise along a boundary circle seen as a hole, by the faces. -/
def IsBoundaryShift {U : TopologicalSpace.Opens S} (Δ : Surface.IdealTriangulation U F E) {n : ℕ}
    (loop : Fin n → Bool) (x : Fin n → ℝ → S) (y : Fin n → ℝ → U) : Prop :=
  (∀ i, loop i = false → x i 0 ∉ U ∧ x i 1 ∉ U) ∧
  (∀ i, ContinuousOn (y i) (Skein.HomotopicMulticurves.MarkedCurve.domain (loop i))) ∧
  (∀ i, ∀ s ∈ Skein.HomotopicMulticurves.MarkedCurve.domain (loop i),
    ∀ i', ∀ t ∈ Skein.HomotopicMulticurves.MarkedCurve.domain (loop i'), y i s = y i' t →
      i = i' ∧ (s = t ∨ loop i = true ∧ ∃ z : ℤ, t = s + z)) ∧
  (∀ i, loop i = true → ∃ H : ℝ × ℝ → U, ContinuousOn H (Icc 0 1 ×ˢ univ) ∧
    ∀ t, (H (0, t) : S) = x i t ∧ H (1, t) = y i t ∧
      ∀ s ∈ Icc (0 : ℝ) 1, H (s, t + 1) = H (s, t)) ∧
  ∀ i, loop i = false → ∃ (w : ℝ → S) (H : ℝ × ℝ → S),
    (∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), w t = y i (3 * t - 1)) ∧
    IsBoundaryTail Δ w ∧ IsBoundaryTail Δ (fun t => w (1 - t)) ∧
    ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = x i t ∧ H (1, t) = w t) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = x i 0 ∧ H (s, 1) = x i 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ U

/-- The numbers `c e` are the **normal colouring** of the diagram with the curves `y i` in a
triangulated surface, say a diagram shifted off the marked points: the union of the curves is in
normal position with respect to the triangles and meets the edge `e` in `c e` points.  Ends of arcs
count, so a boundary edge gets the number of ends on it.

See more: le-triangular p.29
See more: le-yu-quantum-traces-sl p.67
Convention: the vector k_D of a diagram D in normal position, as the graph of a function on such diagrams: none is attached to others; D enters as the union of its curves, which normal position makes a topological simple diagram; for a diagram with ends at marked points D is a shift of it. -/
def IsNormalColouring (Δ : Surface.IdealTriangulation S F E) {n : ℕ} (loop : Fin n → Bool)
    (y : Fin n → ℝ → S) (c : E → ℕ) : Prop :=
  IsTriangleNormal Δ (⋃ i, y i '' Skein.HomotopicMulticurves.MarkedCurve.domain (loop i)) ∧
    ∀ e, ((⋃ i, y i '' Skein.HomotopicMulticurves.MarkedCurve.domain (loop i)) ∩
      Δ.edgeSet e).ncard = c e

end Export

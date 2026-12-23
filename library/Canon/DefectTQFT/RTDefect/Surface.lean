/-
Defect surfaces and defect bordisms with anomaly data.
-/
import Canon.Bordism.Extended
import Canon.DefectTQFT.Bord.Bordism
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.EulerStructure.Canonical

/-!
# Defect surfaces and bordisms with anomaly data

A theory with a gluing anomaly reads more than the class of a decorated piecewise linear
bordism: the surfaces carry Lagrangian subspaces and the bordisms integer weights.  Here a
defect surface is an extended surface triangulated by a decorated complex, and a defect
cobordism is an extended bordism triangulated by a decorated bordism.

## Main definitions

* `DefectTQFT.RTDefect.IsRealisation P T v o`: a complex triangulates an oriented manifold.
* `DefectTQFT.RTDefect.DefectSurface D`: defect surfaces with a Lagrangian subspace.
* `DefectTQFT.RTDefect.DefectCobordism S S'`: defect cobordisms with a weight.
-/

open scoped Manifold ContDiff
open BordismB Module

noncomputable section

universe u

namespace DefectTQFT.RTDefect

/-- The complex `P`, its vertices named by `v`, is triangulated in the oriented manifold
`(X, o)` by the `C¹` triangulation `T`: the simplices correspond, and the sign that `P` gives to a
simplex of maximal dimension is its sign for `o`. -/
def IsRealisation {n c : ℕ} {L : Fin (n + 1) → Type u} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] (P : StratifiedComplex L c)
    (T : TriangulationB X) (v : Fin T.numVertices → ℕ) (o : Manifold.Orientation I X) (d : ℕ) :
    Prop :=
  TriangulationB.IsOfClass I 1 T ∧ Function.Injective v ∧
    (∀ s, s ∈ T.faces ↔ s.image v ∈ P.faces) ∧
    (∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v) ∧
    ∀ a : Fin (d + 1) → Fin T.numVertices, StrictMono (v ∘ a) →
      Finset.univ.image a ∈ T.faces →
        HasSimplexSign T o a (P.orient (Finset.univ.image (v ∘ a)))

variable {D : DefectData.{u} 3}

/-- A defect surface with anomaly data: an extended surface, that is a closed oriented surface
with a Lagrangian subspace, and a `C¹` triangulation of it by a decorated complex, the objects of
the defect bordism category for the data `D`.

See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: strata are subcomplexes of the triangulation, whose sign on a triangle is its sign in the surface; the Lagrangian subspace is in cohomology, as in `BordismB.ExtendedSurface`. -/
structure DefectSurface (D : DefectData.{u} 3) extends ExtendedSurface where
  /-- The decorated complex. -/
  shape : DefectObj D
  /-- The triangulation of the surface. -/
  triangulation : TriangulationB toExtendedSurface.surface.carrier
  /-- The names of its vertices in the complex. -/
  vertex : Fin triangulation.numVertices → ℕ
  /-- The complex triangulates the oriented surface. -/
  isRealisation : IsRealisation shape.complex triangulation vertex
    toExtendedSurface.surface.orientation 2

/-- A defect cobordism with anomaly data: an extended bordism, that is a compact oriented
3-manifold with collared ends and an integer weight, and a `C¹` triangulation of it by a
decorated bordism which on the two ends is the triangulation of the defect surfaces.

See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: strata are subcomplexes of the triangulation; representatives of morphisms, compared through their classes and weights. -/
structure DefectCobordism (S S' : DefectSurface D) extends
    ExtendedBordismB S.toExtendedSurface S'.toExtendedSurface where
  /-- The decorated bordism. -/
  shape : DefectBordism S.shape S'.shape
  /-- The triangulation of the manifold. -/
  triangulation : TriangulationB toExtendedBordismB.toBordismB.carrier
  /-- The names of its vertices in the complex. -/
  vertex : Fin triangulation.numVertices → ℕ
  /-- The complex triangulates the oriented manifold. -/
  isRealisation : IsRealisation shape.complex triangulation vertex
    toExtendedBordismB.toBordismB.orientation 3
  /-- On the incoming end it is the triangulation of the incoming surface. -/
  in_compat : ∀ (y : ↥(⋃ s ∈ S.triangulation.faces, AbstractSimplicialComplex.closedFace s))
    (z : ↥(⋃ s ∈ triangulation.faces, AbstractSimplicialComplex.closedFace s)),
    (∀ i j, vertex j = shape.inMap (S.vertex i) →
      (z : Fin triangulation.numVertices → ℝ) j = (y : Fin S.triangulation.numVertices → ℝ) i) →
    triangulation.toHomeomorph z =
      toExtendedBordismB.toBordismB.inEnd (S.triangulation.toHomeomorph y)
  /-- On the outgoing end it is the triangulation of the outgoing surface. -/
  out_compat : ∀ (y : ↥(⋃ s ∈ S'.triangulation.faces, AbstractSimplicialComplex.closedFace s))
    (z : ↥(⋃ s ∈ triangulation.faces, AbstractSimplicialComplex.closedFace s)),
    (∀ i j, vertex j = shape.outMap (S'.vertex i) →
      (z : Fin triangulation.numVertices → ℝ) j = (y : Fin S'.triangulation.numVertices → ℝ) i) →
    triangulation.toHomeomorph z =
      toExtendedBordismB.toBordismB.outEnd (S'.triangulation.toHomeomorph y)

end DefectTQFT.RTDefect

end

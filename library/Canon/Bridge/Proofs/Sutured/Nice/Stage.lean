/-
The stages of the algorithm for nice surface diagrams.
-/
import Canon.Bridge.Proofs.Sutured.Nice.DartSquares
import Canon.Bridge.Proofs.Sutured.Nice.Walk
import Canon.Lemmas.Sutured.Decomposition.NicePicture
import Canon.Lemmas.Sutured.Decomposition.Adapted

/-!
# Stages of the algorithm

The algorithm moves the circles of a surface diagram and keeps everything else.  What is kept is a
frame: a closed surface with an open part for the surface of the diagrams, the edges completed to
circles outside it, one fixed point on each of two such circles and the region.  A stage is a
diagram on the open part, adapted to a region with these edges, whose circles cross the completed
edges transversally.  Its corners and completed edges give a map with fixed lines.

## Main definitions

* `Sutured.Nice.Frame`, `Sutured.Nice.Stage`.
* `Sutured.Nice.Stage.marked`: the regions that leave the surface are marked.
* `Sutured.Nice.Stage.lineMap`: the map with fixed lines of a stage.
* `Sutured.Nice.Stage.IsPolygonal`: circles are crossed and the other regions are discs.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- What the algorithm keeps: a closed surface, the part in it that is the surface of the
diagrams, the completed edges with their fixed points, and the region. -/
structure Frame (M : Type*) where
  /-- The closed surface. -/
  Closed : Type
  [topology : TopologicalSpace Closed]
  [chartedSpace : ChartedSpace ℂ Closed]
  [riemannSurface : RiemannSurface Closed]
  [compactSpace : CompactSpace Closed]
  [preconnectedSpace : PreconnectedSpace Closed]
  /-- The surface of the diagrams. -/
  surface : Set Closed
  /-- It is open. -/
  isOpen_surface : IsOpen surface
  /-- Where the points of that surface are in the manifold. -/
  embedding : Closed → M
  /-- The number of completed edges of each family. -/
  num : ℕ
  /-- The completed edges: `B` in the first family and `A` in the second. -/
  added : Bool → Fin num → Circle → Closed
  /-- They are smooth. -/
  contMDiff_added : ∀ c i,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => added c i (Circle.exp θ)
  /-- The fixed points. -/
  pad : Fin num → Closed
  /-- Each is on a completed edge of each family. -/
  pad_mem : ∀ c i, pad i ∈ range (added c i)
  /-- The fixed points are outside the surface. -/
  pad_notMem : ∀ i, pad i ∉ surface
  /-- Completed edges of the two families meet outside the surface only. -/
  crossing_notMem : ∀ i j, ∀ q ∈ range (added false i) ∩ range (added true j), q ∉ surface
  /-- The region, closed up. -/
  region : Set Closed
  /-- It is closed. -/
  isClosed_region : IsClosed region
  /-- It has no thin parts. -/
  subset_closure_interior : region ⊆ closure (interior region)
  /-- It is bounded by the completed edges. -/
  frontier_region : frontier region ⊆ ⋃ (c) (i), range (added c i)
  /-- The completed edges do not enter its interior. -/
  disjoint_interior : ∀ c i, Disjoint (interior region) (range (added c i))

/-- The topology of the closed surface. -/
instance (F : Frame M) : TopologicalSpace F.Closed := F.topology

/-- The charts of the closed surface. -/
instance (F : Frame M) : ChartedSpace ℂ F.Closed := F.chartedSpace

/-- The closed surface is a Riemann surface. -/
instance (F : Frame M) : RiemannSurface F.Closed := F.riemannSurface

/-- The closed surface is compact. -/
instance (F : Frame M) : CompactSpace F.Closed := F.compactSpace

/-- The closed surface is connected. -/
instance (F : Frame M) : PreconnectedSpace F.Closed := F.preconnectedSpace

/-- A diagram in a frame, adapted to the region for a decomposing surface with the property
`Q`. -/
structure Stage (F : Frame M) (Q : DecomposingSurface γ → Prop) where
  /-- The diagram. -/
  diagram : BalancedDiagram γ
  /-- The cut of its surface. -/
  cut : SurfaceCut diagram.Surface
  /-- The decomposing surface. -/
  decomposing : DecomposingSurface γ
  /-- The diagram is adapted to it. -/
  adapted : diagram.IsAdaptedTo cut decomposing
  /-- The decomposing surface has the property. -/
  keeps : Q decomposing
  /-- The surface of the diagram in the closed surface. -/
  inclusion : diagram.Surface → F.Closed
  /-- It is injective. -/
  injective : Function.Injective inclusion
  /-- It is a local biholomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω inclusion
  /-- It fills the part of the frame. -/
  range_inclusion : range inclusion = F.surface
  /-- The points are where the frame says. -/
  embedding_inclusion : ∀ p, F.embedding (inclusion p) = diagram.inclusion p
  /-- The region is that of the frame. -/
  closure_region : closure (inclusion '' cut.region) = F.region
  /-- The edges `A` are the completed ones in the surface. -/
  image_edgeA : inclusion '' cut.edgeA = F.surface ∩ ⋃ i, range (F.added true i)
  /-- The edges `B` are the completed ones in the surface. -/
  image_edgeB : inclusion '' cut.edgeB = F.surface ∩ ⋃ i, range (F.added false i)
  /-- The circles of the diagram and the completed edges. -/
  fine : FloerAnalysis.Cells.CurvePair F.Closed (diagram.size + F.num)
  /-- The first family starts with the lower circles. -/
  fine_lower : ∀ i t, fine.curve false (Fin.castAdd F.num i) t = inclusion (diagram.lower i t)
  /-- The second family starts with the upper circles. -/
  fine_upper : ∀ i t, fine.curve true (Fin.castAdd F.num i) t = inclusion (diagram.upper i t)
  /-- Both go on with the completed edges. -/
  fine_added : ∀ c i, fine.curve c (Fin.natAdd diagram.size i) = F.added c i

namespace Stage

variable {F : Frame M} {Q : DecomposingSurface γ → Prop} (s : Stage F Q)

/-- The regions whose closure leaves the surface. -/
def marked : Set F.Closed :=
  {q | q ∈ s.fine.off ∧ ¬ closure (s.fine.regionOf q) ⊆ F.surface}

/-- The crossing is on a completed edge of the family `c`. -/
def IsAdded (c : Bool) (p : s.fine.Crossing) : Prop :=
  s.diagram.size ≤ ((s.fine.frame p).index c : ℕ)

/-- The map with fixed lines: the completed edges are fixed. -/
def lineMap : LineMap where
  toMap := dartSquares s.fine.dartMap (s.fine.IsMarked s.marked) (s.fine.isMarked_next_iff s.marked)
  fixedA e := s.IsAdded false e.1
  fixedB e := s.IsAdded true e.1

/-- The map seen from the circles of the family `c`, which are its beta lines. -/
def lineMapOf : Bool → LineMap
  | true => s.lineMap
  | false => s.lineMap.swap

/-- Every circle is crossed, and a region with closure in the surface is a disc. -/
structure IsPolygonal : Prop where
  /-- Every circle is crossed. -/
  exists_crossing : ∀ c i, ∃ φ, s.fine.path c i φ ∈ s.fine.crossings
  /-- The regions away from the boundary are discs. -/
  disc : ∀ q ∈ s.fine.off, closure (s.fine.regionOf q) ⊆ F.surface →
    Nonempty (s.fine.regionOf q ≃ₜ Metric.ball (0 : ℂ) 1)

end Stage

end Sutured.Nice

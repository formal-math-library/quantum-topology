/-
Stable Reidemeister equivalence of link diagrams on compact oriented surfaces.
-/
import Canon.Lemmas.Checks.StableReidemeister.Embedding
import Canon.Lemmas.Skein.MarkedReidemeister.Basic
import Canon.Virtual.StableEquivalence

/-!
# Stable Reidemeister equivalence

Carter, Kamada and Saito consider pairs `(F, D)` of a compact oriented surface `F`, possibly with
boundary, and a link diagram `D` on it.  Two pairs are related when both surfaces can be embedded
in one compact oriented surface, preserving the orientations, in such a way that the images of the
diagrams differ by Reidemeister moves; the equivalence relation generated is stable Reidemeister
equivalence.

The library's `Virtual.SurfaceLink.OrientedStablyEquivalent` speaks of links in thickened surfaces
instead.  This file states the source's relation, on marked diagrams, and says when a pair
`(F, D)` is a diagram of a link in a thickened surface.  The other files of the folder prove that
the two relations are the same.

## Main definitions

* `Checks.StableReidemeister.CompactSurface`, `Checks.StableReidemeister.DiagramPair`: compact
  oriented surfaces, and link diagrams on them.
* `Checks.StableReidemeister.ReidemeisterRelated`: two diagrams on one surface are related by a
  finite sequence of isotopies and Reidemeister moves.
* `Checks.StableReidemeister.DiagramPair.Related`, `Checks.StableReidemeister.StablyEquivalent`:
  the source's relation on pairs, and the equivalence relation which it generates.
* `Checks.StableReidemeister.DiagramPair.IsDiagramOf`: a pair is a diagram of a link in a
  thickened closed surface.
-/

open Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

/-- A compact oriented smooth surface, possibly with boundary. -/
structure CompactSurface where
  /-- The points of the surface. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier

namespace CompactSurface

instance (F : CompactSurface) : TopologicalSpace F.carrier := F.topologicalSpace

instance (F : CompactSurface) : T2Space F.carrier := F.t2Space

instance (F : CompactSurface) : CompactSpace F.carrier := F.compactSpace

instance (F : CompactSurface) : ChartedSpace (EuclideanHalfSpace 2) F.carrier := F.chartedSpace

instance (F : CompactSurface) : IsManifold (𝓡∂ 2) ∞ F.carrier := F.isManifold

end CompactSurface

/-- A link diagram on a compact oriented surface: a marked diagram, the marked corners saying
which branch passes over. -/
structure DiagramPair where
  /-- The surface. -/
  surface : CompactSurface
  /-- The number of components of the diagram. -/
  n : ℕ
  /-- The diagram. -/
  diagram : MarkedDiagram (𝓡∂ 2) surface.carrier n

section Moves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- Two diagrams on one surface are related by a finite sequence of isotopies of the surface,
which keep the numbering and the directions of the components, and of Reidemeister moves, each of
them in either direction. -/
def ReidemeisterRelated : MarkedDiagram J F n → MarkedDiagram J F n → Prop :=
  Relation.ReflTransGen fun D D' =>
    D.OrientedIsotopic D' ∨ D.IsMove1 D' ∨ D.IsMove2 D' ∨ D.IsMove3 D'

/-- A chain of moves is a finite sequence of isotopies and Reidemeister moves. -/
theorem reidemeisterRelated_of_moveChain {D D' : MarkedDiagram J F n} (h : D.MoveChain D') :
    ReidemeisterRelated D D' := by
  induction h with
  | refl => exact .refl
  | isotopy _ h ih => exact ih.tail (.inl h)
  | move1 _ h ih => exact ih.tail (.inr (.inl h))
  | move2 _ h ih => exact ih.tail (.inr (.inr (.inl h.isMove2)))
  | move3 _ h ih => exact ih.tail (.inr (.inr (.inr h.isMove3)))

end Moves

namespace DiagramPair

/-- Two diagrams on compact oriented surfaces are related when there are orientation preserving
embeddings of both surfaces into one compact oriented surface which make the diagrams differ by
isotopies and Reidemeister moves, the components being matched in some way. -/
def Related (X Y : DiagramPair) : Prop :=
  ∃ (Z : CompactSurface) (f : X.surface.carrier → Z.carrier) (g : Y.surface.carrier → Z.carrier)
    (hf : IsOrientedEmbedding X.surface.orientation Z.orientation f)
    (hg : IsOrientedEmbedding Y.surface.orientation Z.orientation g) (e : Fin X.n ≃ Fin Y.n),
    ReidemeisterRelated (imageDiagram finrank_euclideanSpace_fin hf X.diagram)
      ((imageDiagram finrank_euclideanSpace_fin hg Y.diagram).reindex e)

/-- The diagram `X` is a **diagram of the link** `P` in a thickened closed oriented surface: an
orientation preserving embedding of the surface of `X` into the surface of `P` carries the
diagram to the projection of the link, the components being matched in some way, and at every
crossing the higher branch of the link passes over. -/
def IsDiagramOf (X : DiagramPair) (P : Virtual.SurfaceLink) : Prop :=
  ∃ (f : X.surface.carrier → P.S)
    (hf : IsOrientedEmbedding X.surface.orientation P.orientation f) (e : Fin X.n ≃ Fin P.n),
    (imageDiagram P.finrank_eq hf X.diagram).IsMarkedShadow P.thickenedOrientation Prod.fst
      fun i => P.link (e i)

end DiagramPair

/-- **Stable Reidemeister equivalence**: the equivalence relation generated by the relation of
two diagrams on compact oriented surfaces which differ by Reidemeister moves on a common larger
surface. -/
def StablyEquivalent : DiagramPair → DiagramPair → Prop := Relation.EqvGen DiagramPair.Related

end Checks.StableReidemeister

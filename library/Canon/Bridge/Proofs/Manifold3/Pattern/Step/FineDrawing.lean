/-
The fine pattern of a cut region drawn on the lifted surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.LiftedSheets
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOfSurface
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Rim

/-!
# The fine pattern on the lifted surfaces

The faces of the fine pattern of a lifted region are the vertices of three subdivisions of the
lifted triangulation, so the drawing of that draws them: onto what lies over the surface, locally
finitely, with the lifted rim in the drawn boundary edges.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.fineDrawing`.
* `Manifold3.Pattern.Cut.Triangulation.support_fineDrawing`,
  `Manifold3.Pattern.Cut.Triangulation.locallyFiniteCells_fineDrawing`.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation

variable (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  (hb : IsBoundary (smallFaces τ.K) b next) (hp : Canon.IsUniversalCover p)

/-- The fine pattern drawn. -/
def fineDrawing : Drawing (cliques (liftedRegion τ S hb).fineRegion.graph) W :=
  ((S.drawing hp).subdivide.subdivide).subdivide

omit [Fintype Pos] in
/-- **It is drawn locally finitely.** -/
theorem locallyFiniteCells_fineDrawing [T2Space X] [LocallyPathConnectedSpace W]
    [LocallyCompactSpace W] : (fineDrawing τ S hb hp).LocallyFiniteCells :=
  (LiftedSurface.locallyFiniteCells_drawing hp).subdivide.subdivide.subdivide

omit [Fintype Pos] in
/-- **It fills the lifted surfaces.** -/
theorem support_fineDrawing [LocallyPathConnectedSpace W] [T2Space X] [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) :
    (fineDrawing τ S hb hp).support = p ⁻¹' c.C.surface := by
  have hcard : ∀ t ∈ liftFaces (smallFaces τ.K) S.shift, t.card ≤ 3 := fun t ht => by
    rw [← Finset.card_image_iff.2 ht.2.1]
    rcases ht.1.2 with h | h <;> omega
  exact ((Drawing.support_subdivide (S.drawing hp).subdivide.subdivide
      (isClosedComplex_cliques _) fun _ h => h.1).trans
    (Drawing.support_subdivide (S.drawing hp).subdivide
      (isClosedComplex_cliques _) fun _ h => h.1)).trans
    ((Drawing.support_subdivide (S.drawing hp)
      (isClosedComplex_liftFaces (isClosedComplex_smallFaces τ.K)) hcard).trans
    (LiftedSurface.support_drawing hp (τ.isTopologicalManifold hX)))

variable (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
  complexPart τ.R)
include hrim

end Cut.Triangulation

end Manifold3.Pattern

end

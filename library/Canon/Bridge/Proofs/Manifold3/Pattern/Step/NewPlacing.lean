/-
A good drawing of the new faces over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceBasic
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceLinks
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceSpare
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceTraces
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewRegionCases
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedSquares

/-!
# The drawing of the new faces over a pushed pattern

The places and links read off a pushed pattern are a good drawing of the new faces of the cut
region.

## Main definitions

* `Manifold3.Pattern.Cut.Triangulation.Pushed.placing`: the drawing.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)
  (hfree : ∀ t ∈ (liftedRegion τ S hb).fineRegion.faces, t.card = 3 →
    ∃ (q q' : (liftedRegion τ S hb).Face) (a a' : (liftedRegion τ S hb).fineRegion.Vert),
      s(q, q') ∈ ideal ∧ q.1 = .inner t a ∧ q'.1 = .inner t a' ∧ a ≠ a' ∧
        ¬ (liftedRegion τ S hb).IsMarkedEdge {a, a'})
  (hR :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    (τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal).IsCellular)

/-- **The drawing of the new faces.** -/
def placing :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    c.Placing hp w₀ st
      (τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal) :=
  letI := vertexAction c.C hp w₀ st.deck
  letI := lineAction c st.deck
  { place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    place_smul := P.place_smul hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    place_cases := P.place_cases hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    place_subset := P.place_subset hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    disjoint_place :=
      P.disjoint_newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    exists_side := P.exists_side hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    adj_point := P.adj_point hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    adj_vertices := P.adj_vertices hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link_smul := P.link_smul hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link_comm := P.link_comm hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link_arc := P.newLink_arc hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link_subset := P.newLink_subset hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    disjoint_link_place :=
      P.disjoint_newLink_place hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    disjoint_link :=
      P.disjoint_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link_trace := P.link_trace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link_trace_full :=
      P.link_trace_full hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    link_vertices := P.link_vertices hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    vertices_cover :=
      P.vertices_cover hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    trace_cover := P.trace_cover hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    spare := fun v y hy hyt hover =>
      P.spare hrim hrv hbd hX w₀ positive hpos hpos_act ideal hsparse hideal hfree v y hy hyt hover
    square_cases := P.square_cases hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      hfree hR
    region_cases := P.region_cases hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    cell_region :=
      P.cell_region hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hR }

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end

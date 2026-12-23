/-
The squares with new faces over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewSquares
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceSpare
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.TouchedCusps
import Canon.Lemmas.Manifold3.Pattern.CutRegionTraces

/-!
# Squares with new faces over a pushed pattern

Over a pushed pattern the new face between two crossed sides is off the traces, as traces reach
the rim only inside a run of one label.  The four faces of the square of a chosen edge are off the
traces and joined there by pushed edges, so they are in one part.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.square_cases`: **squares with new faces**.

This file contains auxiliary lemmas only.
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
  {hp : Canon.IsUniversalCover p}

/-- An edge of the lifted rim is no lifted edge of the traces. -/
theorem rim_edge_notMem_traceEdges
    (hrim : {x : τ.K.stdRealization |
      ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} = complexPart τ.R) (i : Unit)
    (y : G × Pos) :
    ({(liftedRegion τ S hb).bd y, (liftedRegion τ S hb).bd ((liftedRegion τ S hb).next y)} :
        Finset (liftedRegion τ S hb).Vert) ∉ (liftedRegion τ S hb).traceEdges i := fun h => by
  obtain ⟨g, a⟩ := y
  have e : ({(g, b a), (g * S.shift (b a) (b (next a)), b (next a))} :
      Finset (G × τ.Vertex)).image Prod.snd = {b a, b (next a)} := by simp
  have hT : ({b a, b (next a)} : Finset τ.Vertex) ∈ τ.T := e ▸ h.1
  have hne : b a ≠ b (next a) := fun e => hb.apply_ne a (hb.injective e).symm
  have hm : middle τ.K (hb.edge_mem a).1 ∈ complexPart τ.R := hrim ▸
    ⟨a, τ.K.realization_subset_stdSimplex (middle τ.K (hb.edge_mem a).1).2,
      fun i hi => if_neg hi⟩
  obtain ⟨r, hr, hmr⟩ := hm
  refine τ.disjoint.notMem_of_mem_left ?_ hT
  have hsub : ({b a, b (next a)} : Finset τ.Vertex) ⊆ r := fun i hi =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hmr (by
      show (if i ∈ _ then _ else _) ≠ (0 : ℝ)
      rw [if_pos hi, Finset.card_pair hne]
      norm_num)
  rwa [Finset.eq_of_subset_of_card_le hsub
    (by rw [(τ.mem_faces r (.inl hr)).2, Finset.card_pair hne])]

variable (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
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

include hfree in
/-- **A square with a new face** over a pushed pattern lies about a crossed cusp or in one part
off the traces. -/
theorem square_cases :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    R.IsCellular → ∀ v, ∀ a b c' d : R.FaceAt v, IsSquare (R.graphAt v) a b c' d →
    (a.1.isRight ∨ b.1.isRight ∨ c'.1.isRight ∨ d.1.isRight) →
    (∃ y, ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d →
      {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childPlace place u.1} ⊆
        connectedComponentIn {z : c.LiftedPiece hp w₀ v |
          p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y) ∨
    ∃ w,
      (st.childPlace place a.1 ∪ st.childPlace place c'.1 ⊆
          p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint {z : c.LiftedPiece hp w₀ v |
            z.1.1.2 ∈ st.childPlace place b.1 ∪ st.childPlace place d.1}
          {z | z.1.1.1 ∈ m'.traces}) ∨
      (st.childPlace place b.1 ∪ st.childPlace place d.1 ⊆
          p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
        Disjoint {z : c.LiftedPiece hp w₀ v |
            z.1.1.2 ∈ st.childPlace place a.1 ∪ st.childPlace place c'.1}
          {z | z.1.1.1 ∈ m'.traces}) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place hR
  refine c.square_cases_new hp hX w₀ st (fun u x => Iff.rfl) rfl hR
    (τ.exists_cusp_of_childAdj S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal)
    (τ.exists_newFace_of_cusp S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal) place ?_ ?_
  · rintro k k' ⟨_, side⟩ v hkk - hk hk' -
    obtain ⟨q, rfl, hoff⟩ := R.exists_face_off_traces
      (rim_edge_notMem_traceEdges (S := S) (hb := hb) hrim) hkk hk hk'
    exact P.disjoint_newPlace_traces hrim hrv hbd w₀ (hoff ())
  intro side a b a' b' t x x' y v hE ha ha' hxx hb₁ hb' hv
  obtain ⟨ε, hε, hlev⟩ := P.point_drawing_mem w₀ a
  refine P.exists_part_square hrim hrv hbd hX w₀ ha ha' hb₁ hb' hxx
    (R.not_isMarkedEdge_of_chosen hfree hE ha ha' hxx) (c.C.pieceSet_subset_region hp w₀ ?_ hε)
  change (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) a) side).1 = v at hv
  rw [hlev] at hv
  cases side
  exacts [.inl hv, .inr hv]

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end

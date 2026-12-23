/-
The cut region of a stage over a developed triangulation of the surface of a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimArcs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimLabels
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceTriangulation
import Canon.Lemmas.Combinatorics.FinePattern.IdealChoice
import Canon.Lemmas.Combinatorics.FinePattern.LiftedSurfaceComplex
import Canon.Lemmas.Manifold3.Pattern.FineTree

/-!
# The cut region of a stage

A triangulation of the surface of a cut with the place points of the rim among its vertices lifts
to a region: its positions are the lifted rim vertices, each on the edge of the tree of its lifted
surface, and labelled by the stage.  An invariant orientation and a sparse invariant choice of
ideal vertices complete it to a cut region of the skeleton of the stage.

## Main definitions

* `Manifold3.Pattern.Stage.placeMarks`: the points that the triangulation has as vertices.
* `Manifold3.Pattern.Cut.Triangulation.liftedRim`: the lifted rim of the triangulation.
* `Manifold3.Pattern.Cut.Triangulation.cutRegion`: the cut region.
* `Manifold3.Pattern.Cut.Triangulation.isSurfaceComplex_liftedRegion`: it is a surface.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

/-- The points over which places of a stage lie. -/
def Stage.placeMarks (st : Stage m p G D) : Set X := p '' ⋃ u, st.place u

omit [DecidableEq G] in
/-- The group of a stage has no element of order two. -/
theorem Stage.eq_one_of_sq (st : Stage m p G D) (g : G) (h : g ^ 2 = 1) : g = 1 :=
  st.torsionFree g 2 (by omega) h

namespace Cut.Triangulation

variable (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  (hb : IsBoundary (smallFaces τ.K) b next)

/-- The lifted triangulation as a region. -/
abbrev liftedRegion : Region.{0, 0, 0} G Unit :=
  liftRegion hb S.isCocycle st.eq_one_of_sq fun _ => τ.T

variable
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W]

include hrim in
omit [Fintype Pos] [T2Space X] [T2Space W] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [DecidableEq G] in
/-- A point on an edge of the boundary circles is on the rim. -/
theorem mem_rim {x : τ.K.stdRealization} {y : Pos}
    (hx : (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}) :
    (τ.e x : X) ∈ c.C.surface ∩ boundary 3 X :=
  τ.rim_eq.subset ⟨_, mem_image_of_mem _ (hrim.subset ⟨y, hx⟩), rfl⟩

/-- **The lifted rim of the triangulation.** -/
def liftedRim : LiftedRim c st (G × Pos) where
  next := (liftedRegion τ S hb).next
  act := (liftedRegion τ S hb).actPos
  act_next := (liftedRegion τ S hb).actPos_next
  finite_pos := exists_finset_positions
  pt := S.rimPoint b
  pt_act := S.rimPoint_smul
  injective := S.rimPoint_injective hp hb
  arc := S.rimArc hb
  isPreconnected_arc := S.isPreconnected_rimArc hb
  isClosed_arc y := (S.isCompact_rimArc hb y).isClosed
  arc_subset y z hz := by
    obtain ⟨x, hx, hzx⟩ := S.exists_of_mem_rimArc hb hz
    rw [mem_preimage, hzx]
    exact τ.mem_rim hrim hx
  pt_mem := S.rimPoint_mem_rimArc hb
  pt_next_mem := S.rimPoint_next_mem_rimArc hb
  eq_or_eq _ _ := S.eq_or_eq_of_rimPoint_mem hb hp
  inter_subset _ _ := S.rimArc_inter_subset hb hp
  cover := fun z hz => by
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := τ.rim_eq.symm.subset hz
    obtain ⟨a, ha⟩ := hrim.symm.subset hx
    obtain ⟨g, hg⟩ := S.exists_mem_rimArc hb hp ha hxz.symm
    exact mem_iUnion.2 ⟨(g, a), hg⟩
  locallyFinite := S.locallyFinite_rimArc hb hp
  place_mem u z := by
    rintro ⟨hu, hzS⟩
    have hz : p z ∈ c.C.surface ∩ boundary 3 X :=
      ⟨hzS, closure_minimal sdiff_subset hbd (st.place_subset u hu)⟩
    obtain ⟨i, hi⟩ := τ.marks_mem ⟨⟨z, mem_iUnion.2 ⟨u, hu⟩, rfl⟩, hz⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := τ.rim_eq.symm.subset hz
    obtain ⟨a, rfl⟩ := hrv i
      (τ.e.injective (Subtype.ext (hxz.trans hi.symm)) ▸ hx)
    obtain ⟨g, hg⟩ := S.exists_rimPoint_eq hp hi.symm
    exact ⟨(g, a), hg⟩

omit [Fintype Pos] [T2Space X] [T2Space W] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] in
/-- **A choice of ideal vertices**: one in each finest triangle, along an edge off the boundary
and the traces. -/
theorem exists_ideal :
    ∃ ideal : Set (Sym2 (τ.liftedRegion S hb).Face), IsSparse ideal ∧
      (∀ g : G, ∀ e ∈ ideal, e.map ((τ.liftedRegion S hb).faceHom g) ∈ ideal) ∧
      ∀ t ∈ (τ.liftedRegion S hb).fineRegion.faces, t.card = 3 →
        ∃ (p q : (τ.liftedRegion S hb).Face) (a c : (τ.liftedRegion S hb).fineRegion.Vert),
          s(p, q) ∈ ideal ∧ p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c ∧
            ¬ (τ.liftedRegion S hb).IsMarkedEdge {a, c} :=
  (τ.liftedRegion S hb).exists_sparse_free fun g _ _ he => image_mem_liftFaces g he

variable [CompactSpace X] [ConnectedSpace X] (w₀ : W) (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

/-- **The cut region of a stage over a developed triangulation.** -/
def cutRegion :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    CutRegion (st.skeleton c hp w₀ hX) (NewSideLine c p) :=
  letI := vertexAction c.C hp w₀ st.deck
  letI := lineAction c st.deck
  haveI := hX.pathConnectedSpace
  haveI := hX.locallyPathConnectedSpace
  let Q := τ.liftedRim S hb hrim hrv hp hbd
  let hloc := IsSplitting.exists_nhds_loops_null hX
  let h := Q.label_spec hp hX w₀
  { region := liftedRegion τ S hb
    plane := S.plane hp w₀
    isLevel := S.isLevel_plane hp w₀
    plane_act := S.plane_smul hp w₀
    adj_plane := S.adj_plane hp w₀ hloc
    plane_ne_swap := S.plane_ne_swap hp w₀ hloc
    exists_simplex := fun _ _ hxy =>
      S.exists_triangle hp w₀ hloc (τ.isTopologicalManifold hX) hxy
    connected := fun _ _ => S.reflTransGen_of_plane_eq hp w₀ hloc
    closed := isClosedComplex_liftFaces (isClosedComplex_smallFaces τ.K)
    simplyConnected := S.simplyConnected
    label := Q.label hp hX hbd
    label_act := h.1
    mem_label := h.2.1
    exists_label := h.2.2.1
    exists_line := h.2.2.2.1
    plane_eq_of_line := h.2.2.2.2.1
    connected_label := h.2.2.2.2.2.1
    exists_change := h.2.2.2.2.2.2.1
    positive := positive
    isOrientation := hpos
    positive_act := hpos_act
    ideal := ideal
    sparse := hsparse
    ideal_act := hideal
    finite_vert := ⟨Finset.univ.image fun i => (1, i), fun a => ⟨a.1⁻¹, Finset.mem_image.2
      ⟨a.2, Finset.mem_univ _, Prod.ext (inv_mul_cancel a.1).symm rfl⟩⟩⟩
    finite_simplex := by
      obtain ⟨E, hE⟩ := exists_finset_liftFaces (K := smallFaces τ.K) (ω := S.shift)
      refine ⟨E, fun s hs => hE s hs (Finset.nonempty_iff_ne_empty.2 ?_)⟩
      rintro rfl
      simpa using (show (∅ : Finset (G × τ.Vertex)).image Prod.snd ∈ smallFaces τ.K from hs.1).2 }

/-- A line of the rim is a whole line of the boundary of the cut region. -/
theorem cutRegion_line_iff (y : G × Pos) (l : NewSideLine c p) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let S' := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    S'.label y = .inr l ↔ S'.label (S'.region.next y) = .inr l :=
  letI := vertexAction c.C hp w₀ st.deck
  letI := lineAction c st.deck
  ((τ.liftedRim S hb hrim hrv hp hbd).label_spec hp hX w₀).2.2.2.2.2.2.2 y l

include hb hrim in
omit [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [CompactSpace X]
  [ConnectedSpace X] [T2Space X] [Fintype Pos] in
/-- **The lifted triangulation is a surface.** -/
theorem isSurfaceComplex_liftedRegion (hX : IsTopologicalManifold 3 X) :
    IsSurfaceComplex (τ.liftedRegion S hb).faces (τ.liftedRegion S hb).bd
      (τ.liftedRegion S hb).next :=
  isSurfaceComplex_lift hb S.isCocycle (τ.isSurfaceComplex hb hrim hX)

end Cut.Triangulation

end Manifold3.Pattern

end

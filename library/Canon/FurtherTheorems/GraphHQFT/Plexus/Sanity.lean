import Canon.FurtherTheorems.GraphHQFT.Plexus
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.FaceLabels
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.NormalForm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.TorusLabel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.TrackElement

/-!
# Tests for presentations of graphs by plexuses

* Two coupons joined by an arc in the torus have a presentation (`exists_presentation`), also with a
  map to `X` that winds round the torus (`torusPresentation`).
* A graph in a manifold with boundary has no presentation (`isEmpty_of_boundary`).
* Each coupon is in a face of the skeleton of its own (`edge_injective`), and each half of an arc
  crosses an edge of the skeleton (`number_pos`).
* Every face has one label (`existsUnique_isLabel`), for a torus wound round a loop the class of the
  loop (`exists_isLabel`).  At a triangle, a path from the last vertex to the first one crosses one
  face or two others, and their labels multiply (`isLabel_mul`).
* Every end of an arc is at a coupon (`exists_leg`), and the arcs lie in the strips
  (`middles_subset`).
* The tracks have trivial images: an arc has the degree of the image of its meridian
  (`degree_track`), and the face between two strata is labelled by the loop along their tracks
  (`isLabel_track`).
-/

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumPresentationSanity

open Set TorusPlexus
open scoped Manifold

universe w' v'

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-! ### An example and a non-example -/

/-- The graph in the torus with a map that takes every level of vertices to `x`. -/
def torusPresentation (f : C(TorusCobordism.Torus, X))
    (hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x) : StateSumPresentation (gGraph f hf) :=
  presentation f hf

/-- Two coupons joined by an arc. -/
theorem exists_presentation : ∃ P : GGraph X x,
    P.graph.arcs = 1 ∧ P.graph.coupons = 2 ∧ Nonempty (StateSumPresentation P) :=
  ⟨gGraph (.const _ x) fun _ _ _ => rfl, rfl, rfl, ⟨torusPresentation _ _⟩⟩

/-- The manifold has no boundary. -/
theorem isEmpty_of_boundary {P : GGraph X x} (h : ((𝓡∂ (2 + 1)).boundary P.space.W).Nonempty) :
    IsEmpty (StateSumPresentation P) :=
  ⟨fun Q => h.ne_empty Q.boundary_eq⟩

/-! ### Strips -/

variable {P : GGraph X x} (Q : StateSumPresentation P)

include Q in
/-- No end of an arc is free. -/
theorem exists_leg (r : Fin P.graph.arcs) (e : Bool) : ∃ l : P.graph.Leg, l.tip = (r, e) :=
  Q.exists_tip_eq r e

include Q in
/-- The arcs lie in the strips. -/
theorem middles_subset : P.graph.middles ⊆ ⋃ l : P.graph.Leg, l.strip :=
  Q.middles_subset

/-! ### Labels -/

variable {Q} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- Every face has one label. -/
theorem existsUnique_isLabel (r : Q.Face) : ∃! a, Q.IsLabel φ r a :=
  StateSumPresentation.existsUnique_isLabel φ r

/-- The labels of the faces at a side of a triangle, opposite to its vertices. -/
theorem isLabel_mul {t : Q.Side} {a b c : G} (ha : Q.IsLabel φ (Quot.mk _ (t, 0)) a)
    (hb : Q.IsLabel φ (Quot.mk _ (t, 2)) b) (hc : Q.IsLabel φ (Quot.mk _ (t, 1)) c) : a * b = c :=
  StateSumPresentation.IsLabel.mul φ ha hb hc

/-- The detour along a track, a path `δ` and another track back has the class of the image of `δ` as
its element. -/
theorem elem_track {e e' : P.graph.Stratum} (δ : Path (P.graph.copy e) (P.graph.copy e'))
    {l : Path x x} (hl : ∀ t, l t = Q.map.1.1 (δ t)) :
    GGraph.elem φ (p := Q.point e) (q := Q.point e')
      (((Q.track e).trans (.mk δ)).trans (Q.track e').symm) = φ (.mk l) :=
  GGraph.elem_of_trivial φ Q.map (Q.track_map e) (Q.track_map e') δ hl

/-- The colour of an arc along its track has the degree of the image of the meridian. -/
theorem degree_track (r : Fin P.graph.arcs) {l : Path x x}
    (hl : ∀ t, l t = Q.map.1.1 (P.graph.meridian r t)) :
    GGraph.degree φ (Q.track (.inl r)) = φ (.mk l) :=
  elem_track φ (P.graph.meridian r) hl

/-- If a path in a tetrahedron leads from the vertex in front of a stratum `e` to the one in front
of `e'`, the face that it crosses is labelled by the loop along the tracks. -/
theorem isLabel_track {s : Q.T.Simplex 3} {i : Fin 4} {j : Fin 3} {e e' : P.graph.Stratum}
    (h : ((s.face i).face j).vertex 1 = Q.front e) (h' : ((s.face i).face j).vertex 0 = Q.front e')
    (δ : Path (P.graph.copy e) (P.graph.copy e'))
    (hδ : ∀ t ∈ Ioo (0 : unitInterval) 1, ∀ v ∈ s.1, 0 < (Q.T.toHomeomorph.symm (δ t)).1 v) :
    Q.IsLabel φ (Quot.mk _ (Q.side s i, j)) (GGraph.elem φ (p := Q.point e) (q := Q.point e')
      (((Q.track e).trans (.mk δ)).trans (Q.track e').symm)) := by
  have hv (e : P.graph.Stratum) {v} (h : v = Q.front e) :
      (⟨_, Q.vertex_mem v⟩ : ↥P.graph.supportᶜ) = P.graph.copy e :=
    Subtype.ext ((congrArg Q.T.vertex h).trans (Q.vertex_front e))
  let l : Path x x := (δ.map Q.map.1.1.continuous).cast
    ((Q.map_vertex _).symm.trans (congrArg Q.map.1.1 (hv e rfl)))
    ((Q.map_vertex _).symm.trans (congrArg Q.map.1.1 (hv e' rfl)))
  exact ⟨s, i, j, rfl, δ.cast (hv e h) (hv e' h'), hδ, l, fun _ => rfl,
    (elem_track φ δ fun _ => rfl).symm⟩

end FurtherTheory.GraphHQFT.StateSumPresentationSanity

namespace FurtherTheory.GraphHQFT.PlexusPresentationSanity

open Set TorusPlexus
open scoped Manifold

universe w' v'

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-! ### An example and a non-example -/

theorem exists_presentation : ∃ P : GGraph X x,
    P.graph.arcs = 1 ∧ P.graph.coupons = 2 ∧ Nonempty (PlexusPresentation P) :=
  ⟨gGraph (.const _ x) fun _ _ _ => rfl, rfl, rfl, ⟨torusPresentation _ _⟩⟩

/-- The manifold has no boundary. -/
theorem isEmpty_of_boundary {P : GGraph X x} (h : ((𝓡∂ (2 + 1)).boundary P.space.W).Nonempty) :
    IsEmpty (PlexusPresentation P) :=
  ⟨fun Q => h.ne_empty Q.boundary_eq⟩

/-! ### The plexus in the skeleton -/

variable {P : GGraph X x} (Q : PlexusPresentation P)

/-- Each coupon is in a face of the skeleton of its own. -/
theorem edge_injective : Function.Injective fun c => Q.edge (.inr c) := fun c _ h =>
  (show Q.IsAt _ c from .inl rfl).unique (.inl (congrArg (fun e => e.vertex 0) h))

/-- The arcs lie in the strips. -/
theorem middles_subset : P.graph.middles ⊆ ⋃ l, ⋃ i, Q.T.simplex (Q.strip l i).1.1 :=
  Q.middles_subset.trans (iUnion_mono fun l => (Q.strip_eq l).subset)

/-- Every half of an arc crosses an edge of the skeleton. -/
theorem number_pos (l : P.graph.Leg) : 0 < Q.number l :=
  Q.number_pos l

/-! ### Labels -/

variable {Q} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- Every face has one label. -/
theorem existsUnique_isLabel (r : Q.Face) : ∃! a, Q.IsLabel φ r a :=
  PlexusPresentation.existsUnique_isLabel φ r

/-- The labels of the faces at a side of a triangle, opposite to its vertices. -/
theorem isLabel_mul {t : Q.Side} {a b c : G} (ha : Q.IsLabel φ (Quot.mk _ (t, 0)) a)
    (hb : Q.IsLabel φ (Quot.mk _ (t, 2)) b) (hc : Q.IsLabel φ (Quot.mk _ (t, 1)) c) : a * b = c :=
  PlexusPresentation.IsLabel.mul φ ha hb hc

/-- The detour along a track, a path `δ` and another track back has the class of the image of `δ` as
its element. -/
theorem elem_track {e e' : P.graph.Stratum} (δ : Path (P.graph.copy e) (P.graph.copy e'))
    {l : Path x x} (hl : ∀ t, l t = Q.map.1.1 (δ t)) :
    GGraph.elem φ (p := Q.point e) (q := Q.point e')
      (((Q.track e).trans (.mk δ)).trans (Q.track e').symm) = φ (.mk l) :=
  GGraph.elem_of_trivial φ Q.map (Q.track_map e) (Q.track_map e') δ hl

/-- The colour of an arc along its track has the degree of the image of the meridian. -/
theorem degree_track (r : Fin P.graph.arcs) {l : Path x x}
    (hl : ∀ t, l t = Q.map.1.1 (P.graph.meridian r t)) :
    GGraph.degree φ (Q.track (.inl r)) = φ (.mk l) :=
  elem_track φ (P.graph.meridian r) hl

/-- If a path in a tetrahedron leads from the vertex in front of a stratum `e` to the one in front
of `e'`, the face that it crosses is labelled by the loop along the tracks. -/
theorem isLabel_track {s : Q.T.Simplex 3} {i : Fin 4} {j : Fin 3} {e e' : P.graph.Stratum}
    (h : ((s.face i).face j).vertex 1 = (Q.edge e).vertex 1)
    (h' : ((s.face i).face j).vertex 0 = (Q.edge e').vertex 1)
    (δ : Path (P.graph.copy e) (P.graph.copy e'))
    (hδ : ∀ t ∈ Ioo (0 : unitInterval) 1, ∀ v ∈ s.1, 0 < (Q.T.toHomeomorph.symm (δ t)).1 v) :
    Q.IsLabel φ (Quot.mk _ (Q.side s i, j)) (GGraph.elem φ (p := Q.point e) (q := Q.point e')
      (((Q.track e).trans (.mk δ)).trans (Q.track e').symm)) := by
  have hv (e : P.graph.Stratum) {v} (h : v = (Q.edge e).vertex 1) :
      (⟨_, Q.vertex_mem v⟩ : ↥P.graph.supportᶜ) = P.graph.copy e :=
    Subtype.ext ((congrArg Q.T.vertex h).trans (Q.vertex_front e))
  let l : Path x x := (δ.map Q.map.1.1.continuous).cast
    ((Q.map_vertex _).symm.trans (congrArg Q.map.1.1 (hv e rfl)))
    ((Q.map_vertex _).symm.trans (congrArg Q.map.1.1 (hv e' rfl)))
  exact ⟨s, i, j, rfl, δ.cast (hv e h) (hv e' h'), hδ, l, fun _ => rfl,
    (elem_track φ δ fun _ => rfl).symm⟩

/-- For a map that winds the torus round a loop, the class of the loop is the label of a face. -/
theorem exists_isLabel (γ : Path x x) :
    ∃ r, (torusPresentation (winding γ) (winding_level γ)).IsLabel φ r (φ (.mk γ)) := by
  obtain ⟨s, -, -, h⟩ := exists_isLabel_winding φ γ
  exact ⟨_, h.toPlexusPresentation φ _⟩

end FurtherTheory.GraphHQFT.PlexusPresentationSanity

end

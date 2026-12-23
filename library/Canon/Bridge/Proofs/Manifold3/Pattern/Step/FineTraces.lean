/-
Where the fine pattern of a cut surface meets the lifted traces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.FineDrawing
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Traces

/-!
# The traces on the lifted surfaces

Over the trace edges of a triangulation lie the drawn lifts of those edges, and after three
subdivisions the open cells there are those with all vertices on the subdivided traces.

## Main results

* `Manifold3.Pattern.LiftedSurface.mem_biUnion_cell_liftFaces_iff`: over some edges.
* `Manifold3.Pattern.Cut.Triangulation.fineDrawing_mem_trace_iff`: the fine cells on the traces.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace LiftedSurface

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {C : Canon.TwoSidedCut X} {deck : G ≃* Canon.deckTransformations p} {ι : Type} [Fintype ι]
  [DecidableEq ι] [DecidableEq G] {K : AbstractSimplicialComplex ι}
  {e : K.stdRealization ≃ₜ C.surface} {S : LiftedSurface C deck K e}

/-- **Over some edges of the complex lie the drawn lifts of these edges.** -/
theorem mem_biUnion_cell_liftFaces_iff (hp : Canon.IsUniversalCover p) {T : Set (Finset ι)}
    (hT : ∀ s ∈ T, s ∈ K.faces ∧ s.card = 2) {z : W} (hz : z ∈ (S.drawing hp).support) :
    (z ∈ ⋃ s ∈ liftFaces T S.shift, (S.drawing hp).cell s) ↔
      p z ∈ Subtype.val '' (e '' complexPart T) := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 hw
  obtain ⟨σ, hσ⟩ := exists_isLift (S := S) ht
  have hproj := hσ.proj_develop hp hwt
  constructor
  · intro h
    obtain ⟨s, hs, x, hx, hxw⟩ := mem_iUnion₂.1 h
    have hs' : s ∈ simplices (liftFaces (smallFaces K) S.shift) :=
      .inl ⟨⟨(hT _ hs.1).1, .inl (hT _ hs.1).2⟩, hs.2⟩
    obtain rfl := (S.drawing hp).injOn (weights_subset_body hs' hx) hw hxw
    obtain ⟨σ', hσ'⟩ := exists_isLift (S := S) hs'
    exact ⟨_, mem_image_of_mem _ ⟨_, hs.1, hσ'.shadow_mem hp hx⟩, (hσ'.proj_develop hp hx).symm⟩
  · rintro ⟨_, ⟨y, ⟨r, hr, hyr⟩, rfl⟩, hy⟩
    obtain ⟨u, hut, hwu⟩ := exists_openWeights hwt
    have hsh : shadow w = y.1 :=
      (congrArg Subtype.val (e.injective (Subtype.ext (hy.trans hproj)))).symm
    have hin : ∀ v ∈ u, v.2 ∈ r := fun v hv =>
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyr
        (by rw [← hsh, hσ.shadow_snd hp hwt (hut hv)]; exact (hwu.2 v hv).ne')
    obtain ⟨v, hv⟩ : u.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
      simp [e, openWeights, weights] at hwu
    obtain ⟨g, i⟩ := v
    obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 (hT r hr).2
    obtain ⟨j, hij, hr'⟩ : ∃ j, i ≠ j ∧ ({a, c} : Finset ι) = {i, j} := by
      have := hin _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [⟨c, hac, rfl⟩, ⟨a, hac.symm, Finset.pair_comm _ _⟩]
    rw [hr'] at hr hin
    let s : Finset (G × ι) := {(g, i), (g * S.shift i j, j)}
    have hs : s ∈ liftFaces T S.shift :=
      ⟨by simpa [s] using hr, (pair_mem_liftFaces S.isCocycle hij
        ⟨(hT _ hr).1, .inl (hT _ hr).2⟩ g).2⟩
    refine mem_biUnion hs (mem_image_of_mem _ (weights_mono (fun k hk => ?_) hwu.1))
    rcases eq_or_ne k (g, i) with rfl | hne
    · exact Finset.mem_insert_self _ _
    have hk2 := hin k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk2
    rcases hk2 with h | h
    · exact absurd (hσ.injOn_snd hp (hut hk) (hut hv) h) hne
    · rcases ht with ht | ht
      · have := (fst_of_mem_liftFaces ht (hut hv) (hut hk) hne.symm).2
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Prod.ext (this.trans (h ▸ rfl)) h))
      · exact absurd (Finset.card_le_one.1 ht.le k (hut hk) _ (hut hv)) hne

end LiftedSurface

namespace Cut.Triangulation

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} (hb : IsBoundary (smallFaces τ.K) b next)

/-- **A fine open cell meets the traces only if all its vertices are on them**, and then it is
on them. -/
theorem fineDrawing_mem_trace_iff (hp : Canon.IsUniversalCover p)
    {s : Finset (liftedRegion τ S hb).Face}
    (hs : s ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph)) {z : W}
    (hz : z ∈ (fineDrawing τ S hb hp).openCell s) :
    p z ∈ Subtype.val '' (τ.e '' complexPart τ.T) ↔
      (s : Set (liftedRegion τ S hb).Face) ⊆ (liftedRegion τ S hb).fineRegion.traceSet () := by
  have hT : ∀ r ∈ τ.T, r ∈ τ.K.faces ∧ r.card = 2 := fun r hr => τ.mem_faces r (.inr hr)
  have hcard : ∀ t ∈ liftFaces (smallFaces τ.K) S.shift, t.card ≤ 3 := fun t ht => by
    rw [← Finset.card_image_iff.2 ht.2.1]
    rcases ht.1.2 with h | h <;> omega
  have h₀ : liftFaces τ.T S.shift ⊆ liftFaces (smallFaces τ.K) S.shift ∧
      ∀ r ∈ liftFaces τ.T S.shift, r.card = 2 :=
    ⟨fun r hr => ⟨⟨(hT _ hr.1).1, .inl (hT _ hr.1).2⟩, hr.2⟩,
      fun r hr => by rw [← Finset.card_image_iff.2 hr.2.1, (hT _ hr.1).2]⟩
  have step : ∀ {R' : Region G Unit}, R'.subdivide.traceEdges () ⊆ R'.subdivide.faces ∧
      ∀ r ∈ R'.subdivide.traceEdges (), r.card = 2 := by
    intro R'
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, -, c, -, hac, rfl⟩
      exact pair_mem_cliques hac
    · rintro _ ⟨a, -, c, -, hac, rfl⟩
      exact Finset.card_pair hac.ne
  have hsupp : z ∈ (S.drawing hp).support := by
    have h1 := (fineDrawing τ S hb hp).cell_subset_support hs ((fineDrawing τ S hb hp).openCell_subset s hz)
    exact (((Drawing.support_subdivide (S.drawing hp).subdivide.subdivide
        (isClosedComplex_cliques _) fun _ h => h.1).trans
      (Drawing.support_subdivide (S.drawing hp).subdivide
        (isClosedComplex_cliques _) fun _ h => h.1)).trans
      (Drawing.support_subdivide (S.drawing hp)
        (isClosedComplex_liftFaces (isClosedComplex_smallFaces τ.K)) hcard)).subset h1
  rw [← LiftedSurface.mem_biUnion_cell_liftFaces_iff hp hT hsupp]
  refine Iff.trans ?_ ((S.drawing hp).subdivide.subdivide.mem_biUnion_cell_iff (Γ := (liftedRegion τ S hb).fineRegion.traceEdges ())
      (step (R' := (liftedRegion τ S hb).subdivide)).1
      (step (R' := (liftedRegion τ S hb).subdivide)).2 hs hz)
  refine (Set.ext_iff.1 ?_ z).symm
  exact ((S.drawing hp).subdivide.biUnion_cell_edgesWithin (isClosedComplex_cliques _)
      (fun _ h => h.1) (step (R' := liftedRegion τ S hb)).1
      (step (R' := liftedRegion τ S hb)).2).trans
    ((S.drawing hp).biUnion_cell_edgesWithin
      (isClosedComplex_liftFaces (isClosedComplex_smallFaces τ.K)) hcard h₀.1 h₀.2)

end Cut.Triangulation

end Manifold3.Pattern

end

/-
The segments of a pushed pattern run from the corners of the band to the pushed positions.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.BandPushed
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedBand

/-!
# The segments in the band

A position of the rim is pushed to the upper side of its square, and a trace edge with an end in it
to an edge with an end there.  From that point the trace of the cut manifold goes down to the corner
of the square, where the surface has a vertex, and not back to the position.

## Main results

* `FurtherNotions.Pushed.segment_ends`: the ends of a segment.
* `FurtherNotions.Pushed.rimPoint_notMem_traceLifts`: a position between two corners is on no trace.
* `FurtherNotions.Pushed.image_traceLifts_pushed`: for a triangulation with a band the lifted traces lie
  over the trace edges of the surface.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set TopManifold FinePattern Manifold3.Pattern

namespace FurtherNotions.Pushed

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

section Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Cut.Triangulation.Pushed τ S hb hp)

/-- **The ends of the segment of a position**: the position at the corner of its square and the
pushed position. -/
theorem segment_ends (y : G × Pos) :
    (∃ y₀, P.foot y₀ = P.foot y ∧ P.time y₀ = 0 ∧
      P.base.bandChart P.collar (P.foot y) (0 * P.time y, 0) = S.rimPoint b y₀) ∧
    P.base.bandChart P.collar (P.foot y) (1 * P.time y, 1) =
      P.base.pushMap P.collar (S.rimPoint b y) := by
  constructor
  · obtain ⟨y₀, h, h0⟩ := P.exists_seat (P.foot y)
    exact ⟨y₀, h, h0, by rw [P.rimPoint_eq, h, h0, zero_mul]⟩
  · rw [P.rimPoint_eq, P.base.pushMap_bandChart, one_mul]

/-- **A position between two corners is on no trace.** -/
theorem rimPoint_notMem_traceLifts {y : G × Pos} (hy : P.time y ≠ 0) :
    S.rimPoint b y ∉ P.traceLifts := by
  rw [P.rimPoint_eq]
  rintro (⟨u, hu, he⟩ | hg)
  · refine P.base.bandChart_notMem_shrink P.collar (x := P.foot y) (z := (P.time y, 0))
      ⟨le_rfl, zero_lt_one⟩ ?_
    rw [← he, ← P.base.image_pushMap P.collar]
    exact mem_image_of_mem _ (P.preimage_trace_subset_support hu)
  · obtain ⟨y', -, _, ⟨t, ht, rfl⟩, he⟩ := mem_iUnion₂.1 hg
    have htt : t * P.time y' ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg ht.1 (P.time_mem y').1,
      (mul_le_of_le_one_left (P.time_mem y').1 ht.2).trans_lt (P.time_mem y').2⟩
    obtain ⟨-, h, rfl⟩ := P.eq_of_chart_eq htt ht (P.time_mem y) ⟨le_rfl, zero_le_one⟩ he
    exact hy (by rw [← h, zero_mul])

end Pushed

/-- **The lifted traces lie over the trace edges** of a surface triangulated with a band. -/
theorem image_traceLifts_pushed (M : c.BandTriangulation st.placeMarks)
    (S₁ : LiftedSurface c.C st.deck (cliqueComplex M.graph) M.e)
    (S : LiftedSurface c.C st.deck M.triangulation.K M.triangulation.e)
    (hp : Canon.IsUniversalCover p) [LocallyPathConnectedSpace W] [T2Space X] [T2Space W]
    [LocallyCompactSpace W] [CompactSpace X] (hX : IsTopologicalManifold 3 X) :
    p '' (M.pushed S₁ S hp hX).traceLifts = Subtype.val '' (M.e '' complexPart M.T) :=
  M.image_traces S₁ S hp

end FurtherNotions.Pushed

end

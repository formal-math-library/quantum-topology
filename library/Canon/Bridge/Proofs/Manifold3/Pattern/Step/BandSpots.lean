/-
The triangulation of a cut surface whose rim vertices are the spots of a band.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.BandTriangulation
import Canon.Lemmas.Combinatorics.FinePattern.Band.TruncatedBand

/-!
# The triangulation at the spots

A triangulation with a band is cut off along the middle of the band and stretched back over the
surface.  This gives a triangulation of the surface with the spots as the vertices of the rim,
each at its time in the bottom of its square, with the marked points at corners, and the traces
above the band its trace edges.

## Main definitions and results

* `Manifold3.Pattern.Cut.BandTriangulation.truncation`,
  `Manifold3.Pattern.Cut.BandTriangulation.triangulation`.
* `Manifold3.Pattern.Cut.BandTriangulation.coe_e_spotVertex`: the point at a spot.
* `Manifold3.Pattern.Cut.BandTriangulation.complexPart_T_eq`: the trace edges cut along the band.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern.Cut.BandTriangulation

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'} {c : Cut m m'} {P : Set X} (M : c.BandTriangulation P)

/-- The cut along the middle of the band. -/
def truncation : AbstractSimplicialComplex.Truncation (cliqueComplex M.graph)
    (Finset.univ.image M.cornerVertex) (3 / 4) :=
  Classical.choice (AbstractSimplicialComplex.nonempty_truncation (by norm_num) (by norm_num))

/-- The points of the surface at the weights of the cut complex. -/
def homeo : M.truncation.complex.stdRealization ≃ₜ c.C.surface :=
  (M.collar.stretch M.truncation).trans M.e

/-- A seat is stretched to its corner. -/
theorem coe_stretch_seat (x : M.Corner) :
    (M.collar.stretch M.truncation (M.truncation.complex.vertex
      (M.collar.spotVertex M.truncation (M.collar.seat x))) : M.Base → ℝ) =
        Pi.single (M.cornerVertex x) 1 := by
  rw [M.collar.stretch_spotVertex, M.collar.spotTime_seat,
    show (M.collar.seat x).1 = x from rfl, M.collar.square_left x ⟨le_rfl, zero_le_one⟩]
  simp

/-- **The triangulation with the rim vertices at the spots.** -/
abbrev triangulation : c.Triangulation P where
  Vertex := M.truncation.Vertex
  fintype := M.truncation.fintype
  decEq := M.truncation.decEq
  K := M.truncation.complex
  e := M.homeo
  R := range fun s => {M.collar.spotVertex M.truncation s,
    M.collar.spotVertex M.truncation (M.collar.spotSucc s)}
  T := M.truncation.edgesWithin M.T
  mem_faces := by
    rintro _ (⟨s, rfl⟩ | h)
    · obtain ⟨hf, hne⟩ := M.collar.spot_pair_mem M.truncation s
      exact ⟨hf, Finset.card_pair hne⟩
    · exact ⟨h.1, h.2.1⟩
  disjoint := disjoint_left.2 fun _ ⟨s, hs⟩ h =>
    M.collar.spot_pair_notMem M.truncation M.mem_T M.corner_T s (by rw [← hs] at h; exact h)
  rim_eq := by
    rw [← M.rim_eq]
    have h := M.collar.stretch_boundary M.truncation
    ext x
    constructor
    · rintro ⟨_, ⟨y, ⟨_, ⟨s, rfl⟩, hys⟩, rfl⟩, rfl⟩
      obtain ⟨z, hz⟩ := mem_iUnion.1 (h.subset ⟨y, ⟨s, hys⟩, rfl⟩)
      refine ⟨_, ⟨M.collar.stretch M.truncation y, ⟨z, ?_⟩, rfl⟩, rfl⟩
      rw [closedFace_eq_weights]
      exact hz
    · rintro ⟨_, ⟨y, ⟨z, hz⟩, rfl⟩, rfl⟩
      rw [closedFace_eq_weights] at hz
      obtain ⟨w, ⟨s, hws⟩, hw⟩ := h.symm.subset (mem_iUnion.2 ⟨z, hz⟩)
      exact ⟨_, ⟨w, ⟨_, ⟨s, rfl⟩, hws⟩, rfl⟩,
        congrArg (fun y => (M.e y : X)) (Subtype.ext hw)⟩
  marks_mem := fun x hx => by
    obtain ⟨i, rfl⟩ := M.marks_mem hx
    obtain ⟨_, ⟨y, ⟨z, hz⟩, rfl⟩, hyi⟩ := M.rim_eq.symm.subset hx.2
    obtain rfl := M.e.injective (Subtype.ext hyi)
    obtain ⟨z', rfl⟩ : ∃ z', M.cornerVertex z' = i := by
      have := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hz (i := i)
        (by simp [AbstractSimplicialComplex.coe_vertex])
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim (fun e => ⟨z, e.symm⟩) fun e => ⟨_, e.symm⟩
    exact ⟨M.collar.spotVertex M.truncation (M.collar.seat z'),
      congrArg (fun y => (M.e y : X)) (Subtype.ext ((M.coe_stretch_seat z').trans
        (AbstractSimplicialComplex.coe_vertex _ _).symm))⟩

/-- The spots are the boundary of the triangulation. -/
theorem isBoundary : IsBoundary (smallFaces M.triangulation.K)
    (M.collar.spotVertex M.truncation) M.collar.spotSucc :=
  M.collar.isBoundary_spotVertex M.truncation

/-- The rim is made of the edges between consecutive spots. -/
theorem rim_spots : {x : M.triangulation.K.stdRealization | ∃ s,
      (x : M.triangulation.Vertex → ℝ) ∈ closedFace {M.collar.spotVertex M.truncation s,
        M.collar.spotVertex M.truncation (M.collar.spotSucc s)}} =
    complexPart M.triangulation.R := by
  ext x
  exact ⟨fun ⟨s, hs⟩ => ⟨_, ⟨s, rfl⟩, hs⟩, fun ⟨_, ⟨s, rfl⟩, hs⟩ => ⟨s, hs⟩⟩

/-- A vertex on the rim is at a spot. -/
theorem exists_spot_eq (a : M.triangulation.Vertex)
    (ha : M.triangulation.K.vertex a ∈ complexPart M.triangulation.R) :
    ∃ s, M.collar.spotVertex M.truncation s = a := by
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := ha
  have := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hs (i := a)
    (by simp [AbstractSimplicialComplex.coe_vertex])
  rcases Finset.mem_insert.1 this with e | e
  exacts [⟨s, e.symm⟩, ⟨_, (Finset.mem_singleton.1 e).symm⟩]

/-- **The point at a spot.** -/
theorem coe_e_spotVertex (s : M.collar.Spot) (h) :
    (M.triangulation.e (M.triangulation.K.vertex (M.collar.spotVertex M.truncation s)) : X) =
      M.e ⟨M.collar.square s.1 (M.collar.spotTime s, 0), h⟩ :=
  congrArg (fun y => (M.e y : X)) (Subtype.ext (M.collar.stretch_spotVertex M.truncation s))

/-- **The trace edges cut along the band**: the truncated ones, where they lie, and the germs. -/
theorem complexPart_T_eq :
    Subtype.val '' (complexPart M.T : Set (cliqueComplex M.graph).stdRealization) =
      (fun y => (M.truncation.map y : M.Base → ℝ)) ''
          (complexPart M.triangulation.T : Set M.truncation.complex.stdRealization) ∪
        ⋃ s ∈ {s : M.collar.Spot |
            ∃ t ∈ M.triangulation.T, M.collar.spotVertex M.truncation s ∈ t},
          M.collar.square s.1 '' ((fun t : ℝ => (t * M.collar.spotTime s, t / 2)) '' Icc 0 1) := by
  refine Eq.trans ?_ (M.collar.complexPart_eq_union M.truncation M.mem_T M.corner_T M.start_le)
  ext z
  constructor
  · rintro ⟨y, ⟨u, hu, hyu⟩, rfl⟩
    exact ⟨u, hu, closedFace_eq_weights u ▸ hyu⟩
  · rintro ⟨u, hu, hz⟩
    have hzc := (closedFace_eq_weights u).symm ▸ hz
    exact ⟨⟨z, AbstractSimplicialComplex.closedFace_subset_realization _
      (Collar.edge_mem_faces M.mem_T hu).1 hzc⟩, ⟨u, hu, hzc⟩, rfl⟩

end Manifold3.Pattern.Cut.BandTriangulation

end

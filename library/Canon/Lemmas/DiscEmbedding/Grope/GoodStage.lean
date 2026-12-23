/-
Stages on which storeys can be built.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.StageMeridian
import Canon.Lemmas.DiscEmbedding.Grope.TorusTurn

/-!
# Good stages

Stages on which storeys can be built: oriented, attached, negligible, with tori dual to the
stages, the lines of their sockets and the parallels a quarter before them null-homotopic. Nothing
is asked of the removed discs, and of the tori only these lines, so the base may be all but a thin
neighbourhood of the stages.
Turning the tori keeps all of this.

## Main definitions and results

* `DiscEmbedding.TubedDiscs.IsGoodStage`: the stages.
* `DiscEmbedding.TubedDiscs.nonempty_dualToriOf_stage`: low dual tori of the discs are dual to
  the stages.
* `DiscEmbedding.TubedDiscs.IsGoodStage.of_tori`: stages all lines of whose tori are null are good.
* `DiscEmbedding.TubedDiscs.IsGoodStage.turn`: turning the tori keeps them good.
-/

open Set Complex Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
  {o : Manifold.Orientation J M}

/-- Tubed discs over `X` on whose sockets storeys can be built: oriented, with dual tori, tubes
and punctured tori off `X`, negligible stages, and with null-homotopic socket lines and parallels,
`X` not separating. -/
structure TubedDiscs.IsGoodStage {ι : Type*} (T : TubedDiscs J M ι) (X : Set M)
    (ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ))))
    (o : Manifold.Orientation J M) : Prop where
  /-- The base is closed. -/
  isClosed : IsClosed X
  /-- It does not separate the interior. -/
  isPathConnected : IsPathConnected (J.interior M \ X)
  /-- The discs have one orientation. -/
  preservesOrientation : T.PreservesOrientation ν o
  /-- The stages are attached to the base. -/
  stagesAttachedTo : T.StagesAttachedTo X
  /-- The stages have dual tori. -/
  dualTori : Nonempty (DualToriOf J X T.stage)
  /-- The tubes and the punctured tori are off the base. -/
  disjoint : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X
  /-- The lines of the sockets are null-homotopic off the base. -/
  null_core : ∀ s pq, IsNullIn (J.interior M \ X) (T.socket s pq) 0 1 0
  /-- So are their parallels a quarter before the crossing. -/
  null_parallel : ∀ (s : Bool) (pq : {pq // pq ∈ T.pairs}), IsNullIn (J.interior M \ X)
    (T.torus pq.1) ((1 + I) / 2 + (-(1 / 4) : ℝ) * if s then 1 else I) (if s then I else 1) 0
  /-- The stages are negligible. -/
  negligible : IsNegligible (J.interior M \ X) (⋃ i, T.stage i)

omit [IsManifold J 1 M] in
/-- **Low dual tori of the discs are dual to the stages**: they avoid what tubing changes. -/
theorem TubedDiscs.nonempty_dualToriOf_stage {ι : Type*} {T : TubedDiscs J M ι} {X : Set M}
    (hX : T.AttachedTo X) (htube : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (DT : DualTori J X T.toPlumbedDiscs) : Nonempty (DualToriOf J X T.stage) := by
  obtain ⟨N, hN⟩ := T.exists_forall_notMem_stagedPart hX htube DT
  refine DT.nonempty_of_low (N := N) (fun i j z w hw hm => ?_)
    fun i w hw hm => T.mem_stage_of_mem_disc hm (hN i 0 w hw)
  obtain ⟨x, hx, he⟩ | ⟨pq, h, -, hy⟩ := T.mem_stage_iff.1 hm
  · exact ⟨x, T.kept_subset_closedBall j hx, he⟩
  · exact absurd (mem_iUnion₂.2 ⟨pq, h, Or.inl hy⟩) (hN i z w hw)

/-- Stages all lines of whose tori are null-homotopic off the base are good. -/
theorem TubedDiscs.IsGoodStage.of_tori {ι : Type*} {T : TubedDiscs J M ι} {X : Set M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} (hXc : IsClosed X)
    (hc : IsPathConnected (J.interior M \ X)) (hT : T.PreservesOrientation ν o)
    (hX : T.AttachedTo X) (DT : DualTori J X T.toPlumbedDiscs)
    (htori : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X ∧
      (∀ p, T.torus pq p ∈ J.interior M \ X) ∧ ∀ c w : ℂ,
        IsNullIn (J.interior M \ X) (T.torus pq) c 1 w ∧
          IsNullIn (J.interior M \ X) (T.torus pq) c Complex.I w)
    (hneg : IsNegligible (J.interior M \ X) (⋃ i, T.stage i)) : T.IsGoodStage X ν o := by
  refine ⟨hXc, hc, hT, hX.stages, T.nonempty_dualToriOf_stage hX (fun pq h => (htori pq h).1) DT,
    fun pq h => (htori pq h).1, fun s pq => ?_, fun s pq => ?_, hneg⟩
  · obtain ⟨γ, hγ, h⟩ := show IsNullIn (J.interior M \ X) (T.torus pq.1) ((1 + I) / 2)
        (if s then 1 else I) 0 by
      cases s
      exacts [((htori _ pq.2).2.2 _ _).2, ((htori _ pq.2).2.2 _ _).1]
    exact ⟨γ, fun x => (hγ x).trans (by simp [T.socket_apply, mul_comm]), h⟩
  · cases s
    exacts [((htori _ pq.2).2.2 _ _).1, ((htori _ pq.2).2.2 _ _).2]

/-- Good stages stay good when their tori are turned. -/
theorem TubedDiscs.IsGoodStage.turn {ι : Type*} {T : TubedDiscs J M ι} {X : Set M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} (hT : T.IsGoodStage X ν o)
    (e : (ι × ℂ) × (ι × ℂ) → ℂ → ℂ) (he : ∀ pq, T.IsTorusPhase (e pq)) :
    (T.turn e he).IsGoodStage X ν o := by
  refine ⟨hT.isClosed, hT.isPathConnected, hT.preservesOrientation, hT.stagesAttachedTo, ?_,
    fun pq hpq => ?_, fun s pq => ?_, fun s pq => ?_, ?_⟩
  · rw [show (T.turn e he).stage = T.stage from funext fun i => T.stage_turn e he i]
    exact hT.dualTori
  · rw [T.tube_turn, T.punctured_turn]
    exact hT.disjoint pq hpq
  · obtain ⟨γ, hγ, h⟩ := hT.null_core s pq
    exact ⟨γ, fun x => (hγ x).trans (T.socket_turn_core e he s pq _).symm, h⟩
  · obtain ⟨γ, hγ, h⟩ := hT.null_parallel s pq
    exact ⟨γ, fun x => (hγ x).trans (by simp [T.turn_torus]), h⟩
  · simpa [T.stage_turn] using hT.negligible

end DiscEmbedding

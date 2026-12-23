import Canon.CobordismProgram.ThomZoom.Proofs.ThomStage

/-!
# The stage of the spectrum as a closed part of the Thom space of the planes

The Thom space over `θ⁻¹(Gr_d(ℝ^N))` is a closed subspace of the Thom space of the normal planes
of the values: it consists of the base point and the vectors whose value is that of a point over
`ℝ^N`.

## Main results

* `CobordismProgram.Submanifolds.mem_range_stageThom`
* `CobordismProgram.Submanifolds.isClosedEmbedding_stageThom`
-/

open Set Filter Topology

noncomputable section

namespace CobordismProgram.Submanifolds

open Theta MadsenTillmann

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))
  (N : ℕ)

/-- A value is that of a point over `ℝ^N`. -/
def IsStageValue (y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d) : Prop :=
  (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).1 ∈ MadsenTillmann.stage θ N ∧
    (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).2 =
      stageColumns θ N (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).1

/-- A point lies over `ℝ^N` when the columns of the projection onto its plane do. -/
theorem mem_stage_iff (x : X) :
    x ∈ MadsenTillmann.stage θ N ↔ ∀ m i, N ≤ i → projColumn (θ x) m i = 0 := by
  refine ⟨fun hx m i hi ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hx (projColumn_spec (θ x) m).1
    rw [← hu, TopCat.finiteCoordinates_apply, dif_neg (not_lt.2 hi)]
  · rw [← span_projColumn] at hw
    refine (Submodule.span_le.2 (range_subset_iff.2 fun m ↦ ?_)) hw
    exact ⟨WithLp.toLp 2 fun i ↦ projColumn (θ x) m i, Finsupp.ext fun i ↦ by
      rw [TopCat.finiteCoordinates_apply]
      split_ifs with hi
      · rfl
      · exact (h m i (not_lt.1 hi)).symm⟩

/-- The points over `ℝ^N` form a closed set. -/
theorem isClosed_stage : IsClosed (MadsenTillmann.stage θ N) := by
  rw [show MadsenTillmann.stage θ N = ⋂ m, ⋂ i, ⋂ _ : N ≤ i, {x | projColumn (θ x) m i = 0} from
    ext fun x ↦ by simp only [mem_iInter, mem_ofPred_eq]; exact mem_stage_iff θ N x]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_projColumn m i).comp θ.continuous) continuous_const

/-- The values of points over `ℝ^N` form a closed set. -/
theorem isClosed_isStageValue : IsClosed {y | IsStageValue θ N y} := by
  have hval : Continuous fun y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d ↦
      (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))) := continuous_subtype_val
  exact ((isClosed_stage θ N).preimage hval.fst).inter
    (isClosed_eq hval.snd ((continuous_stageColumns θ N).comp hval.fst))

variable {θ N}

/-- The image of the disc bundle of the stage. -/
theorem mem_range_stageNormalDisc {q : NormalDisc (planeMap θ (EuclideanSpace ℝ (Fin N)))} :
    q ∈ range (stageNormalDisc θ N) ↔ IsStageValue θ N q.1.1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.2.1, rfl⟩
  set x := (q.1.1.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).1
  have hq : q.1.1 = stageValue θ N ⟨x, h.1⟩ := Subtype.ext (Prod.ext rfl h.2)
  have horth : ∀ w ∈ (θ x).1, ∑ i : Fin N, q.1.2 i * w i = 0 := fun w hw ↦ by
    obtain ⟨u, rfl⟩ := h.1 hw
    have hu : u ∈ (planeMap θ _ (stageValue θ N ⟨x, h.1⟩)).toSubmodule := by
      rw [planeMap_stageValue]
      exact hw
    obtain ⟨e, rfl⟩ := hu
    have hs := (planeMap θ _ (stageValue θ N ⟨x, h.1⟩)).2.1.isSelfAdjoint.adjoint_eq
    have h0 : inner ℝ q.1.2 ((planeMap θ _ (stageValue θ N ⟨x, h.1⟩)).1 e) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hs, ← hq, q.2.1, inner_zero_left]
    rw [← h0, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [TopCat.finiteCoordinates_apply, mul_comm]
  exact ⟨⟨(x, q.1.2), h.1, horth, q.2.2⟩, Subtype.ext (Prod.ext hq.symm rfl)⟩

/-- The image of the stage: the base point and the vectors at values of points over `ℝ^N`. -/
theorem mem_range_stageThom {x : ThomPlanes (planeMap θ (EuclideanSpace ℝ (Fin N)))} :
    x ∈ range (stageThom θ N) ↔ ∀ a ∈ thomKey _ x, IsStageValue θ N a.1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, rfl⟩ a ha
    induction z using Quot.ind with
    | mk z =>
      rcases z with p | u
      · change thomKey _ (thomMk _ (stageNormalDisc θ N p)) = some a at ha
        rw [thomKey_thomMk] at ha
        split_ifs at ha
        exact Option.some.inj ha ▸ mem_range_stageNormalDisc.1 (mem_range_self p)
      · change thomKey _ (thomBase _) = some a at ha
        rw [thomKey_base] at ha
        cases ha
  induction x using Quot.ind with
  | mk z =>
    rcases z with q | u
    · by_cases hn : ‖q.1.2‖ < 1
      · obtain ⟨p, rfl⟩ := mem_range_stageNormalDisc.2
          (h q.1 (by show thomKey _ (thomMk _ q) = some q.1; rw [thomKey_thomMk, if_pos hn]))
        exact ⟨ThomSpace.mk θ p, rfl⟩
      · exact ⟨ThomSpace.base θ N, (thomMk_eq_base _ (le_antisymm q.2.2 (not_lt.1 hn))).symm⟩
    · exact ⟨ThomSpace.base θ N, rfl⟩

variable (θ N)

/-- The disc bundle of the stage is a closed part of the disc bundle of the normal planes. -/
theorem isClosedEmbedding_stageNormalDisc : IsClosedEmbedding (stageNormalDisc θ N) := by
  let g : NormalDisc (planeMap θ (EuclideanSpace ℝ (Fin N))) → X × EuclideanSpace ℝ (Fin N) :=
    fun q ↦ ((q.1.1.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).1, q.1.2)
  have hval : Continuous fun y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d ↦
      (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))) := continuous_subtype_val
  have hg : Continuous g := (hval.fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)
  refine ⟨.of_comp (stageNormalDisc θ N).continuous hg
    (show IsEmbedding fun p : Disc θ N ↦ p.1 from IsEmbedding.subtypeVal), ?_⟩
  rw [show range (stageNormalDisc θ N) = {q | IsStageValue θ N q.1.1} from
    ext fun q ↦ mem_range_stageNormalDisc]
  exact (isClosed_isStageValue θ N).preimage (continuous_fst.comp continuous_subtype_val)

/-- The Thom space of the stage is a closed part of the Thom space of the normal planes. -/
theorem isClosedEmbedding_stageThom : IsClosedEmbedding (stageThom θ N) := by
  set f := stageNormalDisc θ N
  have hf : IsClosedEmbedding f := isClosedEmbedding_stageNormalDisc θ N
  have hmk : ∀ p : Disc θ N, stageThom θ N (ThomSpace.mk θ p) = thomMk _ (f p) := fun _ ↦ rfl
  refine .of_continuous_injective_isClosedMap (stageThom θ N).continuous (fun z z' h ↦ ?_) ?_
  · -- the key and the radius recover the point
    have hz : ∀ z : ThomSpace θ N, z = ThomSpace.base θ N ∨
        ∃ p : Disc θ N, ‖p.1.2‖ < 1 ∧ z = ThomSpace.mk θ p := fun z ↦ by
      induction z using Quot.ind with
      | mk a =>
        rcases a with p | u
        · rcases p.2.2.2.lt_or_eq with hp | hp
          · exact .inr ⟨p, hp, rfl⟩
          · exact .inl (ThomSpace.mk_eq_base θ hp)
        · exact .inl rfl
    have hkey := congrArg (thomKey _) h
    rcases hz z with rfl | ⟨p, hp, rfl⟩ <;> rcases hz z' with rfl | ⟨p', hp', rfl⟩
    · rfl
    · rw [stageThom_base, thomKey_base, hmk, thomKey_thomMk,
        if_pos (show ‖(f p').1.2‖ < 1 from hp')] at hkey
      cases hkey
    · rw [stageThom_base, thomKey_base, hmk, thomKey_thomMk,
        if_pos (show ‖(f p).1.2‖ < 1 from hp)] at hkey
      cases hkey
    · rw [hmk, hmk, thomKey_thomMk, thomKey_thomMk, if_pos (show ‖(f p).1.2‖ < 1 from hp),
        if_pos (show ‖(f p').1.2‖ < 1 from hp')] at hkey
      exact congrArg _ (hf.injective (Subtype.ext (Option.some.inj hkey)))
  intro S hS
  refine (isQuotientMap_quot_mk (r := thomRel _)).isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
  · have e : Sum.inl ⁻¹' (Quot.mk (thomRel _) ⁻¹' (stageThom θ N '' S)) =
        f '' (ThomSpace.mk θ ⁻¹' S) ∪ {q | ‖q.1.2‖ = 1 ∧ ThomSpace.base θ N ∈ S} := by
      ext q
      constructor
      · rintro ⟨z, hz, hzq⟩
        change stageThom θ N z = thomMk _ q at hzq
        by_cases hq : ‖q.1.2‖ < 1
        · left
          induction z using Quot.ind with
          | mk a =>
            rcases a with p | u
            · have hk := congrArg (thomKey _) hzq
              change thomKey _ (thomMk _ (f p)) = _ at hk
              rw [thomKey_thomMk, thomKey_thomMk, if_pos hq] at hk
              split_ifs at hk
              exact ⟨p, hz, Subtype.ext (Option.some.inj hk)⟩
            · have hk := congrArg (thomKey _) hzq
              change thomKey _ (thomBase _) = _ at hk
              rw [thomKey_base, thomKey_thomMk, if_pos hq] at hk
              cases hk
        · right
          have hq1 : ‖q.1.2‖ = 1 := le_antisymm q.2.2 (not_lt.1 hq)
          refine ⟨hq1, ?_⟩
          rw [thomMk_eq_base _ hq1] at hzq
          induction z using Quot.ind with
          | mk a =>
            rcases a with p | u
            · have hk := congrArg (thomRadius _) hzq
              change ‖p.1.2‖ = 1 at hk
              rwa [← ThomSpace.mk_eq_base θ hk]
            · exact hz
      · rintro (⟨p, hp, rfl⟩ | ⟨hq, hb⟩)
        · exact ⟨_, hp, rfl⟩
        · exact ⟨_, hb, (thomMk_eq_base _ hq).symm⟩
    refine (congrArg IsClosed e).mpr ?_
    refine (hf.isClosedMap _ (hS.preimage (continuous_quot_mk.comp continuous_inl))).union ?_
    exact (isClosed_eq (continuous_norm.comp (continuous_snd.comp continuous_subtype_val))
      continuous_const).inter isClosed_const
  · exact isClosed_discrete _

end CobordismProgram.Submanifolds

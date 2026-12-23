import Canon.CobordismProgram.CobordismCategory.Proofs.Arrows.Planes
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FreeClass

/-!
# Families of objects and cobordisms with given parameters

The manifolds of cobordisms that are images of embeddings of one compact manifold form, with their
tangent planes, a family of submanifolds between the walls.  So do the cylinders over objects that
are images of embeddings of one closed manifold.

## Main results

* `ComparisonTheorems.CobordismCategory.isFamilyOn_cobordismParam`
* `ComparisonTheorems.CobordismCategory.isFamilyOn_objectParam`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open FurtherTheorems.TangentialFibration Manifold CategoryTheory ComparisonTheorems.StringFamilies
open TopCat hiding carrier
open scoped Topology ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d N : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The points of the manifold of a graph with its tangent planes. -/
theorem mem_planeGraph_iff {Gr : Set ((ℕ →₀ ℝ) × B)} {v : ℕ →₀ ℝ}
    {y : FrameSpace (ContinuousMap.id (infiniteGrassmannian d))} :
    (v, y) ∈ planeGraph θ Gr ↔ ∃ b, (v, b) ∈ Gr ∧ toFrames (ContinuousMap.id _) (θ b) = y := by
  constructor
  · rintro ⟨⟨v, b⟩, hb, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(v, b), hb, rfl⟩

/-- The member of a graph with its tangent planes at one of its points. -/
theorem graphMember_planeGraph {Gr : Set ((ℕ →₀ ℝ) × B)} (hG : InjOn Prod.fst Gr)
    {e : EuclideanSpace ℝ (Fin N)} {b : B} (h : (finiteCoordinates N e, b) ∈ Gr) :
    graphMember (ContinuousMap.id _) N (planeGraph θ Gr) e =
      some (frameValue _ N (toFrames (ContinuousMap.id _) (θ b))) := by
  refine graphMember_apply _ (mem_planeGraph_iff.2 ⟨b, h, rfl⟩) fun y' hy' ↦ ?_
  obtain ⟨b', hb', rfl⟩ := mem_planeGraph_iff.1 hy'
  obtain rfl : b = b' := (Prod.ext_iff.1 (hG h hb' rfl)).2
  rfl

/-- The points of this member. -/
theorem mem_carrier_planeGraph {Gr : Set ((ℕ →₀ ℝ) × B)} {e : EuclideanSpace ℝ (Fin N)} :
    e ∈ carrier (graphMember (ContinuousMap.id _) N (planeGraph θ Gr)) ↔
      ∃ b, (finiteCoordinates N e, b) ∈ Gr := by
  rw [mem_carrier_graphMember]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, hb, -⟩ := mem_planeGraph_iff.1 hy
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, mem_planeGraph_iff.2 ⟨b, hb, rfl⟩⟩

/-- A plane is admissible exactly for the tangent space that it is. -/
theorem isAdmissible_toFrames {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {b : B}
    (h : (θ b).1 = V.map (finiteCoordinates N)) :
    (kind (ContinuousMap.id (infiniteGrassmannian d)) N).IsAdmissible V
      (frameValue _ N (toFrames (ContinuousMap.id _) (θ b))) := by
  refine (isThetaValue_frameValue_iff _ ?_).2 h
  show (θ b).1 ≤ _
  rw [h]
  rintro _ ⟨v, -, rfl⟩
  exact ⟨v, rfl⟩

section Cobordisms

variable {k : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M] [ChartedSpace (BoundaryModel d) M]
  [IsManifold (boundaryModel d) ∞ M] [CompactSpace M] {Q : Type} [TopologicalSpace Q]
  {ψ : Q → CobordismParam θ k ε M}

/-- **The cobordisms with given parameters form a family** between their walls. -/
theorem isFamilyOn_cobordismParam (hψ : Continuous ψ)
    (hN : ∀ q, ∀ z ∈ (ψ q).cobordism.graph, z.1 ∈ LinearMap.range (finiteCoordinates (N + 1)))
    (hint : ∀ q m, (ψ q).embedding.1 m 0 ∈ Ioo (ψ q).source.time (ψ q).target.time →
      (boundaryModel d).IsInteriorPoint m) :
    IsFamilyOn (kind (ContinuousMap.id (infiniteGrassmannian d)) (N + 1)) d
      {p : EuclideanSpace ℝ (Fin (N + 1)) × Q |
        p.1 0 ∈ Ioo (ψ p.2).source.time (ψ p.2).target.time}
      fun q ↦ graphMember (ContinuousMap.id _) (N + 1) (planeGraph θ (ψ q).cobordism.graph) := by
  have hlc : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (boundaryModel d)
  have hc := continuous_cobordismParam.comp hψ
  have hf : Continuous fun q ↦ (ψ q).embedding := hc.snd.fst
  have hg : Continuous fun q ↦ (ψ q).lift := hc.snd.snd
  have hmem : ∀ q m, (finiteCoordinates (k + 1) ((ψ q).embedding.1 m), (ψ q).lift m) ∈
      (ψ q).cobordism.graph := fun q m ↦ (ψ q).range_eq.le ⟨m, rfl⟩
  have hrange : ∀ q m, finiteCoordinates (k + 1) ((ψ q).embedding.1 m) ∈
      LinearMap.range (finiteCoordinates (N + 1)) := fun q m ↦ hN q _ (hmem q m)
  have hφ : ∀ q m, finiteCoordinates (N + 1) (changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m)) =
      finiteCoordinates (k + 1) ((ψ q).embedding.1 m) := fun q m ↦
    finiteCoordinates_changeStage (hrange q m)
  have hinj : ∀ q, InjOn Prod.fst (ψ q).cobordism.graph := fun q z hz z' hz' h ↦
    Prod.ext h ((ψ q).cobordism.eq_of_mem hz (by rw [h]; exact hz'))
  have ht : ∀ q m, changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m) 0 = (ψ q).embedding.1 m 0 :=
    fun q m ↦ by
      rw [← finiteCoordinates_succ_zero, hφ, finiteCoordinates_succ_zero]
  refine isFamilyOn_of_admissible (F := EuclideanSpace ℝ (Fin d))
    (φ := fun p : M × Q ↦ changeStage (k + 1) (N + 1) ((ψ p.2).embedding.1 p.1))
    (y := fun p ↦ frameValue _ (N + 1) (toFrames (ContinuousMap.id _) (θ ((ψ p.2).lift p.1))))
    finrank_euclideanSpace_fin
    ((changeStage (k + 1) (N + 1)).continuous.comp ((continuous_eval_emb hf).comp continuous_swap))
    ((continuous_frameValue _).comp ((toFrames (ContinuousMap.id _)).continuous.comp
      (θ.continuous.comp ((hg.comp continuous_snd).eval continuous_fst)))) (fun q m m' h ↦ ?_) ?_
    (fun m q ↦ ?_) (fun p _ hp ↦ ?_) (fun m q h ↦ hasChartAt_emb hf hrange (hint q m ?_) q)
    fun m q h ↦ isAdmissible_toFrames ?_
  · exact (ψ q).embedding.2.isEmbedding.injective (finiteCoordinates_injective (k + 1)
      ((hφ q m).symm.trans ((congrArg _ h).trans (hφ q m'))))
  · have h₁ : Continuous fun p : EuclideanSpace ℝ (Fin (N + 1)) × Q ↦ p.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    exact (isOpen_lt (hc.fst.fst.comp continuous_snd) h₁).inter
      (isOpen_lt h₁ (hc.fst.snd.comp continuous_snd))
  · refine graphMember_planeGraph (hinj q) ?_
    rw [hφ]
    exact hmem q m
  · obtain ⟨b, hb⟩ := mem_carrier_planeGraph.1 hp
    obtain ⟨m, hm⟩ := (ψ p.2).range_eq.ge hb
    exact ⟨m, finiteCoordinates_injective (N + 1) ((hφ p.2 m).trans (congrArg Prod.fst hm))⟩
  · rw [← ht]
    exact h
  · rw [show carrier (graphMember (ContinuousMap.id _) (N + 1) (planeGraph θ
      (ψ q).cobordism.graph)) = {e | ∃ b, (finiteCoordinates (N + 1) e, b) ∈ (ψ q).cobordism.graph}
        from ext fun e ↦ mem_carrier_planeGraph]
    exact (ψ q).cobordism.plane_eq (hN q) (by rw [hφ]; exact hmem q m) h

end Cobordisms

section Objects

variable {k : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M] [CompactSpace M]
  {Q : Type} [TopologicalSpace Q] {ψ : Q → ObjectParam θ k M}

/-- **The cylinders over the objects with given parameters form a family** near their times. -/
theorem isFamilyOn_objectParam (hψ : Continuous ψ)
    (hN : ∀ q, ∀ z ∈ (ψ q).object.graph, z.1 ∈ LinearMap.range (finiteCoordinates (N + 1))) :
    IsFamilyOn (kind (ContinuousMap.id (infiniteGrassmannian d)) (N + 1)) d
      {p : EuclideanSpace ℝ (Fin (N + 1)) × Q | |p.1 0 - (ψ p.2).object.time| < 1}
      fun q e ↦ graphMember (ContinuousMap.id _) (N + 1) (planeGraph θ (ψ q).object.graph)
        (e + EuclideanSpace.single 0 ((ψ q).object.time - e 0)) := by
  have hlc : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 (d - 1))
  have hc := continuous_objectParam.comp hψ
  have hf : Continuous fun q ↦ (ψ q).embedding := hc.snd.fst
  have hg : Continuous fun q ↦ (ψ q).lift := hc.snd.snd
  have hmem : ∀ q m, (finiteCoordinates (k + 1) ((ψ q).embedding.1 m), (ψ q).lift m) ∈
      (ψ q).object.graph := fun q m ↦ (ψ q).range_eq.le ⟨m, rfl⟩
  have hrange : ∀ q m, finiteCoordinates (k + 1) ((ψ q).embedding.1 m) ∈
      LinearMap.range (finiteCoordinates (N + 1)) := fun q m ↦ hN q _ (hmem q m)
  have hφ : ∀ q m, finiteCoordinates (N + 1) (changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m)) =
      finiteCoordinates (k + 1) ((ψ q).embedding.1 m) := fun q m ↦
    finiteCoordinates_changeStage (hrange q m)
  have hinj : ∀ q, InjOn Prod.fst (ψ q).object.graph := fun q z hz z' hz' h ↦
    Prod.ext h ((ψ q).object.eq_of_mem hz (by rw [h]; exact hz'))
  have ht : ∀ q m, (ψ q).embedding.1 m 0 = (ψ q).object.time := fun q m ↦ by
    rw [← finiteCoordinates_succ_zero]
    exact (ψ q).object.time_eq (hmem q m)
  have ht' : ∀ q m, changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m) 0 = (ψ q).object.time :=
    fun q m ↦ by
      rw [← finiteCoordinates_succ_zero, hφ, finiteCoordinates_succ_zero, ht]
  have h₀ : ∀ q m (τ : Icc (-1 : ℝ) 1), cylinderPoint N (fun q ↦ (ψ q).embedding) ((m, τ), q) 0 =
      (ψ q).object.time + τ := fun q m τ ↦ by
    simp [cylinderPoint, ht']
  have hmove : ∀ q m (τ : Icc (-1 : ℝ) 1), cylinderPoint N (fun q ↦ (ψ q).embedding) ((m, τ), q) +
      EuclideanSpace.single 0 ((ψ q).object.time -
        cylinderPoint N (fun q ↦ (ψ q).embedding) ((m, τ), q) 0) =
          changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m) := fun q m τ ↦ by
    rw [h₀]
    ext i
    by_cases hi : i = 0 <;> simp [hi, cylinderPoint]
  have hφc : Continuous (cylinderPoint N fun q ↦ (ψ q).embedding) := by
    have h₁ : Continuous fun p : (M × Icc (-1 : ℝ) 1) × Q ↦ (ψ p.2).embedding.1 p.1.1 :=
      (continuous_eval_emb hf).comp (f := fun p : (M × Icc (-1 : ℝ) 1) × Q ↦ (p.2, p.1.1))
        (by fun_prop)
    exact ((changeStage (k + 1) (N + 1)).continuous.comp h₁).add ((PiLp.continuous_toLp 2 _).comp
      ((continuous_single 0).comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))))
  have hy : Continuous fun p : (M × Icc (-1 : ℝ) 1) × Q ↦
      frameValue (ContinuousMap.id _) (N + 1) (toFrames (ContinuousMap.id _)
        (θ ((ψ p.2).lift p.1.1))) :=
    (continuous_frameValue _).comp ((toFrames (ContinuousMap.id _)).continuous.comp
      (θ.continuous.comp ((hg.comp continuous_snd).eval (continuous_fst.comp continuous_fst))))
  have hinj' : ∀ q, Function.Injective fun p ↦
      cylinderPoint N (fun q ↦ (ψ q).embedding) (p, q) := by
    rintro q ⟨m, τ⟩ ⟨m', τ'⟩ h
    have hτ : τ = τ' := Subtype.ext (add_left_cancel ((h₀ q m τ).symm.trans
      ((congrArg (fun e : EuclideanSpace ℝ (Fin (N + 1)) ↦ e 0) h).trans (h₀ q m' τ'))))
    subst hτ
    have h' : changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m) =
        changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m') := add_right_cancel h
    exact Prod.ext ((ψ q).embedding.2.isEmbedding.injective (finiteCoordinates_injective (k + 1)
      ((hφ q m).symm.trans ((congrArg _ h').trans (hφ q m'))))) rfl
  have hW : IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) × Q | |p.1 0 - (ψ p.2).object.time| < 1} :=
    isOpen_lt (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).sub
      (hc.fst.comp continuous_snd)).abs continuous_const
  have hv : ∀ (p : M × Icc (-1 : ℝ) 1) q, graphMember (ContinuousMap.id _) (N + 1)
      (planeGraph θ (ψ q).object.graph) (cylinderPoint N (fun q ↦ (ψ q).embedding) (p, q) +
        EuclideanSpace.single 0 ((ψ q).object.time -
          cylinderPoint N (fun q ↦ (ψ q).embedding) (p, q) 0)) =
      some (frameValue _ (N + 1) (toFrames (ContinuousMap.id _) (θ ((ψ q).lift p.1)))) := by
    rintro ⟨m, τ⟩ q
    rw [hmove]
    refine graphMember_planeGraph (hinj q) ?_
    rw [hφ]
    exact hmem q m
  have hv' : ∀ p : EuclideanSpace ℝ (Fin (N + 1)) × Q, |p.1 0 - (ψ p.2).object.time| < 1 →
      (∃ b, (finiteCoordinates (N + 1) (p.1 + EuclideanSpace.single 0
        ((ψ p.2).object.time - p.1 0)), b) ∈ (ψ p.2).object.graph) →
      ∃ k, cylinderPoint N (fun q ↦ (ψ q).embedding) (k, p.2) = p.1 := by
    rintro ⟨e, q⟩ hW ⟨b, hb⟩
    obtain ⟨m, hm⟩ := (ψ q).range_eq.ge hb
    have h₁ : changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m) =
        e + EuclideanSpace.single 0 ((ψ q).object.time - e 0) :=
      finiteCoordinates_injective (N + 1) ((hφ q m).trans (congrArg Prod.fst hm))
    refine ⟨(m, ⟨e 0 - (ψ q).object.time, (abs_lt.1 hW).1.le, (abs_lt.1 hW).2.le⟩), ?_⟩
    show changeStage (k + 1) (N + 1) ((ψ q).embedding.1 m) + EuclideanSpace.single 0 _ = e
    rw [h₁]
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  have ha : ∀ (p : M × Icc (-1 : ℝ) 1) q,
      (kind (ContinuousMap.id (infiniteGrassmannian d)) (N + 1)).IsAdmissible (tangentSpan (carrier
        fun e ↦ graphMember (ContinuousMap.id _) (N + 1) (planeGraph θ (ψ q).object.graph)
          (e + EuclideanSpace.single 0 ((ψ q).object.time - e 0)))
        (cylinderPoint N (fun q ↦ (ψ q).embedding) (p, q)))
      (frameValue _ (N + 1) (toFrames (ContinuousMap.id _) (θ ((ψ q).lift p.1)))) := by
    rintro ⟨m, τ⟩ q
    refine isAdmissible_toFrames ?_
    rw [show carrier (fun e ↦ graphMember (ContinuousMap.id _) (N + 1) (planeGraph θ
      (ψ q).object.graph) (e + EuclideanSpace.single 0 ((ψ q).object.time - e 0))) =
        {e : EuclideanSpace ℝ (Fin (N + 1)) | ∃ b, (finiteCoordinates (N + 1)
          (e + EuclideanSpace.single 0 ((ψ q).object.time - e 0)), b) ∈ (ψ q).object.graph} from
      ext fun e ↦ mem_carrier_planeGraph]
    refine (ψ q).object.plane_eq (hN q) ?_
    rw [hmove, hφ]
    exact hmem q m
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hM : ∀ q : Q, IsEmpty M := fun q ↦ by
      obtain ⟨n, M', l, -, -, hM', -, hG⟩ := (ψ q).object.exists_lift
      have := isEmpty_coe_sort.2 (hM' rfl)
      exact ⟨fun m ↦ by simpa [hG, range_eq_empty] using hmem q m⟩
    exact isFamilyOn_of_admissible (F := EuclideanSpace ℝ (Fin 0))
      (φ := cylinderPoint N fun q ↦ (ψ q).embedding) finrank_euclideanSpace_fin hφc hy hinj' hW hv
      (fun p hp h ↦ hv' p hp (mem_carrier_planeGraph.1 h)) (fun p q _ ↦ (hM q).elim p.1)
      fun p q _ ↦ ha p q
  · refine isFamilyOn_of_admissible (F := EuclideanSpace ℝ (Fin (d - 1)) × ℝ)
      (φ := cylinderPoint N fun q ↦ (ψ q).embedding) ?_ hφc hy hinj' hW hv
      (fun p hp h ↦ hv' p hp (mem_carrier_planeGraph.1 h)) (fun p q h ↦ ?_) fun p q _ ↦ ha p q
    · rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
      omega
    · refine hasChartAt_cylinderPoint hf hrange (fun q m m' ↦ (ht q m).trans (ht q m').symm)
        BoundarylessManifold.isInteriorPoint (abs_lt.1 ?_) q
      have h' : |cylinderPoint N (fun q ↦ (ψ q).embedding) (p, q) 0 - (ψ q).object.time| < 1 := h
      rwa [h₀, add_sub_cancel_left] at h'

end Objects

end ComparisonTheorems.CobordismCategory

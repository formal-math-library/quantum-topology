import Canon.Lemmas.ComparisonTheorems.CobordismCategory.CompactFamilies
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Ends
import Canon.Lemmas.Links2.ManifoldSpace.Ambient
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Cobordisms near a given one

A cobordism in `ℝ × ℝ^N` is the image of a compact manifold `M` with boundary under an embedding
`j` in this space, for every `N` that is not too small. The cobordisms near it that lie in the same
space are images of embeddings of `M` near `j`.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_emb`: the embedding.
* `ComparisonTheorems.CobordismCategory.eventually_exists_emb`: the embeddings near it.
-/

open CategoryTheory CobordismProgram.Topological Filter Manifold Set TopologicalSpace Topology
open Published2.ManifoldSpace
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d N : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {M : Type} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (BoundaryModel d) M]
  [IsManifold (boundaryModel d) ∞ M]

/-- A smooth injective map with injective differentials is an embedding. -/
theorem isSmoothEmbedding_of_injective (hd : d ≤ N) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff (boundaryModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hi : Function.Injective f) (hf' : ∀ m, Function.Injective
      (mfderiv (boundaryModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f m)) :
    IsSmoothEmbedding (boundaryModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f := by
  cases d with
  | zero =>
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) M := ‹ChartedSpace (BoundaryModel 0) M›
    have : IsManifold (𝓡 0) ∞ M := ‹IsManifold (boundaryModel 0) ∞ M›
    exact isSmoothEmbedding_of_injective_mfderiv (by simp) hf hi hf'
  | succ d =>
    let _ : ChartedSpace (EuclideanHalfSpace (d + 1)) M := ‹ChartedSpace (BoundaryModel (d + 1)) M›
    have : IsManifold (𝓡∂ (d + 1)) ∞ M := ‹IsManifold (boundaryModel (d + 1)) ∞ M›
    exact HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simpa) hf hi hf'

/-- An embedding followed by an embedding of the ambient space is an embedding. -/
theorem exists_emb_ambient (hd : d ≤ N) (j : Emb (EuclideanSpace ℝ (Fin N)) (boundaryModel d) M)
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hΦ : IsAmbient univ Φ) :
    ∃ j' : Emb (EuclideanSpace ℝ (Fin N)) (boundaryModel d) M, ∀ m, j'.1 m = Φ (j.1 m) := by
  have hf : ContMDiff (boundaryModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ (Φ ∘ j.1) :=
    hΦ.contDiff.contMDiff.comp j.1.contMDiff
  have hf' (m : M) : Function.Injective
      (mfderiv (boundaryModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (Φ ∘ j.1) m) := by
    rw [((hΦ.contDiff.contMDiff.mdifferentiable (by simp) (j.1 m)).hasMFDerivAt.comp m
      (j.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt).mfderiv, mfderiv_eq_fderiv]
    exact Function.Injective.comp (g := fderiv ℝ Φ (j.1 m))
      ((injective_iff_map_eq_zero _).2 (hΦ.eq_zero_of_fderiv _)) (injective_mfderiv_emb j m)
  exact ⟨⟨⟨_, hf⟩, isSmoothEmbedding_of_injective hd hf
    (hΦ.isEmbedding.injective.comp j.2.isEmbedding.injective) hf'⟩, fun _ ↦ rfl⟩

/-- A linear map `ℝ^k → ℝ^N` that does not move the points of `ℝ^N`. -/
theorem exists_truncation (k N : ℕ) : ∃ A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N),
    ∀ e, TopCat.finiteCoordinates k e ∈ LinearMap.range (TopCat.finiteCoordinates N) →
      TopCat.finiteCoordinates N (A e) = TopCat.finiteCoordinates k e := by
  refine ⟨LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i ↦ Finsupp.lapply i.1) ∘ₗ TopCat.finiteCoordinates k), fun e he ↦ ?_⟩
  ext i
  rw [TopCat.finiteCoordinates_apply]
  split
  · rfl
  · exact (mem_range_finiteCoordinates_iff.1 he i (by omega)).symm

/-- An embedding in `ℝ^k` with values in `ℝ^N` is an embedding in `ℝ^N`. -/
theorem exists_emb_truncation (hd : d ≤ N) {k : ℕ}
    {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {j : Emb (EuclideanSpace ℝ (Fin k)) (boundaryModel d) M}
    (hA : ∀ m, TopCat.finiteCoordinates N (A (j.1 m)) = TopCat.finiteCoordinates k (j.1 m)) :
    ∃ j' : Emb (EuclideanSpace ℝ (Fin N)) (boundaryModel d) M, ∀ m, j'.1 m = A (j.1 m) := by
  have hf : ContMDiff (boundaryModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ (A ∘ j.1) :=
    A.contMDiff.comp j.1.contMDiff
  refine ⟨⟨⟨_, hf⟩, isSmoothEmbedding_of_injective hd hf (fun m m' h ↦ ?_) fun m ↦ ?_⟩, fun _ ↦ rfl⟩
  · exact j.2.isEmbedding.injective (TopCat.finiteCoordinates_injective k
      ((hA m).symm.trans ((congrArg _ h).trans (hA m'))))
  · obtain ⟨C, hC⟩ := exists_inclusion (le_max_left k N)
    obtain ⟨D, hD⟩ := exists_inclusion (le_max_right k N)
    have hCi : Function.Injective C := fun v w h ↦ TopCat.finiteCoordinates_injective k
      ((hC v).symm.trans ((congrArg _ h).trans (hC w)))
    have h : D ∘ A ∘ j.1 = C ∘ j.1 := funext fun m ↦ TopCat.finiteCoordinates_injective _
      ((hD _).trans ((hA m).trans (hC _).symm))
    have h₁ := C.hasMFDerivAt.comp m (j.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt
    have h₂ := D.hasMFDerivAt.comp m (hf.mdifferentiable (by simp) m).hasMFDerivAt
    rw [h] at h₂
    have e (v) : D (mfderiv (boundaryModel d) 𝓘(ℝ, _) (A ∘ j.1) m v) =
        C (mfderiv (boundaryModel d) 𝓘(ℝ, _) j.1 m v) :=
      DFunLike.congr_fun (hasMFDerivAt_unique h₂ h₁) v
    exact fun v w hvw ↦ injective_mfderiv_emb j m
      (hCi ((e v).symm.trans ((congrArg D hvw).trans (e w))))

/-- A cobordism in `ℝ × ℝ^N` is the image of a compact manifold under an embedding in this space.
The boundary is the part in the walls. -/
theorem exists_emb (hd : d ≤ N + 1) {f : Arrow (Obj θ)} (hf : f.left.time < f.right.time)
    (hN : ∀ z ∈ Hom.graph f.hom, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (BoundaryModel d) M)
      (_ : IsManifold (boundaryModel d) ∞ M) (_ : CompactSpace M)
      (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M) (l : C(M, B)),
      (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = Hom.graph f.hom ∧
      ∀ m, m ∈ (boundaryModel d).boundary M ↔
        j.1 m 0 = f.left.time ∨ j.1 m 0 = f.right.time := by
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id => exact absurd hf (lt_irrefl _)
  | cobordism f =>
    obtain ⟨k, M, _, _, _, _, j, l, h, -⟩ := f.exists_embedding
    obtain ⟨A, hA⟩ := exists_truncation (k + 1) (N + 1)
    have hA' (m : M) := hA (j.1 m) (hN _ (h.le ⟨m, rfl⟩))
    obtain ⟨j', hj'⟩ := exists_emb_truncation hd hA'
    have h' : (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j'.1 m), l m)) = f.graph :=
      h ▸ congrArg range (funext fun m ↦ Prod.ext ((congrArg _ (hj' m)).trans (hA' m)) rfl)
    exact ⟨M, _, _, ‹_›, ‹_›, j', l, h', f.mem_boundary_iff j' l h'⟩

/-- An embedding onto the manifold of a cobordism is a parameter of the cobordism. -/
theorem exists_param (hd : d ≤ N + 1) {f : Arrow (Obj θ)} (hf : f.left.time < f.right.time) {ε : ℝ}
    (hc : HasCollars f.left.time f.right.time ε (Prod.fst '' Hom.graph f.hom))
    (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M)
    (hj : (range fun m ↦ TopCat.finiteCoordinates (N + 1) (j.1 m)) = Prod.fst '' Hom.graph f.hom) :
    ∃ q : CobordismParam θ N ε M,
      Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) = f ∧ q.embedding = j := by
  have hN : ∀ z ∈ Hom.graph f.hom, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1)) :=
    fun z hz ↦ by
      obtain ⟨m, hm⟩ := hj.ge ⟨z, hz, rfl⟩
      exact ⟨_, hm⟩
  obtain ⟨M', _, _, _, _, j', l, h, -⟩ := exists_emb hd hf hN
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq j j' (by
    rw [hj, ← h, ← range_comp]
    rfl)
  have hl : (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l (Φ m))) =
      Hom.graph f.hom := by
    rw [← h, ← Φ.surjective.range_comp]
    exact congrArg range (funext fun m ↦ Prod.ext (hΦ m).symm rfl)
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id => exact absurd hf (lt_irrefl _)
  | cobordism f => exact ⟨⟨x, y, f, j, l.comp ⟨Φ, Φ.continuous⟩, hl, hc⟩, rfl, rfl⟩

/-- **Cobordisms near a given one are images of embeddings near a given one**, if they lie in the
same euclidean space. -/
theorem eventually_exists_emb (hd : d ≤ N + 1) {f : Arrow (Obj θ)}
    (hf : f.left.time < f.right.time)
    {j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M}
    (hj : (range fun m ↦ TopCat.finiteCoordinates (N + 1) (j.1 m)) = Prod.fst '' Hom.graph f.hom)
    {V : Set (Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M)} (hV : V ∈ 𝓝 j) :
    ∀ᶠ g : Arrow (Obj θ) in @nhds _ (arrowTopology θ) f,
      (∀ z ∈ Hom.graph g.hom, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))) →
        ∃ j' ∈ V, (range fun m ↦ TopCat.finiteCoordinates (N + 1) (j'.1 m)) =
          Prod.fst '' Hom.graph g.hom := by
  let _ := arrowTopology θ
  obtain ⟨V', hV', hVo, hjV⟩ := mem_nhds_iff.1 hV
  let U : Set (Arrow (Obj θ)) := {g | g.left.time < g.right.time ∧
    ((∀ z ∈ Hom.graph g.hom, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))) →
      ∃ j' ∈ V', (range fun m ↦ TopCat.finiteCoordinates (N + 1) (j'.1 m)) =
        Prod.fst '' Hom.graph g.hom)}
  have hU : IsOpen U := by
    refine isOpen_arrow_iff.2 ⟨fun N' M' _ _ _ _ ↦ ?_, fun N' ε _ M' _ _ _ _ ↦
      isOpen_iff_mem_nhds.2 fun q₁ hq₁ ↦ ?_⟩
    · convert isOpen_empty
      ext q
      exact iff_of_false (fun h ↦ h.1.ne rfl) id
    let S : Set (CobordismParam θ N' ε M') := {q | ∀ m, TopCat.finiteCoordinates (N' + 1)
      (q.embedding.1 m) ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))}
    have hS : IsClosed S := by
      simp only [S, mem_range_finiteCoordinates_iff, Set.ofPred_forall]
      refine isClosed_iInter fun m ↦ isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq ?_ continuous_const
      exact (continuous_apply i).comp ((continuous_coe_finiteCoordinates _).comp
        ((continuous_eval_emb continuous_cobordismParam.snd.fst).comp (Continuous.prodMk_left m)))
    have hSg (q : CobordismParam θ N' ε M') (h : ∀ z ∈ q.cobordism.graph,
        z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))) : q ∈ S :=
      fun m ↦ h _ (q.range_eq.le ⟨m, rfl⟩)
    have hg (q : CobordismParam θ N' ε M') : Prod.fst '' q.cobordism.graph =
        range fun m ↦ TopCat.finiteCoordinates (N' + 1) (q.embedding.1 m) := by
      rw [← q.range_eq, ← range_comp]
      rfl
    by_cases h₁ : q₁ ∈ S
    · obtain ⟨j₁, hj₁, hr₁⟩ := hq₁.2 fun z hz ↦ by
        obtain ⟨m, rfl⟩ := q₁.range_eq.ge hz
        exact h₁ m
      obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq j₁ q₁.embedding (hr₁.trans (hg q₁))
      obtain ⟨A, hA⟩ := exists_truncation (N' + 1) (N + 1)
      choose e he using fun q : S ↦ exists_emb_truncation hd fun m ↦ hA _ (q.2 m)
      have hec : Continuous e := continuous_emb_affine (f := fun q : S ↦ q.1.embedding)
        (continuous_cobordismParam.snd.fst.comp continuous_subtype_val) (A := fun _ ↦ A)
        continuous_const (c := 0) continuous_const fun q m ↦ by simp [he]
      let e' (q : S) : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M :=
        ⟨⟨_, (e q).1.contMDiff.comp Φ.contMDiff⟩, (e q).2.comp_diffeomorph Φ⟩
      have he' : Continuous e' := continuous_emb_comp hec Φ.contMDiff fun _ _ ↦ rfl
      have hm (q : S) (m : M) : TopCat.finiteCoordinates (N + 1) ((e' q).1 m) =
          TopCat.finiteCoordinates (N' + 1) (q.1.embedding.1 (Φ m)) :=
        (congrArg _ (he q (Φ m))).trans (hA _ (q.2 _))
      have h₀ : e' ⟨q₁, h₁⟩ = j₁ := Subtype.ext (ContMDiffMap.ext fun m ↦
        TopCat.finiteCoordinates_injective _ ((hm _ m).trans (hΦ m)))
      obtain ⟨O, hO, hOV⟩ := mem_nhds_subtype _ _ _ |>.1
        (he'.continuousAt.preimage_mem_nhds (h₀ ▸ hVo.mem_nhds hj₁))
      filter_upwards [hO] with q hq
      refine ⟨q.cobordism.time_lt, fun h ↦ ⟨e' ⟨q, hSg q h⟩, hOV (a := ⟨q, hSg q h⟩) hq, ?_⟩⟩
      refine (congrArg range (funext (hm _))).trans ((Φ.surjective.range_comp _).trans (hg q).symm)
    · filter_upwards [hS.isOpen_compl.mem_nhds h₁] with q hq
      exact ⟨q.cobordism.time_lt, fun h ↦ absurd (hSg q h) hq⟩
  exact mem_of_superset (hU.mem_nhds ⟨hf, fun _ ↦ ⟨j, hjV, hj⟩⟩) fun g hg h ↦
    (hg.2 h).imp fun j' h' ↦ ⟨hV' h'.1, h'.2⟩

/-- The cobordisms near a given one lie in one ball, if they lie in the same euclidean space. -/
theorem exists_eventually_mem_closedBall (hd : d ≤ N + 1) {f : Arrow (Obj θ)}
    (hf : f.left.time < f.right.time)
    (hN : ∀ z ∈ Hom.graph f.hom, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))) :
    ∃ R, ∀ᶠ g : Arrow (Obj θ) in @nhds _ (arrowTopology θ) f,
      (∀ z ∈ Hom.graph g.hom, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1))) →
        ∀ z ∈ Hom.graph g.hom, z.1 ∈ TopCat.finiteCoordinates (N + 1) '' Metric.closedBall 0 R := by
  obtain ⟨M, _, _, _, _, j, l, h, -⟩ := exists_emb hd hf hN
  obtain ⟨R, hR⟩ := (isCompact_range j.1.contMDiff.continuous).isBounded.exists_norm_le
  have hc : Continuous fun q : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M × M ↦
    ‖q.1.1 q.2‖ := continuous_norm.comp (continuous_eval_emb continuous_id)
  have hV := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := j)
    (P := fun j' m ↦ ‖j'.1 m‖ < R + 1) fun m _ ↦
      hc.continuousAt.eventually_lt_const ((hR _ ⟨m, rfl⟩).trans_lt (lt_add_one R))
  refine ⟨R + 1, ?_⟩
  filter_upwards [eventually_exists_emb hd hf (by rw [← h, ← range_comp]; rfl) hV] with g hg h z hz
  obtain ⟨j', hj', hr⟩ := hg h
  obtain ⟨m, hm⟩ := hr.ge ⟨z, hz, rfl⟩
  exact ⟨_, mem_closedBall_zero_iff.2 (hj' m trivial).le, hm⟩

end ComparisonTheorems.CobordismCategory

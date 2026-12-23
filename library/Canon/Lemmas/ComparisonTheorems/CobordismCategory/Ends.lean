import Canon.Lemmas.ComparisonTheorems.CobordismCategory.ArrowSpace
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Parameters
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Source and target in the cobordism category

The part of a cobordism in a wall is the image of a part of its boundary. In a continuous family of
cobordisms this part of the boundary stays the same, so the source and the target of a morphism of
`C_θ` vary continuously.

## Main results

* `ComparisonTheorems.CobordismCategory.continuous_emb_comp`: restrictions of a family of embeddings.
* `ComparisonTheorems.CobordismCategory.continuous_source`,
  `ComparisonTheorems.CobordismCategory.continuous_target`
-/

open CategoryTheory CobordismProgram.Topological Manifold Set TopologicalSpace Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {E F F' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [FiniteDimensional ℝ F'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ F H}
  {I' : ModelWithCorners ℝ F' H'} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {T : Type*} [TopologicalSpace T]

/-- In a continuous family of embeddings, the restrictions along a smooth map vary continuously. -/
theorem continuous_emb_comp {j : T → Emb E I M} (hj : Continuous j) {i : M' → M}
    (hi : ContMDiff I' I ∞ i) {j' : T → Emb E I' M'} (h : ∀ t m, (j' t).1 m = (j t).1 (i m)) :
    Continuous j' := by
  refine continuous_emb_iff.2 fun x k ↦ continuous_iff_continuousAt.2 fun ⟨t₀, p₀⟩ ↦ ?_
  let φ := extChartAt I' x
  let ψ := extChartAt I (i (φ.symm p₀))
  have hc : ContinuousOn (i ∘ φ.symm) φ.target :=
    hi.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
  obtain ⟨O, hO, hS⟩ := continuousOn_iff'.1 hc ψ.source (isOpen_extChartAt_source (I := I) _)
  have hS' {p : F'} (hp : p ∈ φ.target) : p ∈ O ↔ i (φ.symm p) ∈ ψ.source :=
    ⟨fun h ↦ (hS.ge ⟨h, hp⟩).1, fun h ↦ (hS.le ⟨h, hp⟩).1⟩
  have hT : UniqueDiffOn ℝ (φ.target ∩ O) := (uniqueDiffOn_extChartAt_target x).inter hO
  let g : F' → F := ψ ∘ i ∘ φ.symm
  have hg : ContDiffOn ℝ ∞ g (φ.target ∩ O) := by
    refine contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp
      ((hi.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).mono inter_subset_left) fun p hp ↦ ?_)
    exact (extChartAt_source I (i (φ.symm p₀))).le ((hS' hp.1).1 hp.2)
  have hgt : MapsTo g (φ.target ∩ O) ψ.target := fun p hp ↦ ψ.map_source ((hS' hp.1).1 hp.2)
  have hU : IsOpen {q : T × φ.target | q.2.1 ∈ O} := hO.preimage (by fun_prop)
  have h₀ : p₀.1 ∈ O := (hS' p₀.2).2 (mem_extChartAt_source _)
  refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨(t₀, p₀), h₀⟩)).1
    (Continuous.continuousAt ?_)
  have hv : Continuous fun q : {q : T × φ.target | q.2.1 ∈ O} ↦
      (⟨q.1.2.1, q.1.2.2, q.2⟩ : (φ.target ∩ O : Set F')) := by fun_prop
  have hp (n : ℕ) : Continuous fun q : {q : T × φ.target | q.2.1 ∈ O} ↦
      ftaylorSeriesWithin ℝ g (φ.target ∩ O) q.1.2 n :=
    (continuousOn_iff_continuous_domRestrict.1
      (hg.continuousOn_iteratedFDerivWithin (mod_cast le_top) hT)).comp hv
  have hq (n : ℕ) : Continuous fun q : {q : T × φ.target | q.2.1 ∈ O} ↦
      ftaylorSeriesWithin ℝ (⇑(j q.1.1).1 ∘ ψ.symm) ψ.target (g q.1.2) n := by
    have hgc : Continuous fun q : {q : T × φ.target | q.2.1 ∈ O} ↦ g q.1.2 :=
      (continuousOn_iff_continuous_domRestrict.1 hg.continuousOn).comp hv
    exact (continuous_emb_iff.1 hj (i (φ.symm p₀)) n).comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (hgc.subtype_mk fun q ↦ hgt ⟨q.1.2.2, q.2⟩))
  have key : Continuous fun q : {q : T × φ.target | q.2.1 ∈ O} ↦
      (ftaylorSeriesWithin ℝ (⇑(j q.1.1).1 ∘ ψ.symm) ψ.target (g q.1.2)).taylorComp
        (ftaylorSeriesWithin ℝ g (φ.target ∩ O) q.1.2) k :=
    continuous_finsetSum _ fun c _ ↦ ((c.compAlongOrderedFinpartitionL ℝ F' F E).continuous.comp
      (hq _)).eval (continuous_pi fun m ↦ hp _)
  refine key.congr fun q ↦ ?_
  have hq' : q.1.2.1 ∈ φ.target ∩ O := ⟨q.1.2.2, q.2⟩
  have h₁ : ContDiffOn ℝ ∞ (⇑(j q.1.1).1 ∘ ψ.symm) ψ.target :=
    contMDiffOn_iff_contDiffOn.1 ((j q.1.1).1.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm _))
  refine (iteratedFDerivWithin_comp (h₁ _ (hgt hq')) (hg _ hq') (uniqueDiffOn_extChartAt_target _)
    hT hq' hgt (mod_cast le_top)).symm.trans ?_
  refine (iteratedFDerivWithin_congr (fun p hp ↦ ?_) hq' k).trans
    (iteratedFDerivWithin_inter_open hO q.2)
  exact (congrArg (j q.1.1).1 (ψ.left_inv ((hS' hp.1).1 hp.2))).trans (h _ _).symm

section Ends

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)} {N : ℕ}
  {ε : ℝ} {M : Type} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (BoundaryModel d) M]
  [IsManifold (boundaryModel d) ∞ M]

/-- The part of the manifold in a wall is locally constant. -/
theorem eventually_wall_iff (q₀ : CobordismParam θ N ε M) : ∀ᶠ q in 𝓝 q₀, ∀ m,
    (q.embedding.1 m 0 = q.source.time ↔ q₀.embedding.1 m 0 = q₀.source.time) ∧
      (q.embedding.1 m 0 = q.target.time ↔ q₀.embedding.1 m 0 = q₀.target.time) := by
  have hq₀ : q₀.source.time < q₀.target.time := q₀.cobordism.time_lt
  let δ := (q₀.target.time - q₀.source.time) / 4
  have hδ : 0 < δ := div_pos (sub_pos.2 hq₀) (by norm_num)
  have h₁ : ∀ᶠ q : CobordismParam θ N ε M in 𝓝 q₀, dist q.source.time q₀.source.time < δ :=
    continuous_cobordismParam.fst.fst.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)
  have h₂ : ∀ᶠ q : CobordismParam θ N ε M in 𝓝 q₀, dist q.target.time q₀.target.time < δ :=
    continuous_cobordismParam.fst.snd.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)
  have h₃ : ∀ᶠ q : CobordismParam θ N ε M in 𝓝 q₀, ∀ m ∈ (univ : Set M),
      dist (q.embedding.1 m 0) (q₀.embedding.1 m 0) < δ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun m _ ↦ ?_
    have h : Continuous fun p : CobordismParam θ N ε M × M ↦
        dist (p.1.embedding.1 p.2 0) (q₀.embedding.1 p.2 0) :=
      ((PiLp.continuous_apply 2 _ 0).comp
        (continuous_eval_emb continuous_cobordismParam.snd.fst)).dist
          ((PiLp.continuous_apply 2 _ 0).comp
            (q₀.embedding.1.contMDiff.continuous.comp continuous_snd))
    exact h.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hδ))
  filter_upwards [h₁, h₂, h₃] with q h₁ h₂ h₃ m
  have h₃ := h₃ m trivial
  have hb := mem_boundary_iff q m
  have hb₀ := mem_boundary_iff q₀ m
  have hδ' : δ = (q₀.target.time - q₀.source.time) / 4 := rfl
  rw [Real.dist_eq, abs_lt] at h₁ h₂ h₃
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (hb₀.1 (hb.2 (.inl h))).resolve_right fun h' ↦ by linarith
  · exact (hb.1 (hb₀.2 (.inl h))).resolve_right fun h' ↦ by linarith
  · exact (hb₀.1 (hb.2 (.inr h))).resolve_left fun h' ↦ by linarith
  · exact (hb.1 (hb₀.2 (.inr h))).resolve_left fun h' ↦ by linarith

/-- An object in a cobordism that is the image of a fixed part of the manifold varies
continuously. -/
theorem continuousAt_mk_id (q₀ : CobordismParam θ N ε M) {s : CobordismParam θ N ε M → Obj θ}
    (hs : Continuous fun q ↦ (s q).time)
    (hg : ∀ q, q.cobordism.graph ∩ {p | p.1 0 = (s q).time} = (s q).graph)
    (h : ∀ᶠ q in 𝓝 q₀, ∀ m,
      q.embedding.1 m 0 = (s q).time ↔ q₀.embedding.1 m 0 = (s q₀).time) :
    @ContinuousAt _ _ _ (arrowTopology θ) (fun q ↦ Arrow.mk (𝟙 (s q))) q₀ := by
  obtain ⟨N', M', _, _, _, _, q', hq'⟩ := exists_objectParam (s q₀)
  have hr := (hg q₀).trans ((congrArg Obj.graph hq').symm.trans q'.range_eq.symm)
  have hi (m' : M') : ∃ m, TopCat.finiteCoordinates (N + 1) (q₀.embedding.1 m) =
      TopCat.finiteCoordinates (N' + 1) (q'.embedding.1 m') := by
    obtain ⟨m, hm⟩ := q₀.range_eq.ge (hr.ge ⟨m', rfl⟩).1
    exact ⟨m, congrArg Prod.fst hm⟩
  choose i hi using hi
  obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ :=
    exists_immersion_of_le (le_max_left (N + 1) (N' + 1)) q₀.embedding
  obtain ⟨g', hg₁', hg₂', hg₃', hg₄'⟩ :=
    exists_immersion_of_le (le_max_right (N + 1) (N' + 1)) q'.embedding
  have hgi (m' : M') : g (i m') = g' m' := TopCat.finiteCoordinates_injective _
    ((hg₄ _).trans ((hi m').trans (hg₄' m').symm))
  have hi₁ : ContMDiff (𝓡 (d - 1)) (boundaryModel d) ∞ i :=
    contMDiff_of_comp_eq_of_injective_mfderiv hg₁ hg₃ hg₂ hg₁' hgi
  have hi₂ : Function.Injective i := fun m m' h ↦
    hg₃' ((hgi m).symm.trans ((congrArg g h).trans (hgi m')))
  have hi₃ (m' : M') : Function.Injective (mfderiv (𝓡 (d - 1)) (boundaryModel d) i m') := by
    have h := (hg₁.mdifferentiable (by simp) (i m')).hasMFDerivAt.comp m'
      (hi₁.mdifferentiable (by simp) m').hasMFDerivAt
    rw [show g ∘ i = g' from funext hgi] at h
    exact Function.Injective.of_comp (h.mfderiv ▸ hg₂' m')
  let e (q : CobordismParam θ N ε M) : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡 (d - 1)) M' := by
    refine ⟨⟨_, q.embedding.1.contMDiff.comp hi₁⟩, isSmoothEmbedding_of_injective_mfderiv (by simp)
      (q.embedding.1.contMDiff.comp hi₁) (q.embedding.2.isEmbedding.injective.comp hi₂) fun m' ↦ ?_⟩
    have h := (q.embedding.1.contMDiff.mdifferentiable (by simp) (i m')).hasMFDerivAt.comp m'
      (hi₁.mdifferentiable (by simp) m').hasMFDerivAt
    exact h.mfderiv ▸ (injective_mfderiv_emb q.embedding (i m')).comp (hi₃ m')
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 h
  let φ (q : V) : ObjectParam θ N M' := by
    refine ⟨s q, e q, q.1.lift.comp ⟨i, hi₁.continuous⟩, ?_⟩
    rw [← hg q, ← q.1.range_eq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨m', rfl⟩
      refine ⟨⟨i m', rfl⟩, (finiteCoordinates_succ_zero _).trans ((hV q q.2 (i m')).2 ?_)⟩
      exact (finiteCoordinates_succ_zero _).symm.trans ((congrArg (· 0) (hi m')).trans
        (hr.ge ⟨m', rfl⟩).2)
    · rintro _ ⟨⟨m, rfl⟩, hm⟩
      have hm' := (hV q q.2 m).1 ((finiteCoordinates_succ_zero _).symm.trans hm)
      obtain ⟨m', hm'⟩ := hr.le ⟨q₀.range_eq.le ⟨m, rfl⟩, (finiteCoordinates_succ_zero _).trans hm'⟩
      have h₁ : i m' = m := q₀.embedding.2.isEmbedding.injective <|
        TopCat.finiteCoordinates_injective _ ((hi m').trans (congrArg Prod.fst hm'))
      exact ⟨m', h₁ ▸ rfl⟩
  have hφ : Continuous φ := continuous_induced_rng.2 <|
    (hs.comp continuous_subtype_val).prodMk <| (continuous_emb_comp
      (continuous_cobordismParam.snd.fst.comp continuous_subtype_val) hi₁ fun _ _ ↦ rfl).prodMk <|
        (ContinuousMap.continuous_precomp _).comp
          (continuous_cobordismParam.snd.snd.comp continuous_subtype_val)
  let _ := arrowTopology θ
  exact (hVo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨q₀, hqV⟩)).1
    (continuous_mk_id.comp hφ).continuousAt

/-- **The source of a morphism varies continuously.** -/
theorem continuous_source :
    Continuous[arrowTopology θ, arrowTopology θ] fun f : Arrow (Obj θ) ↦ Arrow.mk (𝟙 f.left) := by
  let _ := arrowTopology θ
  refine continuous_arrow (fun _ _ _ _ _ _ ↦ continuous_mk_id) fun _ _ _ _ _ _ _ _ ↦
    continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  exact continuousAt_mk_id q₀ continuous_cobordismParam.fst.fst (fun q ↦ q.cobordism.graph_source)
    ((eventually_wall_iff q₀).mono fun q h m ↦ (h m).1)

/-- **The target of a morphism varies continuously.** -/
theorem continuous_target :
    Continuous[arrowTopology θ, arrowTopology θ] fun f : Arrow (Obj θ) ↦ Arrow.mk (𝟙 f.right) := by
  let _ := arrowTopology θ
  refine continuous_arrow (fun _ _ _ _ _ _ ↦ continuous_mk_id) fun _ _ _ _ _ _ _ _ ↦
    continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  exact continuousAt_mk_id q₀ continuous_cobordismParam.fst.snd (fun q ↦ q.cobordism.graph_target)
    ((eventually_wall_iff q₀).mono fun q h m ↦ (h m).2)

end Ends

end ComparisonTheorems.CobordismCategory

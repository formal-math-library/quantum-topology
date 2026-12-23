import Canon.Geometry.Manifold.Bordism.Embedded
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Topology.InfiniteGrassmannian
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Continuity into spaces of smooth embeddings

The space `Emb(M, E)` carries the weak `C^∞` topology: uniform convergence of all derivatives on
compact subsets of the charts.  When the model space is finite-dimensional, a map into it is
continuous exactly when all these derivatives are jointly continuous in the parameter and in the
point of the chart.  So embeddings followed by affine maps, all depending continuously on a
parameter, are a continuous family.

## Main results

* `CobordismProgram.Topological.continuous_emb_iff`: the criterion.
* `CobordismProgram.Topological.continuous_eval_emb`: evaluation is continuous.
* `ComparisonTheorems.CobordismCategory.continuous_emb_affine`
-/

open Set Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

section Embeddings

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type v} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The target of a chart is locally compact. -/
theorem locallyCompactSpace_target (x : M) :
    LocallyCompactSpace (extChartAt I x).target := by
  have h : IsLocallyClosed (extChartAt I x).target :=
    ⟨_, _, (chartAt H x).open_target.preimage I.continuous_symm, I.isClosed_range,
      extChartAt_target I x⟩
  exact h.locallyCompactSpace

variable [IsManifold I ∞ M] {T : Type*} [TopologicalSpace T]

/-- A map into a space of embeddings is continuous if and only if all derivatives in all charts are
jointly continuous. -/
theorem continuous_emb_iff {f : T → Emb E I M} :
    Continuous f ↔ ∀ (x : M) (k : ℕ), Continuous fun p : T × (extChartAt I x).target ↦
      iteratedFDerivWithin ℝ k (⇑(f p.1).1 ∘ (extChartAt I x).symm) (extChartAt I x).target
        p.2 := by
  refine continuous_induced_rng.trans (continuous_iInf_rng.trans ⟨fun h x k ↦ ?_, fun h p ↦ ?_⟩)
  · have := locallyCompactSpace_target (I := I) x
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, continuous_induced_rng.1 (h (x, k))⟩
  · exact continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ (h p.1 p.2))

/-- Embeddings which vary continuously have jointly continuous values. -/
theorem continuous_eval_emb {f : T → Emb E I M} (hf : Continuous f) :
    Continuous fun p : T × M ↦ (f p.1).1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have h := continuous_emb_iff.1 hf p.2 0
  let g : T × (extChartAt I p.2).source → T × (extChartAt I p.2).target := fun q ↦
    (q.1, ⟨extChartAt I p.2 q.2, (extChartAt I p.2).map_source q.2.2⟩)
  have hg : Continuous g := continuous_fst.prodMk (((continuousOn_extChartAt p.2).comp_continuous
    (continuous_subtype_val.comp continuous_snd) fun q ↦ q.2.2).subtype_mk _)
  have hs : Continuous fun q : T × (extChartAt I p.2).source ↦ (f q.1).1 q.2 := by
    refine (((continuousMultilinearCurryFin0 ℝ F E).continuous.comp h).comp hg).congr fun q ↦ ?_
    exact congrArg (f q.1).1 ((extChartAt I p.2).left_inv q.2.2)
  exact (Topology.IsOpenEmbedding.id.prodMap
    (isOpen_extChartAt_source (I := I) p.2).isOpenEmbedding_subtypeVal).continuousAt_iff
      (g := fun q : T × M ↦ (f q.1).1 q.2) (x := (p.1, ⟨p.2, mem_extChartAt_source p.2⟩))|>.1
        hs.continuousAt

end Embeddings

/-- The points of `ℝ^N` are those whose further coordinates vanish. -/
theorem mem_range_finiteCoordinates_iff {N : ℕ} {p : ℕ →₀ ℝ} :
    p ∈ LinearMap.range (TopCat.finiteCoordinates N) ↔ ∀ i, N ≤ i → p i = 0 := by
  refine ⟨?_, fun h ↦ ⟨WithLp.toLp 2 fun i ↦ p i, Finsupp.ext fun i ↦ ?_⟩⟩
  · rintro ⟨e, rfl⟩ i hi
    rw [TopCat.finiteCoordinates_apply, dif_neg (not_lt.2 hi)]
  · rw [TopCat.finiteCoordinates_apply]
    split_ifs with hi
    · rfl
    · exact (h i (not_lt.1 hi)).symm

/-- The parameters for which a compact space has a given image form a closed set. -/
theorem isClosed_setOf_range_eq {M M' Q Z : Type*} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace M'] [CompactSpace M'] [TopologicalSpace Q] [TopologicalSpace Z] [T2Space Z]
    {F : Q × M → Z} (hF : Continuous F) {G : M' → Z} (hG : Continuous G) :
    IsClosed {q | range (fun m ↦ F (q, m)) = range G} := by
  have h : {q | range (fun m ↦ F (q, m)) = range G} =
      (⋂ m, {q | F (q, m) ∈ range G}) ∩ ⋂ m', Prod.fst '' {p | F p = G m'} := by
    ext q
    simp only [mem_ofPred_eq, Subset.antisymm_iff, range_subset_iff, mem_inter_iff, mem_iInter,
      mem_image, mem_range, Prod.exists, exists_and_right, exists_eq_right]
  rw [h]
  refine (isClosed_iInter fun m ↦ ?_).inter (isClosed_iInter fun m' ↦ ?_)
  · exact (isCompact_range hG).isClosed.preimage (hF.comp (Continuous.prodMk_left m))
  · exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hF continuous_const)

end CobordismProgram.Topological

namespace ComparisonTheorems.CobordismCategory

open CobordismProgram.Topological

variable {E E' F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The differentials of an embedding are injective. -/
theorem injective_mfderiv_emb (f : Emb E I M) (m : M) :
    Function.Injective (mfderiv I 𝓘(ℝ, E) f.1 m) :=
  (f.2.isImmersion.isImmersionAt m).mfderiv_injective (by simp)

/-- An embedding followed by an affine map is smooth. -/
theorem contMDiff_affine (f : Emb E I M) (A : E →L[ℝ] E') (c : E') :
    ContMDiff I 𝓘(ℝ, E') ∞ fun m ↦ A (f.1 m) + c :=
  (A.contDiff.add contDiff_const).contMDiff.comp f.1.contMDiff

/-- The differential of an embedding followed by an affine map. -/
theorem mfderiv_affine (f : Emb E I M) (A : E →L[ℝ] E') (c : E') (m : M) :
    mfderiv I 𝓘(ℝ, E') (fun m ↦ A (f.1 m) + c) m =
      A.comp (mfderiv I 𝓘(ℝ, E) f.1 m : F →L[ℝ] E) :=
  ((A.hasFDerivAt.add_const c).hasMFDerivAt.comp m
    ((f.1.contMDiff m).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

/-- The differentials of an embedding followed by an injective affine map are injective. -/
theorem injective_mfderiv_affine (f : Emb E I M) {A : E →L[ℝ] E'} (hA : Function.Injective A)
    (c : E') (m : M) :
    Function.Injective (mfderiv I 𝓘(ℝ, E') (fun m ↦ A (f.1 m) + c) m) := by
  rw [mfderiv_affine]
  exact hA.comp (injective_mfderiv_emb f m)

variable [FiniteDimensional ℝ F] {T : Type*} [TopologicalSpace T]

/-- Embeddings followed by affine maps, all depending continuously on a parameter. -/
theorem continuous_emb_affine {f : T → Emb E I M} (hf : Continuous f) {A : T → E →L[ℝ] E'}
    (hA : Continuous A) {c : T → E'} (hc : Continuous c) {g : T → Emb E' I M}
    (hg : ∀ t m, (g t).1 m = A t ((f t).1 m) + c t) : Continuous g := by
  refine continuous_emb_iff.2 fun x k ↦ ?_
  have hT := uniqueDiffOn_extChartAt_target (I := I) x
  have h₁ : Continuous fun p : T × (extChartAt I x).target ↦
      (A p.1).compContinuousMultilinearMap (iteratedFDerivWithin ℝ k
        (⇑(f p.1).1 ∘ (extChartAt I x).symm) (extChartAt I x).target p.2) :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ F) E E').continuous.comp
      (hA.comp continuous_fst)).clm_apply (continuous_emb_iff.1 hf x k)
  have h₂ : Continuous fun p : T × (extChartAt I x).target ↦ iteratedFDerivWithin ℝ k
      (fun _ : F ↦ c p.1) (extChartAt I x).target p.2 := by
    cases k with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ F E').symm.continuous.comp (hc.comp continuous_fst)
    | succ k =>
      refine continuous_const (y := 0) |>.congr fun p ↦ ?_
      rw [iteratedFDerivWithin_succ_const]
      rfl
  refine (h₁.add h₂).congr fun p ↦ ?_
  have hs : ContDiffWithinAt ℝ k (⇑(f p.1).1 ∘ (extChartAt I x).symm) (extChartAt I x).target p.2 :=
    ((contMDiffOn_iff_contDiffOn.1 ((f p.1).1.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x))) p.2 p.2.2).of_le (mod_cast le_top)
  refine (congrArg (· + _) ((A p.1).iteratedFDerivWithin_comp_left hs hT p.2.2 le_rfl).symm).trans
    ((iteratedFDerivWithin_add_apply ((A p.1).contDiff.contDiffWithinAt.comp (t := univ) _ hs
      fun _ _ ↦ trivial) contDiffWithinAt_const hT p.2.2).symm.trans ?_)
  exact congrArg (fun h : F → E' ↦ iteratedFDerivWithin ℝ k h (extChartAt I x).target p.2)
    (funext fun y ↦ (hg p.1 _).symm)

end ComparisonTheorems.CobordismCategory

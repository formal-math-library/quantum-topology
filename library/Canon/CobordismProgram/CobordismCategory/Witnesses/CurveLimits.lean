import Canon.CobordismProgram.CobordismCategory.ArrowTopology
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.CompactFamilies
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Contact
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Curves

/-!
# Curves that do not converge

In the space of morphisms of the cobordism category the curves `y = u n (t)` do not converge if the
functions `u n` tend to zero, but one of their derivatives does not.

## Main results

* `ComparisonTheorems.CobordismCategory.isClosed_iUnion_curveParam`
-/

open CategoryTheory CobordismProgram.Topological Filter Manifold Set TopologicalSpace Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- A coordinate of `ℝ^∞` on `ℝ^{N+1}`. -/
def coordinate (N i : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Finsupp.lapply i ∘ₗ TopCat.finiteCoordinates (N + 1))

variable {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M] [ChartedSpace (BoundaryModel 1) M]
  [IsManifold (boundaryModel 1) ∞ M]

/-- The parameters of the curve of a function. -/
def curveParam (u : Profile) : Set (CobordismParam (lineThrough 2) N ε M) :=
  {q | q.source.time = 0 ∧ q.target.time = 1 ∧ Prod.fst '' q.cobordism.graph = Prod.fst '' u.graph}

/-- The parameters of a curve form a closed set. -/
theorem isClosed_curveParam [CompactSpace M] (u : Profile) :
    IsClosed (curveParam u : Set (CobordismParam (lineThrough 2) N ε M)) :=
  (isClosed_eq continuous_cobordismParam.fst.fst continuous_const).inter
    ((isClosed_eq continuous_cobordismParam.fst.snd continuous_const).inter
      (isClosed_setOf_image_graph_eq u.arrow))

/-- The points of a parameter of a curve lie on the curve. -/
theorem exists_of_mem_curveParam {u : Profile} {q : CobordismParam (lineThrough 2) N ε M}
    (hq : q ∈ curveParam u) (m : M) : ∃ t : ℝ, TopCat.finiteCoordinates (N + 1) (q.embedding.1 m) =
      atTime t (Finsupp.single 0 (u.toFun t)) := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hq.2.2.le ⟨_, q.range_eq.le ⟨m, rfl⟩, rfl⟩
  exact ⟨t, ht.symm⟩

/-- Each point of the curve is a point of each of its parameters. -/
theorem exists_embedding_eq {u : Profile} {q : CobordismParam (lineThrough 2) N ε M}
    (hq : q ∈ curveParam u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ m : M,
      TopCat.finiteCoordinates (N + 1) (q.embedding.1 m) =
        atTime t (Finsupp.single 0 (u.toFun t)) := by
  obtain ⟨_, hp, h⟩ := hq.2.2.ge ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
  obtain ⟨m, rfl⟩ := q.range_eq.ge hp
  exact ⟨m, h⟩

/-- Let functions `u n` tend to zero, while their first derivative at `1/2` that does not vanish is
the one of order `k`, equal to a constant. Then their curves do not tend to another cobordism. -/
theorem isClosed_iUnion_curveParam [CompactSpace M] {u : ℕ → Profile} {c : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hc : c ≠ 0) (h₀ : ∀ n, ∀ i < k, iteratedDeriv i (u n).toFun (1 / 2) = 0)
    (h₁ : ∀ n, iteratedDeriv k (u n).toFun (1 / 2) = c)
    (hu : TendstoUniformly (fun n ↦ (u n).toFun) 0 atTop) :
    IsClosed (⋃ n, (curveParam (u n) : Set (CobordismParam (lineThrough 2) N ε M))) := by
  refine isClosed_iff_ultrafilter.2 fun q₀ 𝓕 h𝓕 hmem ↦ ?_
  by_cases h : ∃ n, curveParam (u n) ∈ 𝓕
  · exact mem_iUnion.2 (h.imp fun n hn ↦
      isClosed_iff_ultrafilter.1 (isClosed_curveParam (u n)) q₀ 𝓕 h𝓕 hn)
  exfalso
  push Not at h
  choose! ν hν using fun (q : CobordismParam (lineThrough 2) N ε M)
    (hq : q ∈ ⋃ n, curveParam (u n)) ↦ mem_iUnion.1 hq
  have hν' : Tendsto ν 𝓕 atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    have h' : ∀ᶠ q in (𝓕 : Filter (CobordismParam (lineThrough 2) N ε M)),
        ∀ i ∈ Finset.range n, q ∉ curveParam (u i) :=
      (Finset.eventually_all _).2 fun i _ ↦ Ultrafilter.compl_mem_iff_notMem.2 (h i)
    filter_upwards [h', hmem] with q hq hq'
    by_contra! hn
    exact hq _ (Finset.mem_range.2 hn) (hν q hq')
  have hj : Continuous fun q : CobordismParam (lineThrough 2) N ε M ↦ q.embedding :=
    continuous_cobordismParam.snd.fst
  have hc₁ {u : Profile} {q : CobordismParam (lineThrough 2) N ε M} (hq : q ∈ curveParam u)
      (m : M) : coordinate N 1 (q.embedding.1 m) = u.toFun (coordinate N 0 (q.embedding.1 m)) := by
    obtain ⟨t, ht⟩ := exists_of_mem_curveParam hq m
    simp [coordinate, ht, atTime_zero, atTime_succ]
  have hc₂ {u : Profile} {q : CobordismParam (lineThrough 2) N ε M} (hq : q ∈ curveParam u) (m : M)
      (i : ℕ) : coordinate N (i + 2) (q.embedding.1 m) = 0 := by
    obtain ⟨t, ht⟩ := exists_of_mem_curveParam hq m
    simp [coordinate, ht, atTime_succ]
  have hlim (m : M) (i : ℕ) : coordinate N (i + 1) (q₀.embedding.1 m) = 0 := by
    have h₂ : Tendsto (fun q : CobordismParam (lineThrough 2) N ε M ↦
        coordinate N (i + 1) (q.embedding.1 m)) 𝓕
          (𝓝 (coordinate N (i + 1) (q₀.embedding.1 m))) :=
      (((coordinate N (i + 1)).continuous.comp ((continuous_eval_emb hj).comp
        (continuous_id.prodMk continuous_const))).tendsto q₀).mono_left h𝓕
    refine tendsto_nhds_unique h₂ ?_
    cases i with
    | zero =>
      refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
      filter_upwards [hmem, hν'.eventually (Metric.tendstoUniformly_iff.1 hu δ hδ)] with q hq hq'
      rw [zero_add, hc₁ (hν q hq), dist_comm]
      exact hq' _
    | succ i => exact tendsto_const_nhds.congr' (by
        filter_upwards [hmem] with q hq using (hc₂ (hν q hq) m i).symm)
  obtain ⟨m, hm⟩ := exists_critical hj (L := coordinate N 0) (L' := coordinate N 1)
    (fun n ↦ (u n).contDiff) hk hc h₀ h₁ h𝓕 (ν := ν) (by
      filter_upwards [hmem] with q hq
      refine ⟨hc₁ (hν q hq), ?_⟩
      obtain ⟨m, hm⟩ := exists_embedding_eq (hν q hq) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      exact ⟨m, by simp [coordinate, hm, atTime_zero]⟩) (hlim · 0)
  have hd (i : ℕ) : coordinate N i (mfderiv (boundaryModel 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
      q₀.embedding.1 m (EuclideanSpace.single 0 1)) = 0 := by
    have h₂ := ((coordinate N i).hasMFDerivAt.comp m
      (q₀.embedding.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun h₂ (EuclideanSpace.single 0 1)).symm.trans ?_
    cases i with
    | zero => exact hm _
    | succ i =>
      rw [show ⇑(coordinate N (i + 1)) ∘ ⇑q₀.embedding.1 = fun _ ↦ 0 from
        funext fun m ↦ hlim m i, mfderiv_const]
      rfl
  have h₃ : EuclideanSpace.single 0 1 = (0 : EuclideanSpace ℝ (Fin 1)) :=
    injective_mfderiv_emb q₀.embedding m ((TopCat.finiteCoordinates_injective (N + 1)
      ((Finsupp.ext hd).trans (map_zero _).symm)).trans (map_zero _).symm)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h₃

end ComparisonTheorems.CobordismCategory

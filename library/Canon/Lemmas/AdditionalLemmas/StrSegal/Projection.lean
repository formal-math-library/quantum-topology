import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Orthogonal projections onto vertical tangent spaces

The vertical tangent spaces of a family of embedded bordisms have constant dimension and form a
closed family. So the orthogonal projections onto them depend continuously on the point.

## Main definitions

* `AdditionalLemmas.StrSegal.proj V`: the orthogonal projection of `ℝ^r × ℝ^d` onto the subspace `V`.

## Main results

* `AdditionalLemmas.StrSegal.continuous_proj`: the projections are continuous.
-/

open HigherBord Filter Topology

noncomputable section

namespace AdditionalLemmas.StrSegal

/-- Orthogonal projections onto subspaces of the same dimension that form a closed family depend
continuously on the subspace. -/
theorem continuous_starProjection {S E : Type*} [TopologicalSpace S] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : S → Submodule ℝ E} {n : ℕ}
    (hn : ∀ s, Module.finrank ℝ (V s) = n) (hV : IsClosed {q : S × E | q.2 ∈ V q.1}) :
    Continuous fun q : S × E => (V q.1).starProjection q.2 := by
  refine continuous_iff_ultrafilter.2 fun x g hg => ?_
  let b : ∀ s, OrthonormalBasis (Fin n) ℝ (V s) := fun s =>
    (stdOrthonormalBasis ℝ (V s)).reindex (finCongr (hn s))
  have hb : ∀ i, ∃ c, Tendsto (fun q : S × E => (b q.1 i : E)) g (𝓝 c) := fun i => by
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : E) 1).ultrafilter_le_nhds
      (g.map fun q : S × E => (b q.1 i : E)) (le_principal_iff.2 (Ultrafilter.mem_map.2
        (univ_mem' fun q => mem_closedBall_zero_iff.2 ((b q.1).orthonormal.1 i).le)))
    exact ⟨c, hc⟩
  choose c hc using hb
  have h₁ : Tendsto Prod.fst (g : Filter (S × E)) (𝓝 x.1) := (continuous_fst.tendsto x).mono_left hg
  have h₂ : Tendsto Prod.snd (g : Filter (S × E)) (𝓝 x.2) := (continuous_snd.tendsto x).mono_left hg
  have hcV : ∀ i, c i ∈ V x.1 := fun i =>
    hV.mem_of_tendsto (h₁.prodMk_nhds (hc i)) (Eventually.of_forall fun q => (b q.1 i).2)
  have ho : Orthonormal ℝ fun i => (⟨c i, hcV i⟩ : V x.1) := by
    rw [orthonormal_iff_ite]
    intro i j
    refine tendsto_nhds_unique ((hc i).inner (hc j)) (tendsto_const_nhds.congr fun q => ?_)
    exact (orthonormal_iff_ite.1 (b q.1).orthonormal i j).symm
  let B := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])).ge
  have hB : ∀ i, (B i : E) = c i := fun i => by simp [B]
  have hs : ∀ {s : S} (e : OrthonormalBasis (Fin n) ℝ (V s)) (v : E),
      (V s).starProjection v = ∑ i, inner ℝ (e i : E) v • (e i : E) := fun e v => by
    rw [Submodule.starProjection_apply, e.orthogonalProjectionOnto_apply_eq_sum]
    simp
  rw [hs B]
  simp only [hs (b _), hB]
  exact tendsto_finsetSum _ fun i _ => ((hc i).inner h₂).smul (hc i)

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The space `ℝ^r × ℝ^d` as a Euclidean space. -/
def euclid (r d : ℕ) :
    ((Fin r → ℝ) × (Fin d → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  ((LinearEquiv.sumPiEquivProdPi ℝ (Fin r) (Fin d) fun _ => ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin r ⊕ Fin d → ℝ)).symm).toContinuousLinearEquiv

/-- The Euclidean inner product of `ℝ^r × ℝ^d`. -/
theorem inner_euclid (v w : (Fin r → ℝ) × (Fin d → ℝ)) :
    inner ℝ (euclid r d v) (euclid r d w) = ∑ j, v.1 j * w.1 j + ∑ j, v.2 j * w.2 j := by
  simp [euclid, PiLp.inner_apply, mul_comm]

/-- The orthogonal projection of `ℝ^r × ℝ^d` onto a subspace. -/
def proj (V : Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ))) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
  (euclid r d).symm.toLinearMap ∘ₗ (V.map (euclid r d).toLinearMap).starProjection.toLinearMap ∘ₗ
    (euclid r d).toLinearMap

variable {V : Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ))} {v w : (Fin r → ℝ) × (Fin d → ℝ)}

/-- The image of a vector in the Euclidean space. -/
theorem euclid_proj : euclid r d (proj V v) =
    (V.map (euclid r d).toLinearMap).starProjection (euclid r d v) :=
  (euclid r d).apply_symm_apply _

/-- The projection lies in the subspace. -/
theorem proj_mem (V : Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ))) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    proj V v ∈ V := by
  obtain ⟨w, hw, h⟩ := (V.map (euclid r d).toLinearMap).starProjection_apply_mem (euclid r d v)
  rwa [← (euclid r d).injective (h.trans euclid_proj.symm)]

/-- The vectors of the subspace are their own projections. -/
theorem proj_of_mem (h : v ∈ V) : proj V v = v :=
  (euclid r d).injective (euclid_proj.trans
    (Submodule.starProjection_eq_self_iff.2 (Submodule.mem_map_of_mem h)))

/-- A vector whose projection vanishes is orthogonal to the subspace. -/
theorem sum_eq_zero_of_proj_eq_zero (h : proj V v = 0) (hw : w ∈ V) :
    ∑ j, v.1 j * w.1 j + ∑ j, v.2 j * w.2 j = 0 := by
  have h' := euclid_proj (V := V) (v := v)
  rw [h, map_zero] at h'
  rw [← inner_euclid]
  exact (Submodule.mem_orthogonal' _ _).1 ((Submodule.starProjection_apply_eq_zero_iff _).1 h'.symm)
    _ (Submodule.mem_map_of_mem hw)

/-- The projections onto the vertical tangent spaces of a family of bordisms are continuous. -/
theorem continuous_proj (σ : PBordSimplex r n d k l) :
    Continuous fun q : σ.M × ((Fin r → ℝ) × (Fin d → ℝ)) => proj (verticalSpace σ.M q.1) q.2 := by
  have hn : ∀ x : σ.M, Module.finrank ℝ
      ((verticalSpace σ.M x).map (euclid r d).toLinearMap) = n := fun x =>
    (Submodule.equivMapOfInjective _ (euclid r d).injective _).finrank_eq.symm.trans
      (σ.finrank_verticalSpace x.2)
  have hc : IsClosed {q : σ.M × EuclideanSpace ℝ (Fin r ⊕ Fin d) |
      q.2 ∈ (verticalSpace σ.M q.1).map (euclid r d).toLinearMap} := by
    refine isClosed_iff_forall_filter.2 fun q f _ hf hq => ?_
    have h : q.2 = euclid r d ((euclid r d).symm q.2) := ((euclid r d).apply_symm_apply _).symm
    rw [Set.mem_ofPred_eq, h]
    refine Submodule.mem_map_of_mem (σ.mem_verticalSpace_of_tendsto q.1.2 (f := f)
      (y := fun p => p.1.1) (v := fun p => (euclid r d).symm p.2) ?_ ?_ ?_ ?_)
    · exact ((continuous_subtype_val.comp continuous_fst).tendsto q).mono_left hq
    · exact Eventually.of_forall fun p => p.1.2
    · filter_upwards [le_principal_iff.1 hf] with p hp
      obtain ⟨v, hv, hvp⟩ := hp
      rwa [← hvp, show (euclid r d).symm ((euclid r d).toLinearMap v) = v from
        (euclid r d).symm_apply_apply v]
    · exact (((euclid r d).symm.continuous.comp continuous_snd).tendsto q).mono_left hq
  have h := continuous_starProjection hn hc
  have h' := h.comp ((continuous_fst (X := σ.M) (Y := (Fin r → ℝ) × (Fin d → ℝ))).prodMk
    ((euclid r d).continuous.comp continuous_snd))
  exact (euclid r d).symm.continuous.comp h'

end AdditionalLemmas.StrSegal

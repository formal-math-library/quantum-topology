import Canon.Geometry.Manifold.Bordism.Haloed
import Canon.Lemmas.Manifold.CodimensionZero

/-!
# Germs of halations of full dimension are open

An embedding of a neighbourhood in a halation into a manifold of the same dimension is open near
the embedded manifold, so the images of two maps of halos whose underlying maps cover the target
cover a neighbourhood of it in both halations.

* `Manifold.range_mem_nhds_of_isImmersion`: an immersion between manifolds of the same dimension
  maps onto a neighbourhood of the image of an interior point;
* `SmoothManifoldCat.CoorientedHalation.Germ.range_mem_nhds`: the same for a germ;
* `HaloedBordism.range_union_mem_nhdsSet_of_cover`: the same for two maps of halos that cover.
-/

open Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

/-- An immersion between manifolds of the same dimension maps onto a neighbourhood of the image of
an interior point. -/
theorem Manifold.range_mem_nhds_of_isImmersion {E H M E' H' N : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : IsImmersion I J ∞ f) (hd : finrank ℝ E = finrank ℝ E') {p : M}
    (hp : I.IsInteriorPoint p) : range f ∈ 𝓝 (f p) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersionAt p
  set φ := hF.domChart
  set ψ := hF.codChart
  let g : E →L[ℝ] E' :=
    (hF.equiv : (E × F) →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)
  have hg : IsOpenMap g := by
    refine g.isOpenMap ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 ?_)
    exact fun u w huw => (Prod.mk.inj (hF.equiv.injective huw)).1
  have hpφ : p ∈ φ.source := hF.mem_domChart_source
  have h0 : φ.extend I p ∈ interior (φ.extend I).target :=
    mem_interior_extend_target_of_mem_maximalAtlas (by simp)
      (IsManifold.chart_mem_maximalAtlas p) hF.domChart_mem_maximalAtlas (mem_chart_source _ p)
      hpφ (ModelWithCorners.isInteriorPoint_iff.1 hp)
  have key : ∀ u ∈ (φ.extend I).target, f ((φ.extend I).symm u) ∈ (ψ.extend J).source ∧
      ψ.extend J (f ((φ.extend I).symm u)) = g u := fun u hu => by
    have hq := (φ.extend I).map_target hu
    rw [φ.extend_source] at hq
    exact ⟨by rw [ψ.extend_source]; exact hF.source_subset_preimage_source hq,
      hF.writtenInCharts hu⟩
  have hψ : (ψ.extend J).source ∈ 𝓝 (f p) := ψ.extend_source_mem_nhds hF.mem_codChart_source
  have hp' : ψ.extend J (f p) = g (φ.extend I p) := by
    have h := (key _ (interior_subset h0)).2
    rwa [(φ.extend I).left_inv (by rwa [φ.extend_source])] at h
  have hO : ψ.extend J ⁻¹' (g '' interior (φ.extend I).target) ∈ 𝓝 (f p) :=
    ψ.continuousAt_extend hF.mem_codChart_source
      ((hg _ isOpen_interior).mem_nhds ⟨_, h0, hp'.symm⟩)
  filter_upwards [hψ, hO] with z hz ⟨u, hu, huz⟩
  have hk := key u (interior_subset hu)
  exact ⟨_, (ψ.extend J).injOn hk.1 hz (hk.2.trans huz)⟩

/-- A germ into a manifold of the dimension of the halation is open near the embedded manifold. -/
theorem SmoothManifoldCat.CoorientedHalation.Germ.range_mem_nhds {X Y : SmoothManifoldCat} {k : ℕ}
    {h : X.CoorientedHalation k} {f : X.M → Y.M} (ψ : h.Germ Y f)
    (hY : finrank ℝ Y.E = k) (x : X.M) : range ψ.toEmb.toFun ∈ 𝓝 (f x) := by
  rw [← ψ.apply_emb x]
  have h' : IsSmoothEmbedding h.Y.I Y.I ∞ (ψ.toEmb.toFun : ψ.nbhd.1 → Y.M) :=
    ψ.toEmb.isSmoothEmbedding
  exact range_mem_nhds_of_isImmersion (I := h.Y.I) (M := ψ.nbhd.1) (J := Y.I)
    h'.isImmersion (h.dim_eq.trans hY.symm)
    ((ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (I := h.Y.I) (u := ψ.nbhd.1)).2
      (ψ.nbhd.2.2 (ψ.nbhd.2.1 ⟨x, rfl⟩)))

/-- If two maps of halos cover the target, the images of their germs cover a neighbourhood of it
in both halations. -/
theorem HaloedBordism.range_union_mem_nhdsSet_of_cover {n : ℕ} {X₁ X₂ Y : SmoothManifoldCat}
    {h₁ : X₁.HaloPair n} {h₂ : X₂.HaloPair n} {h : Y.HaloPair n} {k₁ : X₁.M → Y.M}
    {k₂ : X₂.M → Y.M} (H₁ : h₁.Hom h k₁) (H₂ : h₂.Hom h k₂)
    (hc : range k₁ ∪ range k₂ = univ) :
    range H₁.low.toEmb.toFun ∪ range H₂.low.toEmb.toFun ∈ 𝓝ˢ (range h.low.emb.toFun) ∧
      range H₁.top.toEmb.toFun ∪ range H₂.top.toEmb.toFun ∈ 𝓝ˢ (range h.top.emb.toFun) := by
  constructor <;> rw [mem_nhdsSet_iff_forall] <;> rintro _ ⟨y, rfl⟩ <;>
    rcases (hc.symm ▸ mem_univ y : y ∈ range k₁ ∪ range k₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact Filter.mem_of_superset (H₁.low.range_mem_nhds h.low.dim_eq x) subset_union_left
  · exact Filter.mem_of_superset (H₂.low.range_mem_nhds h.low.dim_eq x) subset_union_right
  · exact Filter.mem_of_superset (H₁.top.range_mem_nhds h.top.dim_eq x) subset_union_left
  · exact Filter.mem_of_superset (H₂.top.range_mem_nhds h.top.dim_eq x) subset_union_right

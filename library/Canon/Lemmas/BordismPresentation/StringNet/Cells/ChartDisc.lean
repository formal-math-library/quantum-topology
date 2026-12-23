import Canon.PL.Map
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink

/-!
# Discs in a chart

Around every point of a surface small affine squares of a positive chart are discs, piecewise-linear
paths of the square give piecewise-linear paths of the surface through a disc, and a graph that
lies in an open set is a graph in that open set.

## Main results

* `BordismPresentation.StringNets.exists_chartDisc`: the discs of a chart around a point.
* `BordismPresentation.StringNets.exists_graph_inter`: a graph in an open set around it.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- An affine square in the target of a positive chart is a disc. -/
theorem isEmbeddedDisc_symm_comp {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts)
    (a : ℂ →ᵃ[ℝ] ℂ) (ha : 0 < LinearMap.det a.linear) (hae : MapsTo a unitSquare e.target)
    (hU : MapsTo (e.symm ∘ a) unitSquare U) : IsEmbeddedDisc σ U (e.symm ∘ a) where
  isPLMap := by
    refine ⟨(continuousOn_iff_continuous_domRestrict.1 <| e.continuousOn_symm.comp
      a.continuous_of_finiteDimensional.continuousOn hae), fun e' he' z hz => ?_⟩
    obtain ⟨hm, -⟩ := PL.mem_plGroupoid.1
      ((PL.plGroupoid 𝓘(ℝ, ℂ)).compatible_of_mem_maximalAtlas (σ.subset_maximalAtlas he) he')
    exact (hm (a z) ⟨hae z.2, hz⟩).comp (f' := fun q : unitSquare => a q)
      (PL.isAffineSelectionAt_of_eventually_eq_affine a (Eventually.of_forall fun _ => rfl))
      (a.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt
  injOn := by
    refine e.symm.injOn.comp (Function.Injective.injOn ?_) hae
    rw [← AffineMap.linear_injective_iff a]
    exact (LinearMap.equivOfDetNeZero a.linear ha.ne').injective
  mapsTo := hU
  positive z hz e' he' hze := by
    classical
    have hza := hae (openUnitSquare_subset hz)
    obtain ⟨u, hu, A, hA, hsel⟩ := σ.compatible e he e' he' _ ⟨e.map_target hza, hze⟩
    rw [e.right_inv hza] at hu
    refine ⟨a ⁻¹' u, a.continuous_of_finiteDimensional.continuousAt hu,
      A.image fun b => b.comp a, fun b hb => ?_, fun y hy => ?_⟩
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hb
      rw [AffineMap.comp_linear, LinearMap.det_comp]
      have := hA T hT
      simp only [Units.val_one, Int.cast_one, one_mul] at this ⊢
      exact mul_pos this ha
    · obtain ⟨b, hb, e⟩ := hsel _ hy
      exact ⟨_, Finset.mem_image_of_mem _ hb, e⟩

/-- **Discs around a point.**  A positive chart carries a compact part of the plane, moved and
shrunk onto a given point, into a given neighbourhood of it, and every affine square in that part
to a disc there. -/
theorem exists_chartDisc {p : S} {O : Set S} (hO : O ∈ 𝓝 p) {K : Set ℂ} (hK : IsCompact K)
    (c : ℂ) : ∃ g : ℂ → S, g c = p ∧ InjOn g K ∧ MapsTo g K O ∧
      ∀ a : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det a.linear → MapsTo a unitSquare K →
        IsEmbeddedDisc σ O (g ∘ a) := by
  obtain ⟨e, he, hp⟩ := σ.exists_chart p
  have hnhds : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e p) := inter_mem
    (e.open_target.mem_nhds (e.map_source hp))
    ((e.continuousAt_symm (e.map_source hp)) (by rwa [e.left_inv hp]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨R, hR⟩ := (hK.image (continuous_id.sub (continuous_const (y := c)))).isBounded
    |>.exists_norm_le
  obtain ⟨ε, hε, hεR⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (|R| + 1) < δ :=
    ⟨δ / (|R| + 2), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg R]⟩
  set L : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ (e p - ε • c) + (ε • LinearMap.id).toAffineMap with hL
  have hLK : ∀ z ∈ K, L z ∈ e.target ∩ e.symm ⁻¹' O := by
    intro z hz
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, show L z - e p = ε • (z - c) by simp [hL, smul_sub]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ((hR _ (mem_image_of_mem _ hz)).trans
      ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))) hε.le).trans_lt hεR
  have hLi : 0 < LinearMap.det L.linear := by
    simp [hL, LinearMap.det_smul]
    positivity
  refine ⟨e.symm ∘ L, ?_, ?_, fun z hz => (hLK z hz).2, fun a ha hmap => ?_⟩
  · simp [hL, e.left_inv hp]
  · refine e.symm.injOn.comp (Function.Injective.injOn ?_) fun z hz => (hLK z hz).1
    rw [← AffineMap.linear_injective_iff L]
    exact (LinearMap.equivOfDetNeZero L.linear hLi.ne').injective
  · have := isEmbeddedDisc_symm_comp (U := O) he (L.comp a) (by
      rw [AffineMap.comp_linear, LinearMap.det_comp]; exact mul_pos hLi ha)
      (fun z hz => (hLK _ (hmap hz)).1) fun z hz => (hLK _ (hmap hz)).2
    exact this

/-- A piecewise-linear path of the square gives one of the surface through a disc. -/
theorem isPLPath_comp (hd : IsEmbeddedDisc σ U h) {γ : ℝ → ℂ} (hγ : IsPLPath γ)
    (hmap : MapsTo γ (Icc (0 : ℝ) 1) unitSquare) : IsPLPath (h ∘ γ) := by
  obtain ⟨hc, hsel⟩ := hγ
  have hc' : Continuous fun t : Icc (0 : ℝ) 1 => (⟨γ t, hmap t.2⟩ : unitSquare) :=
    hc.subtype_mk _
  exact ⟨hd.isPLMap.1.comp hc', fun e he t ht =>
    (hd.isPLMap.2 e he ⟨γ t, hmap t.2⟩ ht).comp (f' := fun t : Icc (0 : ℝ) 1 =>
      (⟨γ t, hmap t.2⟩ : unitSquare))
      (hsel _ (PL.plGroupoid 𝓘(ℝ, ℂ)).id_mem_maximalAtlas t (mem_univ _)) hc'.continuousAt⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A graph that lies in an open set** is a graph in that open set. -/
theorem exists_graph_inter (G : ColouredGraph C σ U) {O : Set S} (hO : IsOpen O)
    (hGO : G.support ⊆ O) :
    ∃ G' : ColouredGraph C σ (U ∩ O), G'.toGraphData = G.toGraphData := by
  refine ⟨{ toGraphData := G.toGraphData
            vertex_injective := G.vertex_injective
            vertex_mem := fun v => ⟨G.vertex_mem v, hGO (.inl (mem_range_self v))⟩
            isPLPath := G.isPLPath
            edge_zero := G.edge_zero
            edge_one := G.edge_one
            edge_injOn := G.edge_injOn
            edge_mem := fun e t ht => ⟨⟨(G.edge_mem e t ht).1,
              hGO (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ (Ioo_subset_Icc_self ht)⟩))⟩,
              (G.edge_mem e t ht).2⟩
            edge_disjoint := G.edge_disjoint
            nodup_halfEdges := G.nodup_halfEdges
            mem_halfEdges := G.mem_halfEdges
            star := fun v => ?_ }, rfl⟩
  obtain ⟨g, hg, hs⟩ := G.star v
  have hv : g squareCentre ∈ O := hs.2.2.2.1 ▸ hGO (.inl (mem_range_self v))
  obtain ⟨r, hr, hgr, hsmall⟩ := exists_isEmbeddedDisc_homothety hg (hO.mem_nhds hv)
  exact ⟨_, ⟨hgr.isPLMap, hgr.injOn, fun z hz => ⟨hgr.mapsTo hz, (hsmall z hz).2⟩, hgr.positive⟩,
    IsStar.shrink hg.injOn hs (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr⟩

end BordismPresentation.StringNets

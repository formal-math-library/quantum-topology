/-
Gradient bounds in the charts make a family of triangles equicontinuous off the vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Equicontinuity of triangles

Triangles whose gradients, in an embedding of the target and in the two charts of the strip, are
bounded at every distance from the boundary of the chart, form an equicontinuous family on the
disc without the vertices: this is what the absence of bubbles gives.

## Main results

* `FloerAnalysis.exists_lipschitz_near_of_gradient_bound`: the bound in one chart.
* `FloerAnalysis.exists_nhds_dist_lt_of_gradient_bound`: equicontinuity at a point of a chart.
* `FloerAnalysis.equicontinuous_off_vertices`: the family is equicontinuous.
-/

open Complex Filter Set Topology Metric
open HeegaardFloer (diskExtension stripMap stripInv)

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*}

/-- Maps of the strip with gradients bounded at every distance from the boundary of an open set
are Lipschitz near each point of it, uniformly. -/
theorem exists_lipschitz_near_of_gradient_bound {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f : ι → ℝ × ℝ → W} (hdiff : ∀ i, DifferentiableOn ℝ (f i) (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hgrad : ∀ r > (0 : ℝ), ∃ M, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z r ⊆ D → ‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    ∃ δ > 0, closedBall p δ ⊆ D ∧ ∃ M, 0 ≤ M ∧ ∀ i,
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall p δ, dist (f i q) (f i p) ≤ M * dist q p := by
  obtain ⟨ρ, hρ, hρD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hp.1)
  obtain ⟨M, hM⟩ := hgrad (ρ / 2) (half_pos hρ)
  have hball : closedBall p (ρ / 2) ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hρD
  refine ⟨ρ / 2, half_pos hρ, hball, max M 0, le_max_right _ _, fun i q hq => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hK : Convex ℝ (S ∩ closedBall p (ρ / 2)) :=
    ((convex_Icc _ _).prod convex_univ).inter (convex_closedBall _ _)
  have hd : ∀ y ∈ S ∩ closedBall p (ρ / 2),
      HasFDerivWithinAt (f i) (fderivWithin ℝ (f i) S y) (S ∩ closedBall p (ρ / 2)) y :=
    fun y hy => ((differentiableWithinAt_inter' (nhdsWithin_le_nhds (hD.mem_nhds (hball hy.2)))).1
      (inter_comm D S ▸ hdiff i y ⟨hball hy.2, hy.1⟩)).hasFDerivWithinAt.mono inter_subset_left
  have hb : ∀ y ∈ S ∩ closedBall p (ρ / 2), ‖fderivWithin ℝ (f i) S y‖ ≤ max M 0 := fun y hy =>
    (hM i y hy.1 ((closedBall_subset_closedBall'
      (by linarith [mem_closedBall.1 hy.2])).trans hρD)).trans (le_max_left _ _)
  rw [dist_eq_norm, dist_eq_norm]
  exact hK.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    ⟨hp.2, mem_closedBall_self (by linarith)⟩ hq

variable {X : Type*} [MetricSpace X] [CompactSpace X] {e : X → W}

omit [NormedSpace ℝ W] in
/-- An injective continuous map of a compact space separates distant points by a fixed amount. -/
theorem exists_dist_lt_of_dist_image_lt (he : Continuous e) (hinj : Function.Injective e) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x y, dist (e x) (e y) < δ → dist x y < ε := by
  by_contra! hcon
  choose x y hxy hfar using fun n : ℕ => hcon (1 / (n + 1)) (by positivity)
  obtain ⟨⟨a, b⟩, -, φ, hφ, hlim⟩ := (isCompact_univ (X := X × X)).tendsto_subseq
    (x := fun n => (x n, y n)) fun _ => mem_univ _
  have ha := (continuous_fst.tendsto _).comp hlim
  have hb := (continuous_snd.tendsto _).comp hlim
  have h0 : dist (e a) (e b) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' (((he.tendsto a).comp ha).dist ((he.tendsto b).comp hb))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun n => (hxy (φ n)).le)
    dist_nonneg
  have h1 : ε ≤ dist a b := ge_of_tendsto' (ha.dist hb) fun n => hfar (φ n)
  rw [hinj (dist_eq_zero.1 h0), dist_self] at h1
  linarith

/-- Gradient bounds in the strip on an open set give equicontinuity at each point of the disc
over it. -/
theorem exists_nhds_dist_lt_of_gradient_bound (he : Continuous e) (hinj : Function.Injective e)
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {u : ι → C(closedBall (0 : ℂ) 1, X)}
    (hdiff : ∀ i, DifferentiableOn ℝ (e ∘ cornerForm 1 (diskExtension (u i)))
      (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hgrad : ∀ r > (0 : ℝ), ∃ M, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z r ⊆ D →
        ‖fderivWithin ℝ (e ∘ cornerForm 1 (diskExtension (u i))) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M)
    {z₀ : closedBall (0 : ℂ) 1} (hne : (z₀ : ℂ) ∉ ({-I, I} : Set ℂ))
    (hz₀ : ((stripInv z₀).re, (stripInv z₀).im) ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 z₀, ∀ i, ∀ y ∈ O, dist (u i z₀) (u i y) < ε := by
  obtain ⟨η, hη, hηε⟩ := exists_dist_lt_of_dist_image_lt he hinj hε
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set c : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun z => ((stripInv z).re, (stripInv z).im) with hc
  have hmem : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ ({-I, I} : Set ℂ) →
      c z ∈ S ∧ ∀ i, e (u i z) = (e ∘ cornerForm 1 (diskExtension (u i))) (c z) := fun z h => by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    have hn : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    refine ⟨⟨re_stripInv_mem hn h.1 h.2, mem_univ _⟩, fun i => ?_⟩
    simp only [Function.comp_apply, cornerForm, discChart, one_mul, hc, re_add_im,
      stripMap_stripInv_of_ne hn h.1 h.2]
    rw [diskExtension, dif_pos z.2]
  obtain ⟨δ, hδ, -, M, hM, hlip⟩ := exists_lipschitz_near_of_gradient_bound hD hdiff hgrad
    (p := c z₀) ⟨hz₀, (hmem z₀ hne).1⟩
  set U : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∉ ({-I, I} : Set ℂ)} with hUdef
  have hU : U ∈ 𝓝 z₀ := ((Set.toFinite ({-I, I} : Set ℂ)).isClosed.isOpen_compl.preimage
    continuous_subtype_val).mem_nhds hne
  have hcont : ContinuousAt c z₀ := by
    refine ContinuousWithinAt.continuousAt ?_ hU
    exact (continuous_re.prodMk continuous_im).continuousAt.comp_continuousWithinAt
      (ContinuousWithinAt.comp (g := stripInv) (t := closedBall (0 : ℂ) 1 \ {-I, I})
        (continuousOn_stripInv _ ⟨z₀.2, hne⟩) continuous_subtype_val.continuousWithinAt
        fun z hz => ⟨z.2, hz⟩)
  have htend : Tendsto (fun z => (M + 1) * dist (c z) (c z₀)) (𝓝 z₀) (𝓝 0) := by
    have h := (hcont.tendsto.dist (tendsto_const_nhds (x := c z₀))).const_mul (M + 1)
    rwa [dist_self, mul_zero] at h
  refine ⟨_, inter_mem (inter_mem (htend.eventually (eventually_lt_nhds hη))
    (hcont.preimage_mem_nhds (closedBall_mem_nhds _ hδ))) hU, fun i y hy => hηε _ _ ?_⟩
  rw [(hmem y hy.2).2 i, (hmem z₀ hne).2 i, dist_comm]
  refine lt_of_le_of_lt (hlip i _ ⟨(hmem y hy.2).1, hy.1.2⟩) (lt_of_le_of_lt ?_ hy.1.1)
  exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

/-- **Equicontinuity off the vertices.**  A family of triangles with gradient bounds in the two
charts of the strip is equicontinuous on the disc without the vertices. -/
theorem equicontinuous_off_vertices (he : Continuous e) (hinj : Function.Injective e)
    {u : ι → C(closedBall (0 : ℂ) 1, X)}
    (hdiff : ∀ i, DifferentiableOn ℝ (e ∘ cornerForm 1 (diskExtension (u i)))
      ((upperDomain ∪ lowerDomain) ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hup : ∀ r > (0 : ℝ), ∃ M, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z r ⊆ upperDomain →
        ‖fderivWithin ℝ (e ∘ cornerForm 1 (diskExtension (u i))) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M)
    (hlow : ∀ r > (0 : ℝ), ∃ M, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z r ⊆ lowerDomain →
        ‖fderivWithin ℝ (e ∘ cornerForm 1 (diskExtension (u i))) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M) :
    Equicontinuous fun i (z : {z : closedBall (0 : ℂ) 1 //
      (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)}) => u i z.1 := by
  intro z₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hv := z₀.2
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv
  have hne : (z₀.1 : ℂ) ∉ ({-I, I} : Set ℂ) := by simp [hv.1, hv.2.2]
  obtain ⟨p, hpS, hpD, hpz⟩ :=
    exists_mem_upper_or_lower (mem_closedBall_zero_iff.1 z₀.1.2) z₀.2
  have hcp : ((stripInv z₀.1).re, (stripInv z₀.1).im) = p := by
    have h := congrArg stripInv hpz
    rw [discChart, one_mul, stripInv_stripMap (by simpa using hpS.1)] at h
    simp only [← h, re_coord, im_coord, Prod.mk.eta]
  obtain ⟨O, hO, hlt⟩ : ∃ O ∈ 𝓝 z₀.1, ∀ i, ∀ y ∈ O, dist (u i z₀.1) (u i y) < ε := by
    rcases hpD with h | h
    · exact exists_nhds_dist_lt_of_gradient_bound he hinj isOpen_upperDomain
        (fun i => (hdiff i).mono (inter_subset_inter_left _ subset_union_left)) hup hne
        (hcp ▸ h) hε
    · exact exists_nhds_dist_lt_of_gradient_bound he hinj isOpen_lowerDomain
        (fun i => (hdiff i).mono (inter_subset_inter_left _ subset_union_right)) hlow hne
        (hcp ▸ h) hε
  filter_upwards [continuous_subtype_val.continuousAt hO] with z hz i
  exact hlt i _ hz

end FloerAnalysis

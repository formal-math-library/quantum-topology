/-
Sets covered by countably many images of lower-dimensional spaces.
-/
import Canon.Lemmas.Manifold.ComplementCurves
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Small sets

A set covered by countably many continuously differentiable images of open subsets of a space of
dimension `k` has null image under every continuously differentiable map into a space of dimension
greater than `k`, and, on a manifold of dimension greater than `k + 1`, leaves every open
preconnected set without boundary points preconnected.

## Main results

* `Goldman.CompactErgodicity.measure_image_eq_zero_of_subset_iUnion_image`: null images.
* `Goldman.CompactErgodicity.isPreconnected_sdiff_of_subset_iUnion_image`: connected complements.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

namespace Goldman.CompactErgodicity

section VectorSpace

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {ι : Type*} [Countable ι]

omit [FiniteDimensional ℝ X] in
/-- Countably many continuously differentiable images of open subsets of a space have at most its
dimension as Hausdorff dimension. -/
theorem dimH_iUnion_image_le {f : ι → P → X} {D : ι → Set P} (hD : ∀ i, IsOpen (D i))
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (D i)) : dimH (⋃ i, f i '' D i) ≤ finrank ℝ P := by
  rw [dimH_iUnion]
  refine iSup_le fun i => (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans
    ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank P))
  obtain ⟨C, t, ht, hlip⟩ :=
    ((hf i q hq).contDiffAt ((hD i).mem_nhds hq)).exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩

/-- In a convex open set of dimension more than one above that of the parameters the points outside
countably many images form a preconnected set. -/
theorem isPreconnected_convex_sdiff_of_subset_iUnion_image {B : Set X} (hB : Convex ℝ B)
    (hBo : IsOpen B) (hdim : finrank ℝ P + 1 < finrank ℝ X) {G : Set X} {f : ι → P → X}
    {D : ι → Set P} (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContDiffOn ℝ 1 (f i) (D i))
    (hG : G ∩ B ⊆ ⋃ i, f i '' D i) : IsPreconnected (B \ G) := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  -- the points from which the segment to `c` may meet the images
  let cone : X → ι → ℝ × P → X := fun c i u => c + u.1 • (f i u.2 - c)
  have hcone : ∀ c i, ContDiffOn ℝ 1 (cone c i) (univ ×ˢ D i) := fun c i =>
    contDiffOn_const.add (contDiff_fst.contDiffOn.smul
      (((hf i).comp contDiff_snd.contDiffOn fun u hu => hu.2).sub contDiffOn_const))
  have hd : Dense (⋃ j : ι ⊕ ι, Sum.elim (cone p) (cone q) j ''
      Sum.elim (fun i => univ ×ˢ D i) (fun i => univ ×ˢ D i) j)ᶜ :=
    Skein.dense_compl_iUnion_image_of_contDiffOn
      (by rintro (i | i) <;> exact isOpen_univ.prod (hD i))
      (by rintro (i | i) <;> exact hcone _ i)
      (by simpa [finrank_prod, add_comm] using hdim)
  obtain ⟨r, hr, hrn⟩ := hd.inter_open_nonempty B hBo ⟨p, hp.1⟩
  simp only [iUnion_sum, mem_compl_iff, mem_union, not_or, Sum.elim_inl, Sum.elim_inr] at hrn
  have hseg : ∀ c ∈ B \ G, r ∉ ⋃ i, cone c i '' univ ×ˢ D i → segment ℝ c r ⊆ B \ G := by
    intro c hc h x hx
    refine ⟨hB.segment_subset hc.1 hr hx, fun hxG => ?_⟩
    obtain ⟨i, s, hs, hsx⟩ := mem_iUnion.1 (hG ⟨hxG, hB.segment_subset hc.1 hr hx⟩)
    rw [segment_eq_image'] at hx
    obtain ⟨a, -, rfl⟩ := hx
    rcases eq_or_ne a 0 with rfl | ha
    · exact hc.2 (by simpa using hxG)
    · exact h (mem_iUnion.2 ⟨i, (a⁻¹, s), ⟨mem_univ _, hs⟩,
        by simp only [cone, hsx, add_sub_cancel_left, inv_smul_smul₀ ha, add_sub_cancel]⟩)
  exact ⟨segment ℝ p r ∪ segment ℝ q r, union_subset (hseg p hp hrn.1) (hseg q hq hrn.2),
    Or.inl (left_mem_segment ℝ p r), Or.inr (left_mem_segment ℝ q r),
    ((convex_segment p r).isPreconnected).union r (right_mem_segment ℝ p r)
      (right_mem_segment ℝ q r) (convex_segment q r).isPreconnected⟩

end VectorSpace

section Manifold

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Countable ι] {f : ι → P → M} {D : ι → Set P}

/-- **Small sets have null images**: a set covered by countably many continuously differentiable
images of open subsets of a space `P` has null image under every map, continuously differentiable
on an open set around it, into a space of larger dimension than `P`. -/
theorem measure_image_eq_zero_of_subset_iUnion_image {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [μ.IsAddHaarMeasure] (hdim : finrank ℝ P < finrank ℝ Y)
    (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContMDiffOn 𝓘(ℝ, P) I 1 (f i) (D i))
    {g : M → Y} {O : Set M} (hO : IsOpen O) (hg : ContMDiffOn I 𝓘(ℝ, Y) 1 g O) {s : Set M}
    (hsO : s ⊆ O) (hs : s ⊆ ⋃ i, f i '' D i) : μ (g '' s) = 0 := by
  have hopen : ∀ i, IsOpen (D i ∩ f i ⁻¹' O) := fun i =>
    (hf i).continuousOn.isOpen_inter_preimage (hD i) hO
  have hgf : ∀ i, ContDiffOn ℝ 1 (g ∘ f i) (D i ∩ f i ⁻¹' O) := fun i =>
    contMDiffOn_iff_contDiffOn.1 (hg.comp ((hf i).mono inter_subset_left) fun _ h => h.2)
  have hsub : g '' s ⊆ ⋃ i, (g ∘ f i) '' (D i ∩ f i ⁻¹' O) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, q, hq, hqy⟩ := mem_iUnion.1 (hs hy)
    exact mem_iUnion.2 ⟨i, q, ⟨hq, mem_preimage.2 (hqy ▸ hsO hy)⟩, congrArg g hqy⟩
  have hlt : dimH (g '' s) < (finrank ℝ Y : NNReal) :=
    ((dimH_mono hsub).trans (dimH_iUnion_image_le hopen hgf)).trans_lt
      (by exact_mod_cast hdim)
  rw [Measure.isAddLeftInvariant_eq_smul μ (μH[(finrank ℝ Y : ℝ)]), Measure.smul_apply]
  rw [show μH[(finrank ℝ Y : ℝ)] (g '' s) = 0 by
    simpa using hausdorffMeasure_of_dimH_lt hlt, smul_zero]

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- **Small sets do not disconnect**: an open preconnected set of interior points of a manifold
stays preconnected without a set that is covered there by countably many continuously
differentiable images of open subsets of a space of dimension at most its own less two. -/
theorem isPreconnected_sdiff_of_subset_iUnion_image (hdim : finrank ℝ P + 1 < finrank ℝ E)
    {V G : Set M} (hV : IsOpen V) (hVc : IsPreconnected V) (hVi : ∀ x ∈ V, I.IsInteriorPoint x)
    (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContMDiffOn 𝓘(ℝ, P) I 1 (f i) (D i))
    (hG : G ∩ V ⊆ ⋃ i, f i '' D i) : IsPreconnected (V \ G) := by
  refine hVc.sdiff_of_forall_exists_nhds fun z hz U hU => ?_
  have h1 : (extChartAt I z).target ∈ 𝓝 (extChartAt I z z) := by
    have h := extChartAt_target_mem_nhdsWithin (I := I) z
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint (hVi z hz.1))] at h
  have h2 : (extChartAt I z).symm ⁻¹' (U ∩ V) ∈ 𝓝 (extChartAt I z z) :=
    extChartAt_preimage_mem_nhds (inter_mem hU (hV.mem_nhds hz.1))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
  set B := Metric.ball (extChartAt I z z) r
  set W := (extChartAt I z).symm '' B with hW
  have hWo : IsOpen W := by
    rw [hW, (extChartAt I z).symm_image_eq_source_inter_preimage fun y hy => (hball hy).1]
    exact (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hDo : ∀ i, IsOpen (D i ∩ f i ⁻¹' W) := fun i =>
    (hf i).continuousOn.isOpen_inter_preimage (hD i) hWo
  have hWs : W ⊆ (extChartAt I z).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I z).map_target (hball hy).1
  have hcs : ∀ i, ContDiffOn ℝ 1 (extChartAt I z ∘ f i) (D i ∩ f i ⁻¹' W) := fun i =>
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp ((hf i).mono inter_subset_left)
      fun s hs => by simpa only [extChartAt_source, mem_preimage] using hWs hs.2)
  have hGB : (extChartAt I z).symm ⁻¹' G ∩ B ⊆
      ⋃ i, (extChartAt I z ∘ f i) '' (D i ∩ f i ⁻¹' W) := by
    intro y hy
    obtain ⟨i, s, hs, hsy⟩ := mem_iUnion.1 (hG ⟨hy.1, (hball hy.2).2.2⟩)
    exact mem_iUnion.2 ⟨i, s, ⟨hs, mem_preimage.2 (hsy ▸ mem_image_of_mem _ hy.2)⟩,
      (congrArg (extChartAt I z) hsy).trans ((extChartAt I z).right_inv (hball hy.2).1)⟩
  have hWV : W ∩ V = W := inter_eq_left.2 fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hball hy).2.2
  have himg : W \ G = (extChartAt I z).symm '' (B \ (extChartAt I z).symm ⁻¹' G) := by
    rw [image_sdiff_preimage]
  refine ⟨W, hWo.mem_nhds ⟨_, Metric.mem_ball_self hr, extChartAt_to_inv z⟩,
    fun x ⟨y, hy, h⟩ => h ▸ (hball hy).2.1, ?_, ?_⟩ <;> rw [hWV, himg]
  · exact (isPreconnected_convex_sdiff_of_subset_iUnion_image (convex_ball _ r)
      Metric.isOpen_ball hdim hDo hcs hGB).image _
        ((continuousOn_extChartAt_symm z).mono fun y hy => (hball hy.1).1)
  · obtain ⟨y, hy, hyn⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hDo hcs
      (Nat.lt_of_succ_lt hdim)).inter_open_nonempty B Metric.isOpen_ball
      ⟨_, Metric.mem_ball_self hr⟩
    exact ⟨_, mem_image_of_mem _ ⟨hy, fun hG' => hyn (hGB ⟨hG', hy⟩)⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A set covered by countably many continuously differentiable images of open subsets of a space
of smaller dimension has dense complement among the interior points. -/
theorem mem_closure_compl_of_subset_iUnion_image [FiniteDimensional ℝ E]
    (hdim : finrank ℝ P < finrank ℝ E) (hD : ∀ i, IsOpen (D i))
    (hf : ∀ i, ContMDiffOn 𝓘(ℝ, P) I 1 (f i) (D i)) {G : Set M} (hG : G ⊆ ⋃ i, f i '' D i)
    {x : M} (hx : I.IsInteriorPoint x) : x ∈ closure Gᶜ := by
  rw [mem_closure_iff_nhds]
  intro U hU
  have h1 : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) := by
    have h := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)] at h
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem h1 (extChartAt_preimage_mem_nhds (I := I) hU))
  have hDo : ∀ i, IsOpen (D i ∩ f i ⁻¹' (extChartAt I x).source) := fun i =>
    (hf i).continuousOn.isOpen_inter_preimage (hD i) (isOpen_extChartAt_source x)
  have hcs : ∀ i, ContDiffOn ℝ 1 (extChartAt I x ∘ f i)
      (D i ∩ f i ⁻¹' (extChartAt I x).source) := fun i =>
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp ((hf i).mono inter_subset_left)
      fun s hs => by simpa only [extChartAt_source, mem_preimage] using hs.2)
  obtain ⟨y, hy, hyn⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hDo hcs
    hdim).inter_open_nonempty (Metric.ball _ r) Metric.isOpen_ball ⟨_, Metric.mem_ball_self hr⟩
  refine ⟨(extChartAt I x).symm y, (hball hy).2, fun h => hyn ?_⟩
  obtain ⟨i, q, hq, hqy⟩ := mem_iUnion.1 (hG h)
  have hsrc : f i q ∈ (extChartAt I x).source :=
    hqy ▸ (extChartAt I x).map_target (hball hy).1
  exact mem_iUnion.2 ⟨i, q, ⟨hq, hsrc⟩,
    (congrArg (extChartAt I x) hqy).trans ((extChartAt I x).right_inv (hball hy).1)⟩

end Manifold

end Goldman.CompactErgodicity

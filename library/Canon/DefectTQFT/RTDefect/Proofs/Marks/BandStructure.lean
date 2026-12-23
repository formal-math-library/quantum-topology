/-
Smooth structures on open surfaces in which given bands are smooth.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.PlanarDomain.PolarDiffeo
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth structures with smooth bands

An open part of a topological surface under a compact set and the closed parts of disjoint bands
has a smooth structure in which the bands are smooth.

## Main results

* `FieldTheoryResults.RTDefect.exists_isManifold_bands`
-/

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The round polar band, as a partial diffeomorphism of the cylinder into the plane. -/
private def roundBand : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) (Circle × ℝ) ℂ ∞ where
  toFun q := PlanarDomain.polarPartialDiffeomorph 0 one_pos q.swap
  invFun z := ((PlanarDomain.polarPartialDiffeomorph 0 one_pos).toPartialEquiv.symm z).swap
  source := univ
  target := (PlanarDomain.polarPartialDiffeomorph 0 one_pos).target
  map_source' q _ := (PlanarDomain.polarPartialDiffeomorph 0 one_pos).map_source (mem_univ _)
  map_target' _ _ := mem_univ _
  left_inv' q _ := congrArg Prod.swap
    ((PlanarDomain.polarPartialDiffeomorph 0 one_pos).left_inv (mem_univ q.swap))
  right_inv' z hz := by
    show PlanarDomain.polarPartialDiffeomorph 0 one_pos (Prod.swap (Prod.swap _)) = z
    rw [Prod.swap_swap]
    exact (PlanarDomain.polarPartialDiffeomorph 0 one_pos).right_inv hz
  open_source := isOpen_univ
  open_target := (PlanarDomain.polarPartialDiffeomorph 0 one_pos).open_target
  contMDiffOn_toFun := (PlanarDomain.polarPartialDiffeomorph 0 one_pos).contMDiffOn_toFun.comp
    (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn fun _ _ => mem_univ _
  contMDiffOn_invFun := (contMDiff_snd.prodMk contMDiff_fst).comp_contMDiffOn
    (PlanarDomain.polarPartialDiffeomorph 0 one_pos).contMDiffOn_invFun

/-- A smooth family of charts over an open part gives it a smooth structure, for which maps that
read regularly in a chart of the family are regular. -/
private theorem exists_isManifold_of_family {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (OpenPartialHomeomorph X ℂ)} (h𝒜 : Canon.IsSmoothFamily 𝒜) {W : Opens X}
    (hcov : ∀ x : W, ∃ χ ∈ 𝒜, (x : X) ∈ χ.source) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) W, IsManifold (𝓡 2) ∞ W ∧
      ∀ χ ∈ 𝒜, ∀ (g : Circle × ℝ → W) (p : Circle × ℝ), (g p : X) ∈ χ.source →
        (∀ᶠ q in 𝓝 p, (g q : X) ∈ χ.source) ∧
          IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (fun q => χ (g q : X)) p →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ g p := by
  rcases isEmpty_or_nonempty W with hemp | hne
  · exact ⟨ChartedSpace.empty _ _, inferInstance, fun _ _ g p => isEmptyElim (g p)⟩
  set r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let to2 : OpenPartialHomeomorph X ℂ → OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2)) :=
    fun c => (c.subtypeRestr hne).trans r.toHomeomorph.toOpenPartialHomeomorph
  choose χ hχ hxχ using hcov
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) W :=
    { atlas := to2 '' 𝒜
      chartAt := fun x => to2 (χ x)
      mem_chart_source := fun x => by simp [to2, hxχ x]
      chart_mem_atlas := fun x => mem_image_of_mem _ (hχ x) }
  have hto2 : ∀ (c : OpenPartialHomeomorph X ℂ) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ (to2 c).target → r.symm z ∈ c.target ∧ ((to2 c).symm z : X) = c.symm (r.symm z) := by
    intro c z hz
    have h1 : r.symm z ∈ (c.subtypeRestr hne).target := by simpa [to2] using hz
    exact ⟨c.subtypeRestr_target_subset hne h1,
      (c.subtypeRestr_symm_eqOn hne h1).symm⟩
  have hM : IsManifold (𝓡 2) ∞ W := by
    refine isManifold_of_contDiffOn (𝓡 2) ∞ W ?_
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩ z hz
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, id_eq] at hz
    obtain ⟨hz₁, hz₂⟩ := hz
    obtain ⟨hz₁', hv⟩ := hto2 c z hz₁
    have hz₂' : c.symm (r.symm z) ∈ c'.source := hv ▸ (by simpa [to2] using hz₂)
    have hreg := h𝒜 c' hc' _ hz₂' c hc (c.map_target hz₁')
    rw [c.right_inv hz₁'] at hreg
    refine ((r.contDiff.contDiffAt.comp z (hreg.contDiffAt.comp z r.symm.contDiff.contDiffAt)
      ).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(to2 c).open_target.mem_nhds hz₁] with w hw
    show r (c' ((to2 c).symm w : X)) = r (c' (c.symm (r.symm w)))
    rw [(hto2 c w hw).2]
  refine ⟨cs, hM, fun c hc g p hp hg => ?_⟩
  have hmax : to2 c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ W :=
    IsManifold.subset_maximalAtlas (mem_image_of_mem _ hc)
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) W ∞ :=
    { toPartialEquiv := (to2 c).symm.toPartialEquiv
      open_source := (to2 c).open_target
      open_target := (to2 c).open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hmax
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hmax }
  have hsrc : ∀ x : W, (x : X) ∈ c.source → x ∈ (to2 c).source := fun x hx => by
    simp [to2, hx]
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((hg.2.comp (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)).comp (𝓡 2) W
      (Φ.isLocalDiffeomorphAt _ _ _ ((to2 c).map_source (hsrc _ hp)))) ?_
  filter_upwards [hg.1] with q hq
  exact (to2 c).left_inv (hsrc _ hq)

/-- **Bands made smooth**: an open part of a surface covered by a compact set and closed bands
carries a smooth structure in which the bands, at every smooth parameter, are smooth. -/
theorem exists_isManifold_bands {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (hX : Canon.HasPlaneCharts X) {ι : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] (e : (ι × Circle) × ℝ → X) {lo a b hi : ℝ}
    (he : IsOpenEmbedding fun q : (ι × Circle) × Ioo lo hi => e (q.1, (q.2 : ℝ)))
    (ha : lo < a) (hb : b < hi) {K : Set X} (hK : IsCompact K) {W : Opens X}
    (hW : (W : Set X) ⊆ e '' (univ ×ˢ Icc a b) ∪ K) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) W, IsManifold (𝓡 2) ∞ W ∧
      ∀ (i : ι) (g : Circle × ℝ → W) (h : ℝ → ℝ) (z : Circle) (t : ℝ),
        IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ h t → h t ∈ Icc a b →
        (∀ᶠ p in 𝓝 (z, t), (g p : X) = e ((i, p.1), h p.2)) →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ g (z, t) := by
  rcases isEmpty_or_nonempty W with hemp | hne
  · exact ⟨ChartedSpace.empty _ _, inferInstance, fun i g h z t => isEmptyElim (g (z, t))⟩
  let f : ι → Circle × Ioo lo hi → X := fun i q => e ((i, q.1), (q.2 : ℝ))
  have hf : ∀ i, IsOpenEmbedding (f i) := fun i =>
    he.comp ((show IsOpenEmbedding fun z : Circle => (i, z) from ⟨isEmbedding_prodMkRight i, by
      convert (isOpen_discrete ({i} : Set ι)).prod (isOpen_univ (X := Circle))
      ext w
      simp [Prod.ext_iff, eq_comm]⟩).prodMap IsOpenEmbedding.id)
  have hρ : IsOpenEmbedding fun q : Circle × Ioo lo hi => roundBand (q.1, (q.2 : ℝ)) :=
    (roundBand.toOpenPartialHomeomorph.isOpenEmbedding rfl).comp
      (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  by_cases hab : a ≤ b
  swap
  · -- no band is closed
    obtain ⟨𝒜, h𝒜, hcov, -⟩ := Canon.exists_isSmoothFamily_extend hX (𝒜₀ := ∅)
      (fun _ h => h.elim) isCompact_empty (fun _ h => h.elim) hK
    have hcov' : ∀ x : W, ∃ χ ∈ 𝒜, (x : X) ∈ χ.source := fun x => hcov x (.inr <|
      (hW x.2).resolve_left fun ⟨q, hq, _⟩ => hab (hq.2.1.trans hq.2.2))
    exact exists_isManifold_of_family h𝒜 hcov' |>.imp fun cs h =>
      ⟨h.1, fun i g k z t _ ht _ => absurd (ht.1.trans ht.2) hab⟩
  have : Nonempty (Circle × Ioo lo hi) :=
    ⟨1, a, ha, hab.trans_lt hb⟩
  let χ₀ : ι → OpenPartialHomeomorph X ℂ := fun i =>
    ((hf i).toOpenPartialHomeomorph (f i)).symm.trans (hρ.toOpenPartialHomeomorph _)
  have hχs : ∀ i, (χ₀ i).source = range (f i) := fun i => by simp [χ₀]
  have hχv : ∀ i q, χ₀ i (f i q) = roundBand (q.1, (q.2 : ℝ)) := fun i q => by
    simp [χ₀, (hf i).toOpenPartialHomeomorph_left_inv]
  have hsmooth : Canon.IsSmoothFamily (range χ₀) := by
    rintro _ ⟨i, rfl⟩ x hx _ ⟨j, rfl⟩ hxj
    rw [hχs] at hx hxj
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨q', hq'⟩ := hxj
    obtain rfl : j = i := congrArg Prod.fst (Prod.ext_iff.1 (he.injective
      (a₁ := ((j, q'.1), q'.2)) (a₂ := ((i, q.1), q.2)) hq')).1
    exact Canon.IsRegularAt.id.congr_of_eventuallyEq ((χ₀ j).eventually_right_inverse
      ((χ₀ j).map_source (by rw [hχs]; exact mem_range_self q)))
  have hK₀ : IsCompact (e '' (univ ×ˢ Icc a b)) := by
    have : e '' (univ ×ˢ Icc a b) =
        (fun q : (ι × Circle) × Ioo lo hi => e (q.1, (q.2 : ℝ))) ''
          (univ ×ˢ (Subtype.val ⁻¹' Icc a b)) := by
      ext x
      exact ⟨fun ⟨q, hq, e'⟩ => ⟨(q.1, ⟨q.2, ha.trans_le hq.2.1, hq.2.2.trans_lt hb⟩),
        ⟨trivial, hq.2⟩, e'⟩, fun ⟨q, hq, e'⟩ => ⟨(q.1, q.2), ⟨trivial, hq.2⟩, e'⟩⟩
    rw [this]
    exact (isCompact_univ.prod (IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun s hs =>
      by simpa using And.intro (ha.trans_le hs.1) (hs.2.trans_lt hb))).image he.continuous
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := Canon.exists_isSmoothFamily_extend hX hsmooth hK₀ (by
    rintro _ ⟨⟨⟨i, z⟩, t⟩, ht, rfl⟩
    refine ⟨χ₀ i, mem_range_self i, ?_⟩
    rw [hχs]
    exact ⟨(z, ⟨t, ha.trans_le ht.2.1, ht.2.2.trans_lt hb⟩), rfl⟩) hK
  obtain ⟨cs, hM, hchart⟩ := exists_isManifold_of_family h𝒜 fun x : W => hcov x (hW x.2)
  refine ⟨cs, hM, fun i g h z t hh ht hg => ?_⟩
  have hIoo : h t ∈ Ioo lo hi := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hx : (g (z, t) : X) = f i (z, ⟨h t, hIoo⟩) := hg.self_of_nhds
  obtain ⟨χ, hχA, hxχ, hsub, heq⟩ := hkeep _ ⟨((i, z), h t), ⟨mem_univ _, ht⟩, rfl⟩ (χ₀ i)
    (mem_range_self i) (by rw [hχs]; exact ⟨(z, ⟨h t, hIoo⟩), rfl⟩)
  have hhc : ContinuousAt h t := hh.contMDiffAt.continuousAt
  have hev : ∀ᶠ p in 𝓝 (z, t), ∃ hp : h p.2 ∈ Ioo lo hi,
      (g p : X) = f i (p.1, ⟨h p.2, hp⟩) := by
    filter_upwards [hg, (hhc.comp (x := (z, t)) continuousAt_snd).eventually_mem
      (isOpen_Ioo.mem_nhds hIoo)] with p hp hp'
    exact ⟨hp', hp⟩
  refine hchart χ hχA g (z, t) (hx ▸ hxχ) ?_
  have hD : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ => roundBand (p.1, h p.2)) (z, t) :=
    (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z).prodMap hh).comp 𝓘(ℝ, ℂ) ℂ
      ⟨roundBand, mem_univ _, fun _ _ => rfl⟩
  have hgev : ∀ᶠ p in 𝓝 (z, t), (g p : X) ∈ χ.source := by
    have hc : ContinuousAt (fun p : Circle × ℝ => e ((i, p.1), h p.2)) (z, t) := by
      have h1 : ContinuousAt (fun p : Circle × ℝ => ((i, p.1), h p.2)) (z, t) :=
        (continuousAt_const.prodMk continuousAt_fst).prodMk (hhc.comp continuousAt_snd)
      refine ContinuousAt.comp (g := e) ?_ h1
      have : IsOpenEmbedding fun q : (ι × Circle) × Ioo lo hi => (q.1, (q.2 : ℝ)) :=
        IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
      exact (this.continuousAt_iff (x := ((i, z), ⟨h t, hIoo⟩))).1 he.continuous.continuousAt
    have hcg : Tendsto (fun p => (g p : X)) (𝓝 (z, t)) (𝓝 (f i (z, ⟨h t, hIoo⟩))) :=
      hc.congr' (hg.mono fun _ hp => hp.symm)
    exact hcg.eventually_mem (χ.open_source.mem_nhds hxχ)
  refine ⟨hgev, hD.congr_of_eventuallyEq ?_⟩
  filter_upwards [hgev, hev] with p hp ⟨hp', hgp⟩
  show χ (g p : X) = _
  rw [heq hp, hgp, hχv]

end FieldTheoryResults.RTDefect

end

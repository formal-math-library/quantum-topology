import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings
import Canon.Lemmas.Links2.ManifoldSpace.Ambient
import Canon.Lemmas.Links2.ManifoldSpace.Equation
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Embeddings near a given one

In the space of embeddings of a compact manifold the images of the embeddings near `j₀` tend to the
image of `j₀` with all derivatives, near the interior points. Conversely `j₀` is the limit of its
composites with maps of the ambient space that tend to the identity.

## Main results

* `ComparisonTheorems.CobordismCategory.tendstoAt_range_emb`: the images.
* `ComparisonTheorems.CobordismCategory.tendsto_emb`: embeddings followed by maps near the identity.
-/

open CobordismProgram.Topological Filter Manifold Set TopologicalSpace Topology
open Published2.ManifoldSpace
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- Maps that converge together with their arguments converge in the compact-open topology. -/
theorem tendsto_continuousMap {P X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter P} {F : P → C(X, Y)} {F₀ : C(X, Y)}
    (h : ∀ x, Tendsto (fun z : P × X ↦ F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (F₀ x))) : Tendsto F l (𝓝 F₀) :=
  ContinuousMap.tendsto_nhds_compactOpen.2 fun _ hK _ hU hKU ↦
    eventually_forall_of_isCompact (p := fun z ↦ F z.1 z.2 ∈ _) hK fun x hx ↦
      (h x).eventually (hU.mem_nhds (hKU hx))

variable {V F H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Embeddings followed by maps that tend to the identity with all derivatives tend to the
embedding. -/
theorem tendsto_emb {P : Type*} {l : Filter P} {j₀ : Emb V I M} {Θ : P → V → V}
    (hΘ : ∀ m, TendstoJets ⊤ l Θ id (j₀.1 m)) {j : P → Emb V I M}
    (hj : ∀ᶠ s in l, ∀ m, (j s).1 m = Θ s (j₀.1 m)) : Tendsto j l (𝓝 j₀) := by
  let _ := smoothMapTopology V I M
  rw [nhds_induced, tendsto_comap_iff, smoothMapTopology, nhds_iInf, tendsto_iInf]
  rintro ⟨x, k⟩
  rw [nhds_induced, tendsto_comap_iff]
  refine tendsto_continuousMap fun y ↦ ?_
  let g : F → V := j₀.1 ∘ (extChartAt I x).symm
  have hT := uniqueDiffOn_extChartAt_target (I := I) x
  have hg : ContDiffOn ℝ ∞ g (extChartAt I x).target := contMDiffOn_iff_contDiffOn.1
    (j₀.1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hΘ' : TendstoJets ⊤ l Θ id (g y) := hΘ _
  have hgy : Tendsto (fun z : P × (extChartAt I x).target ↦ (z.1, g z.2)) (l ×ˢ 𝓝 y)
      (l ×ˢ 𝓝 (g y)) :=
    tendsto_fst.prodMk (((continuousOn_iff_continuous_domRestrict.1 hg.continuousOn).tendsto y).comp
      tendsto_snd)
  have hp (n : ℕ) : Tendsto (fun z : P × (extChartAt I x).target ↦
      ftaylorSeriesWithin ℝ g (extChartAt I x).target z.2 n) (l ×ˢ 𝓝 y)
      (𝓝 (ftaylorSeriesWithin ℝ g (extChartAt I x).target y n)) :=
    ((continuousOn_iff_continuous_domRestrict.1
      (hg.continuousOn_iteratedFDerivWithin (mod_cast le_top) hT)).tendsto y).comp tendsto_snd
  have hq (n : ℕ) : Tendsto (fun z : P × (extChartAt I x).target ↦
      ftaylorSeriesWithin ℝ (Θ z.1) univ (g z.2) n) (l ×ˢ 𝓝 y)
      (𝓝 (ftaylorSeriesWithin ℝ id univ (g y) n)) := by
    simp only [ftaylorSeriesWithin_univ]
    exact (hΘ'.tendsto n le_top).comp hgy
  have key : Tendsto (fun z : P × (extChartAt I x).target ↦
      (ftaylorSeriesWithin ℝ (Θ z.1) univ (g z.2)).taylorComp
        (ftaylorSeriesWithin ℝ g (extChartAt I x).target z.2) k) (l ×ˢ 𝓝 y)
      (𝓝 ((ftaylorSeriesWithin ℝ id univ (g y)).taylorComp
        (ftaylorSeriesWithin ℝ g (extChartAt I x).target y) k)) :=
    tendsto_finsetSum _ fun c _ ↦
      ((c.compAlongOrderedFinpartitionL ℝ F V V).continuous_uncurry_of_multilinear.tendsto
        (_, fun i ↦ _)).comp ((hq _).prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ hp _))
  have hc {Θ' : V → V} {y' : (extChartAt I x).target} (h : ContDiffAt ℝ ∞ Θ' (g y')) :=
    iteratedFDerivWithin_comp (i := k) (contDiffWithinAt_univ.2 h) (hg _ y'.2) uniqueDiffOn_univ hT
      y'.2 (mapsTo_univ _ _) (mod_cast le_top)
  have h₀ : chartDerivative V I M j₀.1 x k y = _ := hc contDiffAt_id
  rw [h₀]
  refine key.congr' ?_
  filter_upwards [hgy.eventually hΘ'.eventually_contDiffAt, tendsto_fst.eventually hj] with z hz hz'
  refine (hc hz).symm.trans ?_
  exact congrArg (fun f : F → V ↦ iteratedFDerivWithin ℝ k f (extChartAt I x).target z.2)
    (funext fun y' ↦ (hz' _).symm)

variable [FiniteDimensional ℝ F]

/-- Embeddings near `j₀` tend to it with all derivatives, in a chart at an interior point. -/
theorem tendstoJets_emb (j₀ : Emb V I M) {m₀ : M} (hm₀ : I.IsInteriorPoint m₀) :
    TendstoJets ⊤ (𝓝 j₀) (fun j ↦ j.1 ∘ (extChartAt I m₀).symm) (j₀.1 ∘ (extChartAt I m₀).symm)
      (extChartAt I m₀ m₀) := by
  have ht : (extChartAt I m₀).target ∈ 𝓝 (extChartAt I m₀ m₀) :=
    mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hm₀)
  have hs (j : Emb V I M) {y : F} (hy : (extChartAt I m₀).target ∈ 𝓝 y) :
      ContDiffAt ℝ ∞ (j.1 ∘ (extChartAt I m₀).symm) y :=
    (contMDiffOn_iff_contDiffOn.1
      (j.1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀))).contDiffAt hy
  refine ⟨(eventually_mem_nhds_iff.2 ht).mono fun y ↦ hs j₀,
    (tendsto_snd.eventually (eventually_mem_nhds_iff.2 ht)).mono fun z ↦ hs z.1, fun k hk ↦ ?_⟩
  have hc : ContinuousOn (fun z : Emb V I M × F ↦ iteratedFDerivWithin ℝ k
      (z.1.1 ∘ (extChartAt I m₀).symm) (extChartAt I m₀).target z.2)
      (univ ×ˢ (extChartAt I m₀).target) := by
    have hg : Continuous fun z : ↥(univ ×ˢ (extChartAt I m₀).target : Set (Emb V I M × F)) ↦
        (z.1.1, (⟨z.1.2, z.2.2⟩ : (extChartAt I m₀).target)) := by fun_prop
    exact continuousOn_iff_continuous_domRestrict.2
      ((continuous_emb_iff.1 (continuous_id (X := Emb V I M)) m₀ k).comp hg)
  have hk' {j : Emb V I M} {y : F} (hy : (extChartAt I m₀).target ∈ 𝓝 y) :
      iteratedFDerivWithin ℝ k (j.1 ∘ (extChartAt I m₀).symm) (extChartAt I m₀).target y =
        iteratedFDeriv ℝ k (j.1 ∘ (extChartAt I m₀).symm) y :=
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_extChartAt_target m₀)
      ((hs j hy).of_le (mod_cast le_top)) (mem_of_mem_nhds hy)
  have hc' := (hc.continuousAt (x := (j₀, extChartAt I m₀ m₀)) (prod_mem_nhds univ_mem ht)).tendsto
  rw [nhds_prod_eq, hk' ht] at hc'
  refine hc'.congr' ?_
  filter_upwards [tendsto_snd.eventually (eventually_mem_nhds_iff.2 ht)] with z hz using hk' hz

omit [FiniteDimensional ℝ F] in
/-- The differential of an embedding in a chart at an interior point is injective. -/
theorem injective_fderiv_emb (j : Emb V I M) {m₀ : M} (hm₀ : I.IsInteriorPoint m₀) :
    Function.Injective (fderiv ℝ (j.1 ∘ (extChartAt I m₀).symm) (extChartAt I m₀ m₀)) := by
  have h := injective_mfderiv_emb j m₀
  rw [((j.1.contMDiff m₀).mdifferentiableAt (by simp)).mfderiv,
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hm₀)] at h
  exact h

variable [FiniteDimensional ℝ V] [CompactSpace M]

/-- **The images of embeddings near `j₀` tend to the image of `j₀`**, with all derivatives, near the
interior points. -/
theorem tendstoAt_range_emb (j₀ : Emb V I M) {m₀ : M} (hm₀ : I.IsInteriorPoint m₀) :
    TendstoAt (𝓝 j₀) (fun j ↦ range j.1) (range j₀.1) (j₀.1 m₀) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let φ := extChartAt I m₀
  have ht : φ.target ∈ 𝓝 (φ m₀) := mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hm₀)
  have hg := tendstoJets_emb j₀ hm₀
  have hx : j₀.1 (φ.symm (φ m₀)) = j₀.1 m₀ := congrArg j₀.1 (φ.left_inv (mem_extChartAt_source m₀))
  -- the point of the manifold over a point near the image is near `m₀`
  have key {O : Set F} (hO : O ∈ 𝓝 (φ m₀)) : ∀ᶠ z : Emb V I M × V in 𝓝 j₀ ×ˢ 𝓝 (j₀.1 m₀),
      ∀ m, z.1.1 m = z.2 → m ∈ φ.source ∧ φ m ∈ O := by
    have hN : φ.source ∩ φ ⁻¹' O ∈ 𝓝 m₀ := inter_mem (extChartAt_source_mem_nhds m₀)
      ((continuousAt_extChartAt m₀).preimage_mem_nhds hO)
    have hK : IsCompact (interior (φ.source ∩ φ ⁻¹' O))ᶜ := isOpen_interior.isClosed_compl.isCompact
    rw [← nhds_prod_eq]
    have h := hK.eventually_forall_of_forall_eventually (x₀ := (j₀, j₀.1 m₀))
      (P := fun z m ↦ z.1.1 m ≠ z.2) fun m hm ↦ ?_
    · filter_upwards [h] with z hz m hm
      by_contra hm'
      exact hz m (fun h' ↦ hm' (interior_subset h' : m ∈ φ.source ∩ φ ⁻¹' O)) hm
    · have hc : Continuous fun z : (Emb V I M × V) × M ↦ (z.1.1.1 z.2, z.1.2) :=
        ((continuous_eval_emb continuous_id).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)
      refine hc.continuousAt.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds ?_)
      refine fun h' ↦ hm (mem_interior_iff_mem_nhds.2 ?_)
      rwa [show m = m₀ from j₀.2.isEmbedding.injective h']
  let g₀ := j₀.1 ∘ φ.symm
  obtain ⟨π', hπ'⟩ := (fderiv ℝ g₀ (φ m₀)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_fderiv_emb j₀ hm₀))
  let π : V →L[ℝ] F := LinearMap.toContinuousLinearMap π'
  have hα : TendstoJets ⊤ (𝓝 j₀) (fun j ↦ π ∘ j.1 ∘ φ.symm) (π ∘ g₀) (φ m₀) :=
    TendstoJets.comp (.const π.contDiff _) hg
  have hd : fderiv ℝ (π ∘ g₀) (φ m₀) = .id ℝ F := by
    rw [(π.hasFDerivAt.comp _
      (hg.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv]
    ext v
    exact LinearMap.congr_fun hπ' v
  obtain ⟨s, t, hs, ht₀, hts, hst, hs₁, hs₂⟩ := hα.exists_inverse le_top (hd ▸ ⟨.refl ℝ F, rfl⟩)
  have ht₁ : t (π (g₀ (φ m₀))) = φ m₀ := ht₀
  have hH : TendstoJets ⊤ (𝓝 j₀) (fun j ↦ (j.1 ∘ φ.symm) ∘ s j) (g₀ ∘ t) (π (g₀ (φ m₀))) :=
    TendstoJets.comp (ht₁.symm ▸ hg) hs
  have hπx : Tendsto (fun z : Emb V I M × V ↦ (z.1, π z.2)) (𝓝 j₀ ×ˢ 𝓝 (g₀ (φ m₀)))
      (𝓝 j₀ ×ˢ 𝓝 (π (g₀ (φ m₀)))) :=
    tendsto_fst.prodMk ((π.continuous.tendsto _).comp tendsto_snd)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hs₁
  have hM : ∀ᶠ z : Emb V I M × V in 𝓝 j₀ ×ˢ 𝓝 (g₀ (φ m₀)),
      z.2 ∈ range z.1.1 ↔ z.2 = ((z.1.1 ∘ φ.symm) ∘ s z.1) (π z.2) := by
    have key' := key hb
    rw [← hx] at key'
    filter_upwards [key', tendsto_fst.eventually ha] with z hz hza
    refine ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
    rintro ⟨m, hm⟩
    have h := hab hza (hz m hm).2
    have h₁ : φ.symm (φ m) = m := φ.left_inv (hz m hm).1
    simp only [Function.comp_apply] at h ⊢
    rw [h₁, hm] at h
    rw [h, h₁, hm]
  rw [← hx]
  refine tendstoAt_of_graph hH hst ?_ (hs₂.mono fun z hz ↦ hz) hM
  have h₁ : ∀ᶠ a in 𝓝 (π (g₀ (φ m₀))), s j₀ a = t a := by
    filter_upwards [hst, (ht₁ ▸ hs.limit.contDiffAt.self_of_nhds.continuousAt.tendsto).eventually
      (eventually_of_eventually_prod hs₁)] with a ha ha'
    exact (congrArg (s j₀) ha).symm.trans ha'
  filter_upwards [eventually_of_eventually_prod hM, (π.continuous.tendsto _).eventually h₁]
    with y hy hy'
  rw [hy, Function.comp_apply, hy']
  rfl

end ComparisonTheorems.CobordismCategory

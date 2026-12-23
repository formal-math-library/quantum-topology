/-
Disjoint circles of a surface made smooth by an isotopy away from a closed set.
-/
import Canon.Lemmas.Surface.CircleGraph
import Canon.Lemmas.Surface.CircleReparam

/-!
# Smoothing disjoint circles away from a closed set

Disjoint embedded circles of a closed smooth surface, with no smoothness, are carried by an
isotopy of the surface to smoothly embedded circles.  The isotopy fixes any given closed set
which the circles miss: it is a motion making an atlas in which the circles are straight agree
near them with the given one.

## Main results

* `Surface.exists_isotopy_smooth_circles`: the isotopy.
-/

open Set Metric Topology Filter Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- A member of the maximal atlas is smooth both ways. -/
private theorem exists_partialDiffeomorph {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {e : OpenPartialHomeomorph Y ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Y) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y ℂ ∞, φ.source = e.source ∧ ∀ y, φ y = e y :=
  ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }, rfl, fun _ => rfl⟩

/-- Near a compact set the charts of a second smooth structure are carried to charts of the first
one by an isotopy that fixes a closed set off the compact set. -/
private theorem exists_isotopy_charts_near {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] (b : S ≃ₜ X) {C K : Set X}
    (hC : IsClosed C) (hK : IsClosed K) (hCK : Disjoint C K) :
    ∃ T : I → X ≃ₜ X, Continuous (fun p : I × X => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
      (∀ s, ∀ x ∈ K, T s x = x) ∧
      ∀ e ∈ atlas ℂ S, ∀ x ∈ C, b.symm x ∈ e.source →
        ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, T 1 x ∈ φ.source ∧
          ∀ᶠ y in 𝓝 (T 1 x), φ y = e (b.symm ((T 1).symm y)) := by
  obtain ⟨M, hM, hMb, hM0, hMK, hMd⟩ := Port.exists_motion_localDiffeomorphAt (J := 𝓘(ℝ, ℂ)) b
    (K := ∅) (C := b ⁻¹' C) (U := (b ⁻¹' K)ᶜ) isClosed_empty
    (fun x hx => absurd hx (notMem_empty x)) (hC.preimage b.continuous).isCompact
    (fun x hx => by
      obtain ⟨φ, hφs, -⟩ := exists_partialDiffeomorph (restr_mem_maximalAtlas
        (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) (IsManifold.chart_mem_maximalAtlas x)
        (hK.preimage b.continuous).isOpen_compl)
      rw [OpenPartialHomeomorph.restr_source' _ _ (hK.preimage b.continuous).isOpen_compl] at hφs
      exact ⟨φ, hφs ▸ ⟨mem_chart_source ℂ x, fun h => disjoint_left.1 hCK hx h⟩,
        hφs.trans_subset inter_subset_right⟩)
    (fun x _ => by
      obtain ⟨φ, hφs, -⟩ :=
        exists_partialDiffeomorph (Y := X) (IsManifold.chart_mem_maximalAtlas (b x))
      exact ⟨φ, hφs ▸ mem_chart_source ℂ (b x)⟩)
  let W : I → S ≃ₜ X := fun s => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (b.bijective.comp (hMb s)))
    (b.continuous.comp (hM.comp (continuous_const.prodMk continuous_id)))
  have hW : ∀ s z, W s z = b (M s z) := fun _ _ => rfl
  refine ⟨fun s => b.symm.trans (W s), ?_, fun x => ?_, fun s x hx => ?_, fun e he x hx hxe => ?_⟩
  · exact b.continuous.comp
      (hM.comp (continuous_fst.prodMk (b.symm.continuous.comp continuous_snd)))
  · simp [hW, hM0]
  · simp [hW, hMK s (b.symm x) (by simpa using hx)]
  · obtain ⟨Φ, hz, hΦ⟩ := hMd (b.symm x) (.inr (by simpa using hx))
    obtain ⟨ψ, hψs, hψ⟩ := exists_partialDiffeomorph (IsManifold.subset_maximalAtlas he)
    have hval : W 1 (b.symm x) = Φ (b.symm x) := hΦ hz
    have hsrc : W 1 (b.symm x) ∈ Φ.target := hval ▸ Φ.map_source hz
    have hback : Φ.symm (W 1 (b.symm x)) = b.symm x := hval ▸ Φ.left_inv hz
    refine ⟨Φ.symm.trans ψ, ⟨hsrc, ?_⟩, ?_⟩
    · show Φ.symm (W 1 (b.symm x)) ∈ ψ.source
      rwa [hψs, hback]
    · filter_upwards [Φ.open_target.mem_nhds hsrc] with y hy
      show ψ (Φ.symm y) = e (b.symm ((b.symm.trans (W 1)).symm y))
      rw [hψ]
      congr 1
      apply (W 1).injective
      rw [show W 1 (Φ.symm y) = y from (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)]
      simp

/-- A smooth family of charts covering a closed surface is carried, near a closed set, to charts
of the given smooth structure by an isotopy that fixes a closed set off it. -/
private theorem exists_isotopy_family_near {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [cX : ChartedSpace ℂ X] [mX : IsManifold 𝓘(ℝ, ℂ) ∞ X]
    {𝒜 : Set (OpenPartialHomeomorph X ℂ)} (h𝒜 : Port.IsSmoothFamily 𝒜)
    (hcov : ∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source) {C K : Set X} (hC : IsClosed C) (hK : IsClosed K)
    (hCK : Disjoint C K) :
    ∃ T : I → X ≃ₜ X, Continuous (fun p : I × X => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
      (∀ s, ∀ x ∈ K, T s x = x) ∧
      ∀ e ∈ 𝒜, ∀ x ∈ C, x ∈ e.source →
        ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, T 1 x ∈ φ.source ∧
          ∀ᶠ y in 𝓝 (T 1 x), φ y = e ((T 1).symm y) := by
  choose χ hχ hxχ using hcov
  let cs : ChartedSpace ℂ X :=
    { atlas := 𝒜
      chartAt := χ
      mem_chart_source := hxχ
      chart_mem_atlas := hχ }
  have hm : @IsManifold ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ∞ X _ cs := by
    refine @isManifold_of_contDiffOn ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ∞ X _ cs ?_
    intro e e' he he' z hz
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, id_eq] at hz
    have hz1 : z ∈ e.target := hz.1
    have hreg := h𝒜 e' he' _ hz.2 e he (e.map_target hz1)
    simp only [OpenPartialHomeomorph.symm_symm] at hreg
    rw [e.right_inv hz1] at hreg
    exact hreg.contDiffAt.contDiffWithinAt
  exact @exists_isotopy_charts_near X _ _ _ cs hm X _ _ cX mX (Homeomorph.refl X) C K hC hK hCK

/-- **Disjoint circles are smoothed by an isotopy away from a closed set.**  Finitely many
disjoint embedded circles which miss the closed set `K` are carried by an isotopy fixing `K` to
smoothly embedded circles. -/
theorem exists_isotopy_smooth_circles {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [cX : ChartedSpace ℂ X] [mX : IsManifold 𝓘(ℝ, ℂ) ∞ X] {ι : Type*} [Finite ι]
    {a : ι → Circle → X} (ha : ∀ i, IsEmbedding (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {K : Set X} (hK : IsClosed K)
    (haK : ∀ i, Disjoint (range (a i)) K) :
    ∃ (T : I → X ≃ₜ X) (c : ι → Circle → X), Continuous (fun p : I × X => T p.1 p.2) ∧
      (∀ x, T 0 x = x) ∧ (∀ s, ∀ x ∈ K, T s x = x) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      ∀ i, range (c i) = T 1 '' range (a i) := by
  have hX : Port.HasPlaneCharts X := fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩
  obtain ⟨𝒜, h𝒜, hcov, -, hax⟩ := exists_smoothFamily_of_circles hX ha finite_empty
    (fun i k hik => by rw [(hd hik).inter_eq]) (chartAt ℂ) fun p hp => absurd hp (notMem_empty p)
  obtain ⟨T, hT, hT0, hTK, hTd⟩ := exists_isotopy_family_near h𝒜 hcov
    (C := ⋃ i, range (a i))
    (isClosed_iUnion_of_finite fun i => (isCompact_range (ha i).continuous).isClosed) hK
    (disjoint_iUnion_left.2 haK)
  have hline : ∀ i z, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
      T 1 (a i z) ∈ φ.source ∧ ∀ᶠ w in 𝓝 z, (φ (T 1 (a i w))).im = 0 := fun i z => by
    have hq : a i z ∈ ⋃ k, range (a k) := mem_iUnion.2 ⟨i, mem_range_self z⟩
    obtain ⟨e, he, hqe, haxis⟩ := hax _ hq (notMem_empty _)
    obtain ⟨φ, hφ, hφe⟩ := hTd e he _ hq hqe
    have hev : ∀ᶠ w in 𝓝 z, φ (T 1 (a i w)) = e (a i w) := by
      filter_upwards [((T 1).continuous.comp (ha i).continuous).continuousAt.eventually hφe]
        with w hw
      simpa using hw
    rcases haxis with h | h
    · refine ⟨φ, hφ, ?_⟩
      filter_upwards [hev, (ha i).continuous.continuousAt.eventually h] with w hw hw'
      rw [hw]
      exact hw'.1 (mem_iUnion.2 ⟨i, mem_range_self w⟩)
    · let L : ℂ ≃L[ℝ] ℂ :=
        ContinuousLinearEquiv.smulLeft (Units.mk0 Complex.I Complex.I_ne_zero)
      refine ⟨φ.trans L.toDiffeomorph.toPartialDiffeomorph, ⟨hφ, mem_univ _⟩, ?_⟩
      filter_upwards [hev, (ha i).continuous.continuousAt.eventually h] with w hw hw'
      show (Complex.I • φ (T 1 (a i w))).im = 0
      rw [hw, smul_eq_mul, Complex.I_mul_im]
      exact hw'.1 (mem_iUnion.2 ⟨i, mem_range_self w⟩)
  choose c hc hcr hc1 using fun i =>
    exists_isSmoothEmbedding_range_eq ((T 1).isEmbedding.comp (ha i)) (hline i)
  exact ⟨T, c, hT, hT0, hTK, hc, fun i => (hcr i).trans (range_comp _ _)⟩

end Surface

end

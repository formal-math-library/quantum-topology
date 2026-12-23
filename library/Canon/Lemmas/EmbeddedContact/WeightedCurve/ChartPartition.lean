/-
A closed surface in pieces, and Stokes' theorem.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Pieces
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Planar
import Canon.Lemmas.Manifold.ComplexModel
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Closed surfaces in pieces

A closed surface is cut into finitely many parts of charts.  Integrals over the surface are sums of
integrals over parts of the plane, and the integral of `df ∧ dg` vanishes.

## Main results

* `EmbeddedContact.exists_isChartPartition`: a closed surface in pieces.
* `EmbeddedContact.IsChartPartition.sum_integral_eq_zero`: Stokes' theorem.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function MeasureTheory

namespace EmbeddedContact

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]

/-- **A closed surface** is cut into finitely many parts of charts. -/
theorem exists_isChartPartition : ∃ (N : ℕ) (b : Fin N → S) (A : Fin N → Set S),
    IsChartPartition b A := by
  have h1 (x : S) := local_compact_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  choose K hK hKs hKc using h1
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover K hK
  let b (j : Fin t.card) : S := (t.equivFin.symm j).1
  refine ⟨t.card, b, disjointed (K ∘ b), fun x => ?_, fun j => ⟨K (b j), hKc _, disjointed_le _ j,
    hKs _⟩, fun j => ?_⟩
  · have h2 : x ∈ ⋃ j, disjointed (K ∘ b) j := by
      rw [iUnion_disjointed]
      obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ x))
      exact mem_iUnion.2 ⟨t.equivFin ⟨a, ha⟩, by simpa [b] using hx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h2
    exact ⟨j, hj, fun i hi => by_contra fun hij =>
      disjoint_left.1 (disjoint_disjointed (K ∘ b) hij) hi hj⟩
  · have h2 : InjOn (chartAt ℂ (b j)) (K (b j)) := (chartAt ℂ (b j)).injOn.mono (hKs _)
    have h3 {B : Set S} (hB : IsCompact B) (hBs : B ⊆ K (b j)) :
        MeasurableSet (chartAt ℂ (b j) '' B) :=
      (hB.image_of_continuousOn ((chartAt ℂ (b j)).continuousOn.mono
        (hBs.trans (hKs _)))).isClosed.measurableSet
    have h4 : IsCompact ((Finset.Iio j).sup (K ∘ b)) := by
      rw [Finset.sup_set_eq_biUnion]
      exact (Finset.Iio j).isCompact_biUnion fun i _ => hKc _
    rw [disjointed_apply, comp_apply, ← sdiff_inter_self_eq_sdiff,
      h2.image_sdiff_subset inter_subset_right]
    exact (h3 (hKc _) Subset.rfl).diff (h3 (h4.inter (hKc _)) inter_subset_right)

/-- The density of `df ∧ dg` in other complex coordinates. -/
theorem planeJacobian_comp {f g : ℂ → ℝ} {T : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {ζ : ℂ}
    (hf : DifferentiableAt ℝ f (T ζ)) (hg : DifferentiableAt ℝ g (T ζ)) (hT : HasFDerivAt T L ζ)
    (hL : L Complex.I = Complex.I * L 1) :
    planeJacobian (f ∘ T) (g ∘ T) ζ = |L.det| • planeJacobian f g (T ζ) := by
  have h1 (l : ℂ →L[ℝ] ℝ) (z : ℂ) : l z = z.re * l 1 + z.im * l Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2 : L.det = (L 1).re ^ 2 + (L 1).im ^ 2 := by
    rw [← FloerTheory.BorderedNice.jacobian_eq_det, FloerTheory.BorderedNice.jacobian, hL]
    simp
    ring
  rw [h2, abs_of_nonneg (by positivity), planeJacobian, (hf.hasFDerivAt.comp ζ hT).fderiv,
    (hg.hasFDerivAt.comp ζ hT).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hL, h1 _ (L 1), h1 _ (Complex.I * L 1), planeJacobian]
  simp
  ring

theorem planeJacobian_congr {f f' g g' : ℂ → ℝ} {ζ : ℂ} (hf : f =ᶠ[𝓝 ζ] f') (hg : g =ᶠ[𝓝 ζ] g') :
    planeJacobian f g ζ = planeJacobian f' g' ζ := by
  simp only [planeJacobian, hf.fderiv_eq, hg.fderiv_eq]

theorem continuousOn_planeJacobian {f g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) : ContinuousOn (planeJacobian f g) U := by
  have h1 := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have h2 := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  exact ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const)).sub
    ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const))

variable [IsManifold 𝓘(ℂ) ω S] {N : ℕ} {b : Fin N → S} {A : Fin N → Set S} {f g : S → ℝ}

omit [T2Space S] [CompactSpace S] in
theorem contDiffOn_chart (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (c : S) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt ℂ c).symm) (chartAt ℂ c).target :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_chart_symm (x := c)))

omit [T2Space S] in
/-- Stokes' theorem for a function with support in one chart. -/
theorem IsChartPartition.sum_integral_eq_zero_of_subset (h : IsChartPartition b A)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g) {c : S}
    (hc : tsupport f ⊆ (chartAt ℂ c).source) :
    ∑ j, ∫ ζ in chartAt ℂ (b j) '' A j, planeJacobian (f ∘ (chartAt ℂ (b j)).symm)
      (g ∘ (chartAt ℂ (b j)).symm) ζ = 0 := by
  have hz {c x : S} (hx : x ∈ (chartAt ℂ c).source) (hxf : x ∉ tsupport f) :
      planeJacobian (f ∘ (chartAt ℂ c).symm) (g ∘ (chartAt ℂ c).symm) (chartAt ℂ c x) = 0 := by
    have h1 := (chartAt ℂ c).continuousAt_symm ((chartAt ℂ c).map_source hx)
    rw [ContinuousAt, (chartAt ℂ c).left_inv hx] at h1
    have h2 := (notMem_tsupport_iff_eventuallyEq.1 hxf).comp_tendsto h1
    simp [planeJacobian, h2.fderiv_eq]
  set e := chartAt ℂ c
  have hK := (isClosed_tsupport f).isCompact.image_of_continuousOn (e.continuousOn.mono hc)
  have hKe : e '' tsupport f ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hc hx)
  let J := planeJacobian (f ∘ e.symm) (g ∘ e.symm)
  have h1 : ∫ ζ in e.target, J ζ = 0 :=
    FloerTheory.BorderedNice.setIntegral_wedge_eq_zero e.open_target hK hKe
      ((contDiffOn_chart hf c).of_le (by simp)) (fun ζ hζ hζf =>
        by_contra fun hx => hζf ⟨_, subset_tsupport f hx, e.right_inv hζ⟩)
      ((contDiffOn_chart hg c).of_le ENat.LEInfty.out)
  let O (j : Fin N) : Set ℂ := (chartAt ℂ (b j)).target ∩ (chartAt ℂ (b j)).symm ⁻¹' e.source
  have hO (j : Fin N) : IsOpen (O j) := ((chartAt ℂ (b j)).symm ≫ₕ e).open_source
  let D (j : Fin N) : Set ℂ := chartAt ℂ (b j) '' A j ∩ O j
  have hA (j : Fin N) : A j ⊆ (chartAt ℂ (b j)).source := by
    obtain ⟨K, -, h2, h3⟩ := h.exists_isCompact j
    exact h2.trans h3
  have hD (j : Fin N) : (e ∘ (chartAt ℂ (b j)).symm) '' D j = e.target ∩ e.symm ⁻¹' A j := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, -, hxe⟩, rfl⟩
      simp only [mem_preimage, (chartAt ℂ (b j)).left_inv (hA j hx)] at hxe
      rw [comp_apply, (chartAt ℂ (b j)).left_inv (hA j hx)]
      exact ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
    · rintro ⟨hz, hx⟩
      have h2 := (chartAt ℂ (b j)).left_inv (hA j hx)
      refine ⟨_, ⟨⟨_, hx, rfl⟩, (chartAt ℂ (b j)).map_source (hA j hx), ?_⟩, ?_⟩
      · rw [mem_preimage, h2]
        exact e.map_target hz
      · rw [comp_apply, h2, e.right_inv hz]
  have h2 (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ D j) : ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (e ∘ (chartAt ℂ (b j)).symm) L ζ ∧ L Complex.I = Complex.I * L 1 := by
    have h2 : ContDiffOn ℂ ω (e ∘ (chartAt ℂ (b j)).symm) (O j) := by
      simpa [contDiffPregroupoid] using ((contDiffGroupoid ω 𝓘(ℂ)).compatible
        (chart_mem_atlas ℂ (b j)) (chart_mem_atlas ℂ c)).1
    have h3 := (h2.contDiffAt ((hO j).mem_nhds hζ.2)).differentiableAt (by simp)
    exact ⟨_, h3.hasFDerivAt.restrictScalars ℝ, by simp⟩
  choose! L hL hLI using h2
  have h3 (j : Fin N) : InjOn (e ∘ (chartAt ℂ (b j)).symm) (D j) :=
    ((chartAt ℂ (b j)).symm ≫ₕ e).injOn.mono inter_subset_right
  have h4 (j : Fin N) : MeasurableSet (D j) := (h.measurableSet j).inter (hO j).measurableSet
  have h5 (j : Fin N) : ∫ ζ in chartAt ℂ (b j) '' A j, planeJacobian (f ∘ (chartAt ℂ (b j)).symm)
      (g ∘ (chartAt ℂ (b j)).symm) ζ = ∫ ζ in e.target ∩ e.symm ⁻¹' A j, J ζ := by
    rw [← hD j, integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume (h4 j)
      (fun ζ hζ => (hL j ζ hζ).hasFDerivWithinAt) (h3 j),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (h.measurableSet j)
        (inter_subset_left : D j ⊆ _)]
    · refine setIntegral_congr_fun (h4 j) fun ζ hζ => ?_
      have h5 := e.map_source hζ.2.2
      have h6 (f : S → ℝ) : f ∘ (chartAt ℂ (b j)).symm =ᶠ[𝓝 ζ]
          (f ∘ e.symm) ∘ e ∘ (chartAt ℂ (b j)).symm := by
        filter_upwards [(hO j).mem_nhds hζ.2] with w hw
        simp only [comp_apply, e.left_inv hw.2]
      have h7 {f : S → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) :=
        ((contDiffOn_chart hf c).contDiffAt (e.open_target.mem_nhds h5)).differentiableAt (by simp)
      exact (planeJacobian_congr (h6 f) (h6 g)).trans
        (planeJacobian_comp (h7 hf) (h7 hg) (hL j ζ hζ) (hLI j ζ hζ))
    · rintro _ ⟨⟨x, hx, rfl⟩, hxD⟩
      refine hz (hA j hx) fun hxf => hxD ⟨⟨x, hx, rfl⟩, (chartAt ℂ (b j)).map_source (hA j hx), ?_⟩
      rw [mem_preimage, (chartAt ℂ (b j)).left_inv (hA j hx)]
      exact hc hxf
  rw [Finset.sum_congr rfl fun j _ => h5 j, ← integral_iUnion_fintype]
  · rwa [← inter_iUnion, ← preimage_iUnion, iUnion_eq_univ_iff.2 fun x =>
      (h.existsUnique_mem x).exists, preimage_univ, inter_univ]
  · intro j
    rw [← hD j]
    exact measurable_image_of_fderivWithin (h4 j)
      (fun ζ hζ => (hL j ζ hζ).hasFDerivWithinAt) (h3 j)
  · exact fun i j hij => disjoint_left.2 fun ζ hi hj =>
      hij ((h.existsUnique_mem _).unique hi.2 hj.2)
  · have h6 := continuousOn_planeJacobian e.open_target (contDiffOn_chart hf c)
      (contDiffOn_chart hg c)
    refine fun j => (((h6.mono hKe).integrableOn_compact hK).of_forall_sdiff_eq_zero
      e.open_target.measurableSet fun ζ hζ => ?_).mono_set inter_subset_left
    rw [← e.right_inv hζ.1]
    exact hz (e.map_target hζ.1) fun hx => hζ.2 ⟨_, hx, e.right_inv hζ.1⟩

/-- **Stokes' theorem** on a closed surface in pieces. -/
theorem IsChartPartition.sum_integral_eq_zero (h : IsChartPartition b A)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g) :
    ∑ j, ∫ ζ in chartAt ℂ (b j) '' A j, planeJacobian (f ∘ (chartAt ℂ (b j)).symm)
      (g ∘ (chartAt ℂ (b j)).symm) ζ = 0 := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, ℂ) S
  have ht := ρ.locallyFinite.finite_nonempty_of_compact
  have hf' (c : S) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun x => ρ c x * f x := (ρ c).contMDiff.mul hf
  have h1 (x : S) : f x = ∑ c ∈ ht.toFinset, ρ c x * f x := by
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset _ fun c hc => ?_,
      ρ.sum_eq_one (mem_univ x), one_mul]
    exact ht.mem_toFinset.2 ⟨x, hc⟩
  have h2 (j : Fin N) : ∫ ζ in chartAt ℂ (b j) '' A j, planeJacobian (f ∘ (chartAt ℂ (b j)).symm)
      (g ∘ (chartAt ℂ (b j)).symm) ζ = ∑ c ∈ ht.toFinset, ∫ ζ in chartAt ℂ (b j) '' A j,
        planeJacobian ((fun x => ρ c x * f x) ∘ (chartAt ℂ (b j)).symm)
          (g ∘ (chartAt ℂ (b j)).symm) ζ := by
    obtain ⟨K, hK, hAK, hKs⟩ := h.exists_isCompact j
    have h3 : chartAt ℂ (b j) '' K ⊆ (chartAt ℂ (b j)).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact (chartAt ℂ (b j)).map_source (hKs hx)
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun (h.measurableSet j) fun ζ hζ => ?_
      have h4 := (chartAt ℂ (b j)).open_target.mem_nhds (h3 (image_mono hAK hζ))
      have h5 : f ∘ (chartAt ℂ (b j)).symm = fun ζ =>
          ∑ c ∈ ht.toFinset, ((fun x => ρ c x * f x) ∘ (chartAt ℂ (b j)).symm) ζ :=
        funext fun ζ => h1 _
      simp only [planeJacobian]
      rw [h5, fderiv_fun_sum fun c _ => ((contDiffOn_chart (hf' c) (b j)).contDiffAt
        h4).differentiableAt (by simp)]
      simp only [FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]
    · exact fun c _ => (((continuousOn_planeJacobian (chartAt ℂ (b j)).open_target
        (contDiffOn_chart (hf' c) (b j)) (contDiffOn_chart hg (b j))).mono
          h3).integrableOn_compact (hK.image_of_continuousOn ((chartAt ℂ (b j)).continuousOn.mono
            hKs))).mono_set (image_mono hAK)
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm]
  exact Finset.sum_eq_zero fun c _ => h.sum_integral_eq_zero_of_subset (hf' c) hg
    ((closure_mono (support_mul_subset_left _ _)).trans (hρ c))

end EmbeddedContact

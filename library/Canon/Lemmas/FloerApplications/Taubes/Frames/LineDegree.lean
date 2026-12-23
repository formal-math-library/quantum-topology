/-
Fields of complex lines along a curve have degrees.
-/
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections
import Canon.Lemmas.Manifold.GenericCombination
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Degrees of fields of complex lines

## Main results

* `FarFloer.Taubes.IsLineField.exists_localSection`: sections with compact support.
* `FarFloer.Taubes.exists_hasLineDegree`: a field of complex lines along a curve has a degree.
-/

universe u

open BorderedFloer.Strips.Adjunction EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {Q : v.Domain → ℝ × Space →L[ℝ] ℝ × Space}

/-- Every tangent vector of the symplectisation at a point of a surface is the value of a smooth
section with compact support. -/
theorem exists_isSmoothAlong [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] [T2Space v.Domain] {U : Set v.Domain}
    (hU : IsOpen U) (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (v.map z).2) U) {x : v.Domain}
    (hx : x ∈ U) (w : ℝ × Space) :
    ∃ b : v.Domain → ℝ × Space, IsSmoothAlong v b U ∧ b x = w ∧
      ∃ L : Set v.Domain, IsCompact L ∧ L ⊆ U ∧ ∀ z ∉ L, b z = 0 := by
  let φ : (y : M) → TangentSpace (𝓡 3) y :=
    FiberBundle.extend Space (show TangentSpace (𝓡 3) (v.map x).2 from w.2)
  obtain ⟨s, hs, hφ⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 3) Space
    (show TangentSpace (𝓡 3) (v.map x).2 from w.2)
  have hfx := hv.contMDiffAt (hU.mem_nhds hx)
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) x).mem_iff.1
    (inter_mem (hU.mem_nhds hx) (hfx.continuousAt (interior_mem_nhds.2 hs)))
  refine ⟨fun z => β z • (w.1, φ (v.map z).2), ⟨?_, fun z hz => ?_⟩, ?_, tsupport β,
    β.hasCompactSupport, hβ.trans inter_subset_left, fun z hz => ?_⟩
  · exact β.contMDiff.contMDiffOn.smul contMDiffOn_const
  · have hfz := hv.contMDiffAt (hU.mem_nhds hz)
    by_cases h : z ∈ tsupport β
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
          (fun z => (⟨(v.map z).2, φ (v.map z).2⟩ : TangentBundle (𝓡 3) M)) z :=
        (hφ.contMDiffAt (mem_interior_iff_mem_nhds.1 (hβ h).2)).comp z hfz
      exact (Manifold.contMDiffAt_smul_along β.contMDiff.contMDiffAt h1).contMDiffWithinAt
    · refine ((Manifold.contMDiffAt_zero_along hfz).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
      exact congrArg (Bundle.TotalSpace.mk (v.map y).2) ((congrArg (· • _) hy).trans
        (zero_smul ℝ _))
  · have h : φ (v.map x).2 = w.2 := FiberBundle.extend_apply_self Space _
    exact (congrArg₂ (fun (r : ℝ) (y : Space) => r • (w.1, y)) β.eq_one h).trans (one_smul ℝ w)
  · exact (congrArg (· • _) (image_eq_zero_of_notMem_tsupport hz)).trans (zero_smul ℝ _)

/-- The order of a section at a zero where its quotient by a frame has an invertible derivative. -/
theorem exists_hasSectionOrder (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {U : Set v.Domain} (hU : IsOpen U) {e η : v.Domain → ℝ × Space} (he : IsSmoothAlong v e U)
    (heQ : ∀ w ∈ U, e w ≠ 0 ∧ Q w (e w) = e w) (hη : IsSmoothAlong v η U) {z : v.Domain}
    (hz : z ∈ U) (h0 : η z = 0) (hd : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun w => quotientMap α J (v.map w).2 (e w) (η w)) z)) :
    ∃ d, HasSectionOrder α J v Q η z d ∧ ∀ᶠ w in 𝓝[≠] z, η w ≠ 0 := by
  set F : v.Domain → ℂ := fun w => quotientMap α J (v.map w).2 (e w) (η w)
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F U :=
    he.contMDiffOn_quotientMap hα hJ hU (fun w hw => (heQ w hw).1) hη
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z
  have h1 := ((hF.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ] at h1
  have h2 : HasFDerivAt (fun ζ => F ((chartAt ℂ z).symm ζ)) L (chartAt ℂ z z) :=
    hasFDerivWithinAt_univ.1 h1
  have hL : L.det ≠ 0 := fun h =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2 hd)
  have hez := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  have hzt := (chartAt ℂ z).map_source (mem_chart_source ℂ z)
  have h3 : HasOrder (fun ζ => F ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z)
      (SignType.sign L.det : ℤ) := by
    refine hasOrder_sign_det h2 ?_ hL (nhdsWithin_le_nhds ?_)
    · rw [hez]
      exact (congrArg (quotientMap α J (v.map z).2 (e z)) h0).trans (map_zero _)
    · have h4 := (chartAt ℂ z).continuousAt_symm hzt
      rw [ContinuousAt, hez] at h4
      filter_upwards [(chartAt ℂ z).open_target.mem_nhds hzt, h4 (hU.mem_nhds hz)] with ζ hζ hζU
      exact ContinuousAt.comp (g := F) (hF.continuousOn.continuousAt (hU.mem_nhds hζU))
        ((chartAt ℂ z).continuousAt_symm hζ)
  refine ⟨_, ⟨e, U, hU, hz, he, heQ, h3.congr (.of_forall fun ζ => (quotientMap_apply _ _ _).symm)⟩,
    ?_⟩
  filter_upwards [(tendsto_chartAt z).eventually h3.eventually_ne_zero, nhdsWithin_le_nhds
    ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z))] with w h4 hw h5
  rw [(chartAt ℂ z).left_inv hw] at h4
  exact h4 ((congrArg (quotientMap α J (v.map w).2 (e w)) h5).trans (map_zero _))

/-- **Sections with compact support** of a field of complex lines. -/
theorem IsLineField.exists_localSection [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] [T2Space v.Domain]
    (hQ : IsLineField α J v Q) (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (v.map z).2) v.interior)
    {x : v.Domain} (hx : x ∈ v.interior) :
    ∃ b : v.Domain → ℝ × Space, IsSmoothAlong v b v.interior ∧ (∀ z ∈ v.interior, Q z (b z) = b z) ∧
      b x ≠ 0 ∧ ∃ L : Set v.Domain, IsCompact L ∧ L ⊆ v.interior ∧ ∀ z ∉ L, b z = 0 := by
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Submodule.ne_bot_iff _ |>.1 fun h => two_ne_zero
    ((hQ.finrank_range hx).symm.trans (Submodule.finrank_eq_zero.2 h))
  have hI : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  obtain ⟨b, hb, rfl, L, hL, hLI, hbL⟩ := exists_isSmoothAlong hI hv hx w
  exact ⟨fun z => Q z (b z), hQ.isSmoothAlong hI subset_rfl hb, fun z hz => hQ.apply_apply hz _, hw,
    L, hL, hLI, fun z hz => (congrArg (Q z) (hbL z hz)).trans (map_zero _)⟩

/-- **Fields of complex lines along a curve have degrees.** -/
theorem exists_hasLineDegree (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (hQ : IsLineField α J v Q)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (h0 : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, Q z (0, ψ (v.map z).2) ≠ 0) :
    ∃ n, HasLineDegree α J ψ v Q n := by
  obtain ⟨hC, hT, -, hD, hm, -⟩ := hv
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have hI : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (v.map z).2) v.interior :=
    contMDiff_snd.comp_contMDiffOn hm
  let s (z : v.Domain) : ℝ × Space := Q z (0, ψ (v.map z).2)
  have hs : IsSmoothAlong v s v.interior :=
    hQ.isSmoothAlong hI subset_rfl ⟨contMDiffOn_const, hψ.comp_contMDiffOn hf⟩
  have hZ : IsCompact {z ∈ v.interior | s z = 0} := by
    refine (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)).isCompact
    by_cases hzu : z ∈ v.interior
    · filter_upwards [hs.eventually_ne_zero hα hJ hI hzu fun h => hz ⟨hzu, h⟩] with w h1 h2
      exact h1 h2.2
    · have hzp : z ∈ v.punctures := not_not.1 hzu
      filter_upwards [eventually_nhdsWithin_iff.1 (h0 z hzp)] with w h1 h2
      exact h1 (fun h => h2.1 (h ▸ hzp)) h2.2
  choose! b hb hbQ hb0 L hL hLI hbL using fun x (hx : x ∈ v.interior) =>
    hQ.exists_localSection hf hx
  obtain ⟨t, ht, hKt⟩ := hZ.elim_nhds_subcover (fun x => {z | b x z ≠ 0}) fun x hx =>
    (hb x hx.1).eventually_ne_zero hα hJ hI hx.1 (hb0 x hx.1)
  let η (c : ↥t → ℂ) (z : v.Domain) : ℝ × Space :=
    s z + ∑ i : ↥t, complexLine α J (v.map z).2 (b i z) (c i)
  have hη (c : ↥t → ℂ) : IsSmoothAlong v (η c) v.interior :=
    hs.add hI (.sum _ hI hf fun i _ => (hb i (ht i i.2).1).complexLine hα hJ hI contMDiffOn_const)
  have hηQ (c : ↥t → ℂ) (z) (hz : z ∈ v.interior) : Q z (η c z) = η c z := by
    simp only [η, map_add, map_sum, hQ.apply_complexLine hz]
    exact congrArg₂ (· + ·) (hQ.apply_apply hz _) (Finset.sum_congr rfl fun i _ => by
      rw [hbQ i (ht i i.2).1 z hz])
  have hloc (x : v.Domain) (hx : x ∈ v.interior ∩ {x | ∃ i : ↥t, b i x ≠ 0}) :
      ∃ N ∈ 𝓝 x, ∀ᵐ c : ↥t → ℂ, ∀ z ∈ N, η c z = 0 →
        ∃ d, HasSectionOrder α J v Q (η c) z d ∧ ∀ᶠ w in 𝓝[≠] z, η c w ≠ 0 := by
    obtain ⟨hx, i₀, hi₀⟩ := hx
    obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hI.mem_nhds hx)
      ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)))
      ((hb i₀ (ht i₀ i₀.2).1).eventually_ne_zero hα hJ hI hx hi₀))
    have hNI : N ⊆ v.interior := fun z hz => (hN hz).1.1
    have hbN (i : ↥t) := (hb i (ht i i.2).1).mono hNI
    have hq (r : v.Domain → ℝ × Space) (hr : IsSmoothAlong v r v.interior) :=
      (hbN i₀).contMDiffOn_quotientMap hα hJ hNo (fun z hz => (hN hz).2) (hr.mono hNI)
    refine ⟨N, hNo.mem_nhds hxN, ?_⟩
    filter_upwards [Manifold.ae_injective_mfderiv_combination hNo (fun z hz => (hN hz).1.2)
      (hq s hs) (fun i : ↥t => hq (b i) (hb i (ht i i.2).1)) (i₀ := i₀) fun z hz => by
        rw [quotientMap_self hα hJ _ (hN hz).2]; exact one_ne_zero] with c hc z hz hz0
    have h1 (w : v.Domain) : quotientMap α J (v.map w).2 (b i₀ w) (η c w) =
        quotientMap α J (v.map w).2 (b i₀ w) (s w) +
          ∑ i, c i * quotientMap α J (v.map w).2 (b i₀ w) (b i w) := by
      simp only [η, map_add, map_sum, quotientMap_complexLine hα hJ]
    refine exists_hasSectionOrder hα hJ hNo (hbN i₀) (fun w hw => ⟨(hN hw).2,
      hbQ i₀ (ht i₀ i₀.2).1 w (hNI hw)⟩) ((hη c).mono hNI) hz hz0 ?_
    rw [funext h1]
    exact hc z hz ((h1 z).symm.trans ((congrArg _ hz0).trans (map_zero _)))
  choose! N hN hNc using hloc
  have : SecondCountableTopology v.Domain := ChartedSpace.secondCountable_of_sigmaCompact ℂ v.Domain
  obtain ⟨T, hT, hTc, hTN⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := N) fun x hx =>
    mem_nhdsWithin_of_mem_nhds (hN x hx)
  obtain ⟨c, hc⟩ := ((MeasureTheory.ae_ball_iff hTc).2 fun x hx => hNc x (hT hx)).exists
  let K := {z ∈ v.interior | s z = 0} ∪ ⋃ i ∈ t, L i
  have hK : IsCompact K := hZ.union (t.isCompact_biUnion fun i hi => hL i (ht i hi).1)
  have hKI : K ⊆ v.interior := union_subset (sep_subset _ _)
    (iUnion₂_subset fun i hi => hLI i (ht i hi).1)
  have hout (z) (hz : z ∉ K) : η c z = s z :=
    (congrArg (s z + ·) (Finset.sum_eq_zero fun i _ => by
      rw [hbL i (ht i i.2).1 z fun h => hz (.inr (mem_iUnion₂.2 ⟨i, i.2, h⟩))]
      simp [complexLine_apply])).trans (add_zero _)
  have hzK (z) (hz : z ∈ v.interior) (h : η c z = 0) : z ∈ K :=
    not_not.1 fun h' => h' (.inl ⟨hz, (hout z h').symm.trans h⟩)
  have hreg (z) (hz : z ∈ v.interior) (h : η c z = 0) :
      ∃ d, HasSectionOrder α J v Q (η c) z d ∧ ∀ᶠ w in 𝓝[≠] z, η c w ≠ 0 := by
    have hb' : ∃ i : ↥t, b i z ≠ 0 := by
      by_contra! hb'
      have h1 : η c z = s z := (congrArg (s z + ·) (Finset.sum_eq_zero fun i _ => by
        rw [hb' i]
        simp [complexLine_apply])).trans (add_zero _)
      obtain ⟨i, hi, hiz⟩ := mem_iUnion₂.1 (hKt ⟨hz, h1.symm.trans h⟩)
      exact hiz (hb' ⟨i, hi⟩)
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hTN ⟨hz, hb'⟩)
    exact hc x hx z hzx h
  have hfin : {z ∈ v.interior | η c z = 0}.Finite := by
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun z hz =>
      hzK z hz.1 hz.2
    refine accPt_iff_frequently_nhdsNE.1 hacc ?_
    by_cases h : η c z = 0
    · exact (hreg z (hKI hz) h).choose_spec.2.mono fun w h1 h2 => h1 h2.2
    · exact nhdsWithin_le_nhds (((hη c).eventually_ne_zero hα hJ hI (hKI hz) h).mono
        fun w h1 h2 => h1 h2.2)
  choose! d hd using fun z (hz : z ∈ v.interior ∧ η c z = 0) => hreg z hz.1 hz.2
  refine ⟨_, η c, hfin.toFinset, d, fun z hz => (hfin.mem_toFinset.1 hz).1, hη c, hηQ c,
    fun z hz h => hz.2 (hfin.mem_toFinset.2 ⟨hz.1, h⟩),
    fun z hz => (hd z (hfin.mem_toFinset.1 hz)).1, fun p hp => ?_, rfl⟩
  filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKI h hp)]
    with z hz using hout z hz

end FarFloer.Taubes
